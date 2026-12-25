// Generación conjunta: maximal al azar sin átomos -> ¿factible en algún lambda? -> reducir a mínima -> nuevo átomo.
#include "core.h"
#include <thread>
#include <mutex>
#include <shared_mutex>
Sys S(3);int R=84;vector<Set>atoms;shared_mutex mu;atomic<long>ver{0},trials{0},hits{0};
struct Pool{int NL;vector<array<double,3>>L;vector<vector<array<double,6>>>C;vector<int>M;
 Pool(int N,int seed){NL=N;mt19937_64 g(seed);normal_distribution<double>Z;double sc[]={.05,.3,.8,1.5,3};for(int i=0;i<NL;i++){array<double,3>l;double s=sc[i%5];for(int j=0;j<3;j++)l[j]=exp(s*Z(g));if(i%4==3)l[g()%3]=1;L.push_back(l);}
  C.assign(NL,vector<array<double,6>>(R));M.resize(NL);for(int i=0;i<NL;i++)for(int r=0;r<R;r++)M[i]=column(S,r,L[i].data(),C[i][r]);}
 int find(Game&G,const Set&s){auto l=s.list();vector<array<double,6>>V(l.size());for(int i=0;i<NL;i++){for(size_t j=0;j<l.size();j++)V[j]=C[i][l[j]];if(G.solve(V,M[i])>1e-6)return i;}return -1;}
};
void addAtom(Set s){lock_guard<shared_mutex>l(mu);for(auto&a:atoms)if(a.sub(s))return; set<Set>q;for(int p=0;p<6;p++)q.insert(img(S,s,p));
 vector<Set>k;for(auto&a:atoms){bool sup=false;for(auto&x:q)if(x.sub(a))sup=true;if(!sup)k.push_back(a);}for(auto&x:q)k.push_back(x);atoms=k;ver++;}
void work(int id,double tl,Pool&P){mt19937_64 g(id*7919+time(0));normal_distribution<double>Z;Game G;auto t0=chrono::steady_clock::now();
 vector<Set>loc;long v=-1;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){
  if(ver!=v){shared_lock<shared_mutex>l(mu);loc=atoms;v=ver;}
  // maximal al azar
  vector<int>o(R);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),g);Set s;
  for(int r:o){Set t=s;t.add(r);bool bad=false;for(auto&a:loc)if(a.has(r)&&a.sub(t)){bad=true;break;}if(!bad)s=t;}
  trials++;auto ls=s.list();vector<array<double,6>>V(ls.size());
  for(int q=0;q<60;q++){double lam[3];double sc[]={.1,.4,.8,1.5,3};double z=sc[g()%5];for(int j=0;j<3;j++)lam[j]=exp(z*Z(g));
   int m=0;for(size_t j=0;j<ls.size();j++)m=column(S,ls[j],lam,V[j]);if(G.solve(V,m)<=1e-6)continue;
   // soporte y reducción en este lambda
   vector<int>u;for(size_t j=0;j<ls.size();j++)if(G.k[j]>1e-9)u.push_back(ls[j]);
   auto feas=[&](vector<int>&x){vector<array<double,6>>W(x.size());for(size_t j=0;j<x.size();j++)column(S,x[j],lam,W[j]);return G.solve(W,m)>1e-6;};
   if(!feas(u))continue; 
   for(bool ch=true;ch;){ch=false;for(size_t j=0;j<u.size();j++){auto x=u;x.erase(x.begin()+j);Set t;for(int r:x)t.add(r);if(x.size()&&(feas(x)||P.find(G,t)>=0)){u=x;ch=true;break;}}
     if(ch){Set t;for(int r:u)t.add(r);int i=P.find(G,t);if(i>=0){for(int j=0;j<3;j++)lam[j]=P.L[i][j];m=P.M[i];}}}
   Set t;for(int r:u)t.add(r);hits++;addAtom(t);break;}
 }}
int main(int c,char**v){double T=atof(v[1]);const char*out=v[2];int nt=atoi(v[3]);if(c>4){ifstream f(v[4]);string l;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(s.cnt())addAtom(s);}}
 Pool P(3000,5);vector<thread>th;for(int i=0;i<nt;i++)th.emplace_back(work,i,T,ref(P));
 thread mon([&]{for(double t=0;t<T;t+=15){this_thread::sleep_for(chrono::seconds(15));shared_lock<shared_mutex>l(mu);map<int,int>h;for(auto&a:atoms)if(canon(S,a)==a)h[a.cnt()]++;printf("%.0fs ensayos %ld aciertos %ld átomos",t+15,trials.load(),hits.load());for(auto&x:h)printf(" %d:%d",x.first,x.second);puts("");fflush(stdout);}});
 for(auto&t:th)t.join();mon.join();ofstream f(out);for(auto&a:atoms)if(canon(S,a)==a){for(int r:a.list())f<<r<<" ";f<<"\n";}}
