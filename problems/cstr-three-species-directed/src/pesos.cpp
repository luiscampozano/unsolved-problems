// Por región: busca una red sin átomo no cubierta, y la cubre con un peso (rayo extremo) válido en todas las muestras de la región.
#include "core.h"
#include <thread>
#include <mutex>
Sys S(3);const int R=84;vector<Set>atoms;typedef array<double,6> V6;mutex pm;int MAXD=6,SEED=0;
struct Cert{array<int,5>t;Set s;};
struct Reg{int id;int ray[3][3];mt19937_64 g;vector<array<double,3>>L;vector<vector<V6>>C;Set useless;vector<Cert>certs;vector<Set>noncert;vector<Set>newat;
 void lam(const double*c,double*l){for(int i=0;i<3;i++)l[i]=exp(c[0]*ray[0][i]+c[1]*ray[1][i]+c[2]*ray[2][i]);}
 void push(const double*c){double l[3];lam(c,l);L.push_back({l[0],l[1],l[2]});C.emplace_back(R);for(int r=0;r<R;r++)column6(S,r,l,C.back()[r]);}
 bool act(int j)const{return ray[0][j/2]||ray[1][j/2]||ray[2][j/2];} // ¿lam_i != 1 en el estrato?
 void init(int NL){g.seed(id+100+1000*SEED);uniform_real_distribution<double>U(0,1);for(int i=0;i<NL;i++){double c[3];double lo=i%3==0?.2:.02,hi=i%3==0?.5:(i%3==1?1.2:2.0);for(int j=0;j<3;j++)c[j]=lo*pow(hi/lo,U(g));push(c);}
  for(int r=0;r<R;r++){bool u=true;for(auto&cc:C)for(double x:cc[r])if(x>1e-12)u=false;if(u)useless.add(r);}}
 bool nullv(int s,const array<int,5>&t,V6&w){double A[5][6];for(int i=0;i<5;i++){if(t[i]<6){for(int j=0;j<6;j++)A[i][j]=(j==t[i]);}else for(int j=0;j<6;j++)A[i][j]=C[s][t[i]-6][j];}
  int pc[5];bool used[6]={0};for(int i=0;i<5;i++){int pr=-1,pq=-1;double b=1e-9;for(int a=i;a<5;a++)for(int j=0;j<6;j++)if(!used[j]&&fabs(A[a][j])>b){b=fabs(A[a][j]);pr=a;pq=j;}if(pr<0)return false;swap_ranges(A[i],A[i]+6,A[pr]);used[pq]=1;pc[i]=pq;double p=A[i][pq];for(int j=0;j<6;j++)A[i][j]/=p;for(int a=0;a<5;a++)if(a!=i){double f=A[a][pq];if(f!=0)for(int j=0;j<6;j++)A[a][j]-=f*A[i][j];}}
  int fr=0;while(used[fr])fr++;w.fill(0);w[fr]=1;for(int i=0;i<5;i++)w[pc[i]]=-A[i][fr];double sm=0;for(double x:w)sm+=fabs(x);for(double&x:w){x/=sm;if(x<-1e-9)return false;if(x<0)x=0;}return true;}
 bool evalc(const array<int,5>&t,const Set&need,Set&out){vector<int>nl=need.list();Set m;for(int r=0;r<R;r++)m.add(r);for(size_t s=0;s<L.size();s++){V6 w;if(!nullv(s,t,w))return false;
   for(int r=0;r<R;r++)if(m.has(r)){double v=0;for(int j=0;j<6;j++)v+=w[j]*C[s][r][j];if(v>1e-9){if(need.has(r))return false;m.del(r);}}}out=m;return true;}
 // doble descripción en la muestra s: rayos de {w>=0, w.v_r<=0 para r en M}
 struct Ray{V6 w;Set t;};
 bool dd(int s,const vector<int>&M,vector<Ray>&rays){rays.clear();for(int j=0;j<6;j++)if(act(j)){Ray r;r.w.fill(0);r.w[j]=1;for(int i=0;i<6;i++)if(i!=j)r.t.add(i);rays.push_back(r);}
  for(int r:M){auto&v=C[s][r];vector<double>z;bool pos=false;for(auto&x:rays){double q=0;for(int j=0;j<6;j++)q+=v[j]*x.w[j];if(fabs(q)<1e-10)q=0;z.push_back(q);if(q>0)pos=true;}
   if(!pos){for(size_t i=0;i<rays.size();i++)if(z[i]==0)rays[i].t.add(6+r);continue;}
   vector<Ray>n;for(size_t i=0;i<rays.size();i++)if(z[i]<=0){n.push_back(rays[i]);if(z[i]==0)n.back().t.add(6+r);}
   for(size_t i=0;i<rays.size();i++)if(z[i]>0)for(size_t j=0;j<rays.size();j++)if(z[j]<0){Set c;c.w[0]=rays[i].t.w[0]&rays[j].t.w[0];c.w[1]=rays[i].t.w[1]&rays[j].t.w[1];if(c.cnt()<4)continue;bool adj=true;for(size_t k=0;k<rays.size();k++)if(k!=i&&k!=j&&c.sub(rays[k].t)){adj=false;break;}if(!adj)continue;
     Ray q;double sm=0;for(int a=0;a<6;a++){q.w[a]=z[i]*rays[j].w[a]-z[j]*rays[i].w[a];if(c.has(a))q.w[a]=0;sm+=q.w[a];}for(double&x:q.w)x/=sm;q.t=c;q.t.add(6+r);n.push_back(q);}
   rays=n;if(rays.empty())return false;if(rays.size()>4000)return true;}
  return true;}
 bool basis(int s,const Set&t,array<int,5>&b){double A[5][6];int pc[5];int n=0;for(int c:t.list()){V6 v;if(c<6){v.fill(0);v[c]=1;}else v=C[s][c-6];for(int i=0;i<n;i++){double f=v[pc[i]];for(int j=0;j<6;j++)v[j]-=f*A[i][j];}int q=0;for(int j=1;j<6;j++)if(fabs(v[j])>fabs(v[q]))q=j;if(fabs(v[q])<1e-7)continue;double p=v[q];for(int j=0;j<6;j++)A[n][j]=v[j]/p;pc[n]=q;for(int i=0;i<n;i++){double f=A[i][q];for(int j=0;j<6;j++)A[i][j]-=f*A[n][j];}b[n++]=c;if(n==5)return true;}return false;}
 bool tryCert(const Set&M,Cert&best){int bc=-1;for(int rep=0;rep<3;rep++){int s=(g()%(L.size()/3))*3;vector<Ray>rays;if(!dd(s,M.list(),rays))return false;for(auto&r:rays){array<int,5>b;if(!basis(s,r.t,b))continue;Set o;if(evalc(b,M,o)){int z=0;for(int q:b)z+=(q<6);int sc=o.cnt()+20*z;if(sc>bc){bc=sc;best={b,o};}}}if(bc>=0)return true;}return false;}
 long nodes;
 bool dfs(Set X,int depth,Set&out){if(++nodes>30000000)return false;int bj=-1,bs=999;for(size_t j=0;j<certs.size();j++)if(X.sub(certs[j].s)){int c=certs[j].s.cnt();if(R-c<bs){bs=R-c;bj=j;}}for(auto&q:noncert)if(q.sub(X))return false;
   if(bj<0){out=X;return true;}if(depth==MAXD)return false;vector<int>c;for(int r=0;r<R;r++)if(!certs[bj].s.has(r))c.push_back(r);shuffle(c.begin(),c.end(),g);
   for(int r:c){Set t=X;t.add(r);if(!visit(t))continue;bool bad=false;for(int a:at[r])if(atoms[a].sub(t)){bad=true;break;}if(bad)continue;if(dfs(t,depth+1,out))return true;}return false;}
 set<Set>seen;bool visit(const Set&t){return seen.insert(t).second;}
 vector<int>at[84];
 bool feas(const Set&M,int&s){Game G;auto l=M.list();vector<V6>V(l.size());for(s=0;s<(int)L.size();s++){int m=0;for(int q=0;q<6;q++)if(act(q)){for(size_t j=0;j<l.size();j++)V[j][m]=C[s][l[j]][q];m++;}if(G.solve(V,m)>1e-7)return true;}return false;}
 void run(double T){auto t0=chrono::steady_clock::now();for(size_t a=0;a<atoms.size();a++)for(int r:atoms[a].list())at[r].push_back(a);auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  string st="TIEMPO";int fromX=0,big=0;while(el()<T){nodes=0;seen.clear();Set X;if(!dfs(Set(),0,X)){st=nodes>30000000?"NODOS":"CUBIERTA";break;}
   vector<int>o(R);iota(o.begin(),o.end(),0);bool done=false;Cert c;
   for(int att=0;att<4&&!done;att++){shuffle(o.begin(),o.end(),g);Set M=X;for(int r:o)if(!M.has(r)){Set t=M;t.add(r);bool bad=false;for(int a:at[r])if(atoms[a].sub(t)){bad=true;break;}if(!bad)M=t;}
     if(tryCert(M,c)){done=true;big++;}}
   if(!done){Set M=X;if(tryCert(X,c)){done=true;fromX++;}}
   if(done){certs.push_back(c);}
   else{int s;if(feas(X,s)){newat.push_back(X);noncert.push_back(X);}else noncert.push_back(X);}
   if(certs.size()%200==0&&done){lock_guard<mutex>l(pm);printf("  región %d: pesos %zu (de X %d), sin peso único %zu, %.0fs nodos %ld\n",id,certs.size(),fromX,noncert.size(),el(),nodes);fflush(stdout);}}
  // podar
  vector<Cert>k;for(size_t i=0;i<certs.size();i++){bool d=false;for(size_t j=0;j<certs.size();j++)if(i!=j&&certs[i].s.sub(certs[j].s)&&(!(certs[i].s==certs[j].s)||j<i))d=true;if(!d)k.push_back(certs[i]);}certs=k;
  lock_guard<mutex>l(pm);printf("región %d %s: pesos %zu (desde X %d) sin peso único %zu átomos nuevos %zu inútiles %d nodos %ld %.0fs\n",id,st.c_str(),certs.size(),fromX,noncert.size(),newat.size(),useless.cnt(),nodes,el());fflush(stdout);}
};
int main(int c,char**a){if(getenv("MAXD"))MAXD=atoi(getenv("MAXD"));if(getenv("SEED"))SEED=atoi(getenv("SEED"));ifstream f(a[1]);string l;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(!s.cnt())continue;set<Set>q;for(int p=0;p<6;p++)q.insert(img(S,s,p));for(auto&x:q)atoms.push_back(x);}
 double T=atof(a[2]);int nt=atoi(a[3]);string out=a[4];vector<int>ids;for(int i=5;i<c;i++)ids.push_back(atoi(a[i]));vector<Reg>rg;ifstream h("catalog/estratos.txt");int nr=0;{string z;while(getline(h,z))if(z.size())nr++;h.clear();h.seekg(0);}rg.resize(nr);for(int i=0;i<nr;i++){rg[i].id=i;for(int x=0;x<3;x++)for(int y=0;y<3;y++)h>>rg[i].ray[x][y];}if(ids.empty())for(int i=0;i<nr;i++)ids.push_back(i);
 atomic<int>nx{0};vector<thread>th;for(int t=0;t<nt;t++)th.emplace_back([&]{int i;while((i=nx++)<(int)ids.size()){auto&r=rg[ids[i]];r.init(90);r.run(T);}});for(auto&t:th)t.join();
 for(int i:ids){auto&r=rg[i];ofstream o(out+"_"+to_string(i)+".txt");for(auto&q:r.certs){o<<"P";for(int x:q.t)o<<" "<<x;o<<" |";for(int x:q.s.list())o<<" "<<x;o<<"\n";}for(auto&q:r.noncert){o<<"X";for(int x:q.list())o<<" "<<x;o<<"\n";}for(auto&q:r.newat){o<<"N";for(int x:q.list())o<<" "<<x;o<<"\n";}}}
