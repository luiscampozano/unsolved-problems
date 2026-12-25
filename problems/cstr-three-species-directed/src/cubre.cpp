// Cobertura exacta, solo combinatoria (sin punto flotante): en cada región, ¿toda red sin átomo cabe en algún S_j?
// Entrada: átomos (órbitas) y archivo "región costo r1 r2 ...". Quita pesos caros mientras la cobertura se mantenga.
#include "core.h"
#include <thread>
Sys S(3);vector<Set>at;vector<int>by[84];struct Q{int id;double c;Set s;};
struct Cov{vector<Set>c;long nodes=0;unordered_set<string>seen;Set out;int maxd=0;
 bool dfs(const Set&X,int d){nodes++;maxd=max(maxd,d);int bj=-1,bs=999;for(size_t j=0;j<c.size();j++)if(X.sub(c[j])){int z=84-c[j].cnt();if(z<bs){bs=z;bj=j;}}if(bj<0){out=X;return true;}
  for(int r=0;r<84;r++)if(!c[bj].has(r)){Set t=X;t.add(r);if(!seen.insert(string((char*)t.w,16)).second)continue;bool bad=false;for(int a:by[r])if(at[a].sub(t)){bad=true;break;}if(!bad&&dfs(t,d+1))return true;}return false;}
 bool uncovered(){seen.clear();nodes=0;return dfs(Set(),0);} };
int main(int c,char**a){ifstream f(a[1]);string l;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(!s.cnt())continue;set<Set>q;for(int p=0;p<6;p++)q.insert(img(S,s,p));for(auto&x:q)at.push_back(x);}
 for(size_t i=0;i<at.size();i++)for(int r:at[i].list())by[r].push_back(i);
 map<int,vector<Q>>R;ifstream h(a[2]);int ln=0;while(getline(h,l)){istringstream is(l);int k,r;Q q;is>>k>>q.c;q.id=ln++;while(is>>r)q.s.add(r);R[k].push_back(q);}bool prune=c>4;ofstream o(a[3]);
 vector<int>ks;for(auto&x:R)ks.push_back(x.first);vector<string>msg(ks.size());vector<vector<Q>>keep(ks.size());atomic<int>nx{0};vector<thread>th;
 for(int t=0;t<4;t++)th.emplace_back([&]{int i;while((i=nx++)<(int)ks.size()){auto v=R[ks[i]];sort(v.begin(),v.end(),[](const Q&x,const Q&y){return x.c>y.c;});auto run=[&](const vector<Q>&w,Cov&C){C.c.clear();for(auto&q:w)C.c.push_back(q.s);return C.uncovered();};
   Cov C;ostringstream m;m<<"región "<<ks[i]<<" pesos "<<v.size();if(run(v,C)){m<<" SIN CUBRIR:";for(int r:C.out.list())m<<" "<<r;}else{if(prune)for(size_t j=0;j<v.size();){auto w=v;w.erase(w.begin()+j);Cov D;if(!run(w,D))v=w;else j++;}Cov D;run(v,D);double s=0;for(auto&q:v)s+=q.c;m<<" CUBIERTA con "<<v.size()<<" nodos "<<D.nodes<<" prof. "<<D.maxd<<" costo "<<s;keep[i]=v;}msg[i]=m.str();}});
 for(auto&t:th)t.join();for(size_t i=0;i<ks.size();i++){puts(msg[i].c_str());for(auto&q:keep[i])o<<q.id<<"\n";}}
