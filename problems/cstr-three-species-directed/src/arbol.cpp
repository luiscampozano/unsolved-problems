// Árbol de cobertura por región. Estado: X = reacciones que la red tiene, B = reacciones que no tiene.
//   L j      hoja: el complemento de S_j está en B, así que la red cabe en S_j
//   K a r    bloqueo: el átomo a está en X + r, así que la red no tiene r
//   D r t t  división: la red tiene r / no tiene r
// Salida en preorden, un archivo por región. Uso: arbol atomos.txt pesos.txt prefijo
#include "core.h"
#include <thread>
Sys S(3);vector<Set>at;vector<int>by[84];const u64 HI=(1ull<<20)-1;
Set minus_(const Set&a,const Set&b){Set z;z.w[0]=a.w[0]&~b.w[0];z.w[1]=a.w[1]&~b.w[1]&HI;return z;} Set FULL(){Set z;z.w[0]=~0ull;z.w[1]=HI;return z;}
int main(int c,char**a){ifstream f(a[1]);string l;set<Set>all;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(s.cnt())for(int p=0;p<6;p++)all.insert(img(S,s,p));}
 at.assign(all.begin(),all.end());{ofstream o(string(a[3])+"_atomos.txt");for(auto&x:at)o<<x.w[1]<<" "<<x.w[0]<<"\n";}
 for(size_t i=0;i<at.size();i++)for(int r:at[i].list())by[r].push_back(i);map<int,vector<Set>>R;ifstream h(a[2]);while(getline(h,l)){istringstream is(l);int k,r;double z;Set q;is>>k>>z;while(is>>r)q.add(r);R[k].push_back(q);}
 vector<thread>th;for(int t=0;t<4;t++)th.emplace_back([&,t]{for(auto&kv:R)if(kv.first%4==t){auto&C=kv.second;vector<Set>CC;for(auto&s:C)CC.push_back(minus_(FULL(),s));long nl=0,nk=0,nd=0;int md=0;ostringstream o;set<int>used;
  function<void(Set,Set,int)>go=[&](Set X,Set B,int d){md=max(md,d);vector<int>wh(84,-1);Set A=B;
   for(int r=0;r<84;r++)if(!X.has(r)&&!B.has(r)){Set u=X;u.add(r);int be=-1;for(int i:by[r])if(at[i].sub(u)){if(be<0||(used.count(i)&&!used.count(be)))be=i;}if(be>=0){A.add(r);wh[r]=be;}}
   int bj=-1,bs=9999;for(size_t j=0;j<C.size();j++)if(X.sub(C[j])){int n=minus_(CC[j],A).cnt()*100+minus_(CC[j],B).cnt();if(n<bs){bs=n;bj=j;}}
   Set need=minus_(CC[bj],B);
   if(bs<100){for(int r:need.list()){nk++;used.insert(wh[r]);o<<"K "<<wh[r]<<" "<<r<<"\n";B.add(r);}nl++;o<<"L "<<bj<<"\n";return;}
   // elegir r: el que más conviene al pasar a "tiene r"
   int br=-1;long bv=LONG_MAX;for(int r:minus_(CC[bj],A).list()){Set u=X;u.add(r);Set A2=A;for(int q=0;q<84;q++)if(!u.has(q)&&!A2.has(q)){Set w=u;w.add(q);for(int i:by[q])if(at[i].sub(w)){A2.add(q);break;}}
     int m=9999;for(size_t j=0;j<C.size();j++)if(u.sub(C[j]))m=min(m,minus_(CC[j],A2).cnt());if(m<bv){bv=m;br=r;}}
   // bloqueos que sirven a las dos ramas
   for(int r:need.list())if(A.has(r)&&!B.has(r)){nk++;used.insert(wh[r]);o<<"K "<<wh[r]<<" "<<r<<"\n";B.add(r);}
   nd++;o<<"D "<<br<<"\n";Set u=X;u.add(br);go(u,B,d+1);Set v=B;v.add(br);go(X,v,d+1);};
  go(Set(),Set(),0);ofstream(string(a[3])+"_"+to_string(kv.first)+".txt")<<o.str();printf("región %d divisiones %ld hojas %ld bloqueos %ld átomos usados %zu prof. %d\n",kv.first,nd,nl,nk,used.size(),md);fflush(stdout);}});for(auto&t:th)t.join();}
