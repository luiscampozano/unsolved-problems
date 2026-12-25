// Para cada red de la lista: el lambda racional sencillo con mayor holgura. Salida: índice, índices de lambda, valor.
#include "core.h"
#include <thread>
int main(int c,char**a){Sys S(3);vector<Set>N;ifstream f(a[1]);string l;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(s.cnt())N.push_back(s);}
 vector<array<int,2>>q={{1,1}};for(int i=2;i<=12;i++){q.push_back({i,1});q.push_back({1,i});}for(int i:{15,20,30,50,100}){q.push_back({i,1});q.push_back({1,i});}for(auto p:vector<array<int,2>>{{3,2},{4,3},{5,4},{5,2},{5,3},{7,4},{6,5},{11,10}}){q.push_back(p);q.push_back({p[1],p[0]});}
 int Q=q.size();vector<vector<array<double,6>>>C;vector<int>M;vector<array<int,3>>I;for(int i=0;i<Q;i++)for(int j=0;j<Q;j++)for(int k=0;k<Q;k++){if(!i&&!j&&!k)continue;double L[3]={double(q[i][0])/q[i][1],double(q[j][0])/q[j][1],double(q[k][0])/q[k][1]};I.push_back({i,j,k});C.emplace_back(84);int m=0;for(int r=0;r<84;r++)m=column(S,r,L,C.back()[r]);M.push_back(m);}
 vector<string>out(N.size());atomic<int>nx{0};vector<thread>th;for(int t=0;t<atoi(a[2]);t++)th.emplace_back([&]{Game G;int n;while((n=nx++)<(int)N.size()){auto L=N[n].list();vector<array<double,6>>V(L.size());double b=-9;int bi=-1;bool gen=false;for(size_t i=0;i<I.size();i++){for(size_t j=0;j<L.size();j++)V[j]=C[i][L[j]];double v=G.solve(V,M[i]);int cpx=0;for(int z:I[i])cpx+=q[z][0]+q[z][1];v-=0;bool ge=I[i][0]&&I[i][1]&&I[i][2];double z=v/cpx; // se prefieren estados distintos en las tres especies
   if(v>1e-9&&((ge&&!gen)||(ge==gen&&z>b))){b=z;bi=i;gen=ge;}}
  ostringstream o;for(int r:L)o<<r<<" ";o<<"| ";if(bi>=0)for(int z:I[bi])o<<q[z][0]<<"/"<<q[z][1]<<" ";o<<"| "<<b;out[n]=o.str();}});for(auto&t:th)t.join();for(auto&s:out)puts(s.c_str());}
