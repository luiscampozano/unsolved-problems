// Prueba del núcleo con dos especies: enumera todos los mínimos por tamaño probando muchos lambda.
#include "core.h"
int main(int c,char**v){int n=atoi(v[1]),K=atoi(v[2]),NL=atoi(v[3]);Sys S(n);int R=S.rx.size();fprintf(stderr,"complejos %zu reacciones %d perms %zu\n",S.cx.size(),R,S.perm.size());
 mt19937_64 g(1);normal_distribution<double>Z;vector<array<double,3>>L;double sc[]={.05,.3,1,2.5,6};
 for(int i=0;i<NL;i++){array<double,3>l={1,1,1};double s=sc[i%5];for(int j=0;j<n;j++)l[j]=exp(s*Z(g));if(i%4==3)l[g()%n]=1;L.push_back(l);}
 vector<vector<array<double,6>>>C(NL,vector<array<double,6>>(R));vector<int>M(NL);for(int i=0;i<NL;i++)for(int r=0;r<R;r++)M[i]=column(S,r,L[i].data(),C[i][r]);
 vector<Set>atoms;Game G;
 for(int k=1;k<=K;k++){vector<Set>nw;long tested=0;vector<int>idx;
  function<void(int,Set)>rec=[&](int st,Set s){ for(auto&a:atoms)if(a.sub(s))return; if((int)idx.size()==k){ if(!(canon(S,s)==s))return; tested++;
     vector<array<double,6>>V(k);for(int i=0;i<NL;i++){for(int j=0;j<k;j++)V[j]=C[i][idx[j]];if(G.solve(V,M[i])>1e-7){nw.push_back(s);return;}}return;}
   for(int r=st;r<R;r++){idx.push_back(r);Set t=s;t.add(r);rec(r+1,t);idx.pop_back();}};
  rec(0,Set());int o=nw.size();for(auto&s:nw){set<Set>q;for(size_t p=0;p<S.perm.size();p++)q.insert(img(S,s,p));for(auto&x:q)atoms.push_back(x);}
  printf("tamaño %d: órbitas probadas %ld, átomos nuevos %d\n",k,tested,o);for(auto&s:nw){if(n==2||k<=2){for(int r:s.list())printf(" %s",S.name(r).c_str());puts("");}}fflush(stdout);}
}
