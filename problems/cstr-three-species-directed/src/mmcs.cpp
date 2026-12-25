// Todos los conjuntos maximales sin átomo = complementos de los transversales mínimos (algoritmo MMCS de Murakami y Uno).
#include "core.h"
Sys S(3);vector<Set>E;int m,Wd;typedef vector<u64>BS;vector<BS>vh;vector<BS>crit;vector<int>sol;Set solS;long cnt=0,nodes=0;long hist[90];FILE*out;double T;auto t0=chrono::steady_clock::now();bool stopf=false;
bool any(const BS&a){for(u64 x:a)if(x)return true;return false;}
void rec(BS&unc,Set cand){ if(stopf)return; if((++nodes&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T){stopf=true;return;}
 int best=-1,bs=999;for(int w=0;w<Wd;w++){u64 x=unc[w];while(x){int e=w*64+__builtin_ctzll(x);x&=x-1;int s=__builtin_popcountll(E[e].w[0]&cand.w[0])+__builtin_popcountll(E[e].w[1]&cand.w[1]);if(s<bs){bs=s;best=e;if(!s)return;}}}
 if(best<0){cnt++;hist[84-sol.size()]++;if(out){Set M;for(int i=0;i<84;i++)if(!solS.has(i))M.add(i);if(canon(S,M)==M)fprintf(out,"%016llx %016llx\n",M.w[1],M.w[0]);}return;}
 Set C;C.w[0]=E[best].w[0]&cand.w[0];C.w[1]=E[best].w[1]&cand.w[1];cand.w[0]&=~C.w[0];cand.w[1]&=~C.w[1];
 for(int v:C.list()){ // comprobar criticidad
  bool ok=true;vector<BS>old;for(size_t i=0;i<sol.size();i++){old.push_back(crit[i]);u64 a=0;for(int w=0;w<Wd;w++){crit[i][w]&=~vh[v][w];a|=crit[i][w];}if(!a){ok=false;break;}}
  if(ok){BS nc(Wd),nu(Wd);for(int w=0;w<Wd;w++){nc[w]=unc[w]&vh[v][w];nu[w]=unc[w]&~vh[v][w];}crit.push_back(nc);sol.push_back(v);solS.add(v);rec(nu,cand);crit.pop_back();sol.pop_back();solS.del(v);}
  for(size_t i=0;i<old.size();i++)crit[i]=old[i]; if(ok)cand.add(v); if(stopf)return; }
}
int main(int c,char**a){ifstream f(a[1]);T=atof(a[2]);out=c>3?fopen(a[3],"w"):0;string l;while(getline(f,l)){istringstream is(l);Set s;int r;while(is>>r)s.add(r);if(!s.cnt())continue;set<Set>q;for(int p=0;p<6;p++)q.insert(img(S,s,p));for(auto&x:q)E.push_back(x);}
 m=E.size();Wd=(m+63)/64;vh.assign(84,BS(Wd));for(int e=0;e<m;e++)for(int v:E[e].list())vh[v][e>>6]|=1ull<<(e&63);
 BS u(Wd);for(int e=0;e<m;e++)u[e>>6]|=1ull<<(e&63);Set cand;for(int i=0;i<84;i++)cand.add(i);rec(u,cand);
 printf("átomos %d nodos %ld maximales %ld %s\n",m,nodes,cnt,stopf?"(incompleto)":"(completo)");for(int i=0;i<90;i++)if(hist[i])printf("%d:%ld ",i,hist[i]);puts("");}
