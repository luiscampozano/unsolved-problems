// Para cada muestra de un cono, que certificados (n+1 desigualdades C y peso w) dan todos los coeficientes del signo bueno. Solo propone: numeros de maquina.
// g++ -O3 -march=native -shared -fPIC -o muestras.so src/muestras.cpp
#include <bits/stdc++.h>
#include "tab_conos.h"
using namespace std; typedef long double R;
struct Ev{int m;R H[10][4],J[2][3][3][4];};   // J[w][i][j][t] lineal en k
static void prep(const int*n,int m,const R*l,const int*s,Ev&e){e.m=m;for(int t=0;t<m;t++)for(int j=0;j<m;j++)e.H[t][j]=t==j;
 for(int t=0;t<m;t++){int r=n[t];R mo=1;for(int i=0;i<3;i++)for(int q=0;q<RA[r][i];q++)mo*=l[i];
  for(int i=0;i<3;i++){R a=DD[r][i]*(mo-1),v=l[i]-1;e.H[m+i][t]=a*s[i];e.H[m+3+i][t]=(a-DD[r][i]*v)*s[i];
   for(int j=0;j<3;j++){e.J[0][i][j][t]=DD[r][i]*RA[r][j]-(i==j?a/v:0);e.J[1][i][j][t]=DD[r][i]*mo*RA[r][j]/l[j]-(i==j?a/v:0);}}}}
static R det4(R a[4][4],int n){R d=1;for(int c=0;c<n;c++){int p=c;for(int i=c+1;i<n;i++)if(fabsl(a[i][c])>fabsl(a[p][c]))p=i;if(a[p][c]==0)return 0;if(p!=c){for(int j=0;j<n;j++)swap(a[p][j],a[c][j]);d=-d;}d*=a[c][c];for(int i=c+1;i<n;i++){R f=a[i][c]/a[c][c];for(int j=c;j<n;j++)a[i][j]-=f*a[c][j];}}return d;}
static bool rayos(const Ev&e,const int*C,vector<array<R,4>>&g){int m=e.m;R al[5];R mx=0;for(int j=0;j<=m;j++){R a[4][4];int q=0;for(int p=0;p<=m;p++)if(p!=j){for(int c=0;c<m;c++)a[q][c]=e.H[C[p]][c];q++;}al[j]=det4(a,m)*(j%2?-1:1);mx=max(mx,fabsl(al[j]));}
 if(mx==0)return false;vector<int>I,Jn,Z;for(int j=0;j<=m;j++)(al[j]>1e-12*mx?I:al[j]<-1e-12*mx?Jn:Z).push_back(j);g.clear();if(I.empty()||Jn.empty())return true;
 vector<pair<int,int>>P;for(int i:I)for(int j:Jn)P.push_back({i,j});for(int z:Z)P.push_back({I[0],z});
 for(auto[i,j]:P){array<R,4>x;R w=0,nn=0;for(int c=0;c<m;c++){R a[4][4];int q=0;for(int p=0;p<=m;p++)if(p!=i&&p!=j){int y=0;for(int cc=0;cc<m;cc++)if(cc!=c)a[q][y++]=e.H[C[p]][cc];q++;}x[c]=det4(a,m-1)*(c%2?-1:1);w+=x[c]*e.H[C[j]][c];nn+=fabsl(x[c]);}
  if(w==0||nn==0)return false;for(int c=0;c<m;c++)x[c]*=(w>0?1:-1)/nn;g.push_back(x);}return true;}
static void inter(const Ev&e,const vector<array<R,4>>&g,R&lo,R&hi){int r=g.size(),m=e.m;static R M[2][12][3][3];for(int w=0;w<2;w++)for(int a=0;a<r;a++)for(int i=0;i<3;i++)for(int j=0;j<3;j++){R s=0;for(int t=0;t<m;t++)s+=e.J[w][i][j][t]*g[a][t];M[w][a][i][j]=s;}
 lo=0;hi=1e300;auto D3=[&](int w,int a,int b,int c){auto&A=M[w][a];auto&B=M[w][b];auto&Q=M[w][c];return A[0][0]*(B[1][1]*Q[2][2]-B[1][2]*Q[2][1])-A[0][1]*(B[1][0]*Q[2][2]-B[1][2]*Q[2][0])+A[0][2]*(B[1][0]*Q[2][1]-B[1][1]*Q[2][0]);};
 for(int a=0;a<r;a++)for(int b=a;b<r;b++)for(int c=b;c<r;c++){R v[2];for(int w=0;w<2;w++){int p[3]={a,b,c};R s=0,ab=0;do{R x=D3(w,p[0],p[1],p[2]);s+=x;ab+=fabsl(x);}while(next_permutation(p,p+3));v[w]=fabsl(s)<1e-11*ab?0:s;}
  if(v[1]>0){if(v[0]<0)lo=max(lo,-v[0]/v[1]);}else if(v[1]<0){if(v[0]<=0){hi=-1;return;}hi=min(hi,v[0]/-v[1]);}else if(v[0]<0){hi=-1;return;}}}


// bits[p*(nc*NW)+q*NW+w]; pesos: 0: P=1,Q=0; 1: P=0,Q=1; 2+: Q/P = l^E[w-2]. Devuelve nc (combinaciones de m+1 de las m+6, en orden de mascara)
extern "C" int muestras(const int*n,int m,int K,const double*T,int ns,const int*E,int ne,unsigned char*bits){vector<vector<int>>Cs;for(int b=0;b<(1<<(m+6));b++)if(__builtin_popcount(b)==m+1){vector<int>q;for(int i=0;i<m+6;i++)if(b>>i&1)q.push_back(i);Cs.push_back(q);}
 int nc=Cs.size(),NW=2+ne;if(!bits)return nc;for(int p=0;p<ns;p++){R l[3]={1,1,1};for(int h=0;h<3;h++)for(int i=0;i<3;i++)l[i]*=powl(1+(R)T[3*p+h],EST[K][h][i]);Ev e;prep(n,m,l,SV[K],e);unsigned char*o=bits+(size_t)p*nc*NW;memset(o,0,(size_t)nc*NW);
  for(int q=0;q<nc;q++,o+=NW){vector<array<R,4>>g;if(!rayos(e,Cs[q].data(),g))continue;if(g.empty()){memset(o,1,NW);continue;}R lo,hi;inter(e,g,lo,hi);if(hi<=0)continue;if(lo<=0)o[0]=1;if(hi>=1e299)o[1]=1;
   for(int w=0;w<ne;w++){R x=powl(l[0],E[3*w])*powl(l[1],E[3*w+1])*powl(l[2],E[3*w+2]);if(x>=lo*(1+1e-9)&&x<=hi*(1-1e-9))o[2+w]=1;}}}return nc;}
