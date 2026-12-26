// Busca, para cada red, dos estados estacionarios estables (Routh-Hurwitz 3x3) con x=(1,1,1), y=lambda.
// Uso: [SD=2.0] [SALTA=ids.txt] biest atomos.txt reinicios pasos semilla parte partes. Solo búsqueda: scripts/biestables.py comprueba con fracciones.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <sstream>
#include <iostream>
#include <fstream>
using namespace std;
struct R{int a[3],d[3];}; vector<R> rx;
static void tabla(){int c[10][3]={{0,0,0},{1,0,0},{0,1,0},{0,0,1},{2,0,0},{1,1,0},{1,0,1},{0,2,0},{0,1,1},{0,0,2}};
  for(int i=0;i<10;i++)for(int j=0;j<10;j++){if(i==j)continue;int si=c[i][0]+c[i][1]+c[i][2],sj=c[j][0]+c[j][1]+c[j][2];
    if((si==0&&sj==1)||(si==1&&sj==0))continue;R r;for(int t=0;t<3;t++){r.a[t]=c[i][t];r.d[t]=c[j][t]-c[i][t];}rx.push_back(r);}}
static double pw(double x,int e){return e==0?1:e==1?x:x*x;}
static double nm(double q,double s){return q/(s+1e-300);}
static double hur(const vector<int>&N,const double*k,const double*z,const double*d){double J[3][3]={{0}},A[3][3]={{0}};
  for(size_t t=0;t<N.size();t++){const R&r=rx[N[t]];double m=k[t]*pw(z[0],r.a[0])*pw(z[1],r.a[1])*pw(z[2],r.a[2]);
    for(int j=0;j<3;j++)if(r.a[j])for(int i=0;i<3;i++){double v=m*r.a[j]/z[j]*r.d[i];J[i][j]+=v;A[i][j]+=fabs(v);}}
  for(int i=0;i<3;i++){J[i][i]-=d[i];A[i][i]+=fabs(d[i]);}
  auto mi=[&](double M[3][3],int i,int j,int s){return M[i][i]*M[j][j]+s*M[i][j]*M[j][i];};
  double a1=-(J[0][0]+J[1][1]+J[2][2]),s1=A[0][0]+A[1][1]+A[2][2];
  double a2=mi(J,0,1,-1)+mi(J,0,2,-1)+mi(J,1,2,-1),s2=mi(A,0,1,1)+mi(A,0,2,1)+mi(A,1,2,1);
  auto det=[&](double M[3][3],int s){return M[0][0]*(M[1][1]*M[2][2]+s*M[1][2]*M[2][1])+s*M[0][1]*(M[1][0]*M[2][2]+s*M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]+s*M[1][1]*M[2][0]);};
  double a3=-det(J,-1),s3=det(A,1);
  return min(min(nm(a1,s1),nm(a3,s3)),nm(a1*a2-a3,s1*s2));}
static double score(const vector<int>&N,const double*p,double*u,double*d){double l[3],k[8];for(int i=0;i<3;i++)l[i]=exp(p[i]);for(size_t t=0;t<N.size();t++)k[t]=exp(p[3+t]);
  double z1[3]={1,1,1},s=1;
  for(int i=0;i<3;i++){double f1=0,f2=0,g=0;for(size_t t=0;t<N.size();t++){const R&r=rx[N[t]];double m=pw(l[0],r.a[0])*pw(l[1],r.a[1])*pw(l[2],r.a[2]);f1+=k[t]*r.d[i];f2+=k[t]*r.d[i]*m;g+=k[t]*abs(r.d[i])*(1+m);}
    if(g==0){u[i]=d[i]=1;continue;} // especie que no reacciona
    double w=l[i]-1;if(fabs(w)<1e-3)return -2;d[i]=(f2-f1)/w;u[i]=d[i]-f1;double q=g/fabs(w);s=min(s,min(nm(d[i],q),nm(u[i],q+g)));}
  if(s<=0)return s-1;                       // primero, entradas y salidas positivas
  return min(s,min(hur(N,k,z1,d),hur(N,k,l,d)));}
int main(int c,char**v){tabla();ifstream f(v[1]);int nr=atoi(v[2]),np=atoi(v[3]),sem=atoi(v[4]),pa=atoi(v[5]),ps=atoi(v[6]);string L;int id=0;double sd=getenv("SD")?atof(getenv("SD")):2.0;const char*sal=getenv("SALTA");vector<char> ya(400000,0);if(sal){ifstream g(sal);int x;while(g>>x)ya[x]=1;}
  while(getline(f,L)){istringstream q(L);vector<int>N;int x;while(q>>x)N.push_back(x);if(N.empty())continue;id++;if(id%ps!=pa||ya[id])continue;
    mt19937_64 g(sem*100003+id);normal_distribution<double> no;int n=3+N.size();double best=-9,bp[11];
    for(int r=0;r<nr;r++){double p[11],u[3],d[3];for(int i=0;i<n;i++)p[i]=sd*no(g);double s=score(N,p,u,d),h=1;
      for(int t=0;t<np;t++){double q[11];for(int i=0;i<n;i++)q[i]=p[i]+h*no(g);double e=score(N,q,u,d);if(e>s){s=e;copy(q,q+n,p);h=min(h*1.6,3.0);}else h=max(h*.93,1e-4);}
      if(s>best){best=s;copy(p,p+n,bp);} if(best>1e-3)break;}
    printf("%d %.3e",id,best);for(int i=0;i<n;i++)printf(" %.10g",bp[i]);puts("");fflush(stdout);}
}
