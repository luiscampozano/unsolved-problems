// Prueba numérica de pesos: para las redes sin certificado de conos busca pesos positivos (P,Q) tales que P det J(x) + Q det J(y) >= 0 en todos los pares
// de estados estacionarios. Solo propone; el certificado exacto lo busca no_biestables_conos.py (PESO=...). Uso como biest4: imprime los pesos que resisten.
// Como biest.cpp, pero con CMA-ES (evolución con matriz de covarianza): más lento por intento y más hondo. Para redes de cuatro reacciones.
// Busca, para cada red, dos estados estacionarios estables (Routh-Hurwitz 3x3) con x=(1,1,1), y=lambda.
// Uso: [SD=2.0] [SALTA=ids.txt] biest4 redes.txt reinicios generaciones semilla parte partes. Solo búsqueda: scripts/biestables.py comprueba con fracciones.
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
static int MODO=getenv("MODO")?atoi(getenv("MODO")):0; // 0: Routh-Hurwitz completo; 2: solo el signo de los dos determinantes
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
  if(MODO==2)return nm(a3,s3);
  return min(min(nm(a1,s1),nm(a3,s3)),nm(a1*a2-a3,s1*s2));}

static double DT[2],DA[2]; // det J y suma de valores absolutos en los dos estados
static void dets(const vector<int>&N,const double*k,const double*z,const double*d,int w){double J[3][3]={{0}},A[3][3]={{0}};
  for(size_t t=0;t<N.size();t++){const R&r=rx[N[t]];double m=k[t]*pw(z[0],r.a[0])*pw(z[1],r.a[1])*pw(z[2],r.a[2]);
    for(int j=0;j<3;j++)if(r.a[j])for(int i=0;i<3;i++){double v=m*r.a[j]/z[j]*r.d[i];J[i][j]+=v;A[i][j]+=fabs(v);}}
  for(int i=0;i<3;i++){J[i][i]-=d[i];A[i][i]+=fabs(d[i]);}
  auto det=[&](double M[3][3],int s){return M[0][0]*(M[1][1]*M[2][2]+s*M[1][2]*M[2][1])+s*M[0][1]*(M[1][0]*M[2][2]+s*M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]+s*M[1][1]*M[2][0]);};
  DT[w]=det(J,-1);DA[w]=det(A,1);}
static const int NW=27+3*27; // peso w: monomio l^e (27) solo, o por W_i: P=W_i(y) l^e, Q=W_i(x), con W_i(z)=(u_i+producción de i por reacciones sin i en el reactivo)/z_i
static double score(const vector<int>&N,const double*p,double*u,double*d,int w){double l[3],k[8];
  for(int i=0;i<3;i++){bool f=true;for(int r:N)f&=!rx[r].d[i];l[i]=f?1:exp(p[i]);}
  for(size_t t=0;t<N.size();t++)k[t]=exp(p[3+t]);
  double z1[3]={1,1,1},s=1,g1[3],g2[3];
  for(int i=0;i<3;i++){double f1=0,f2=0,g=0;g1[i]=g2[i]=0;for(size_t t=0;t<N.size();t++){const R&r=rx[N[t]];double m=pw(l[0],r.a[0])*pw(l[1],r.a[1])*pw(l[2],r.a[2]);f1+=k[t]*r.d[i];f2+=k[t]*r.d[i]*m;g+=k[t]*abs(r.d[i])*(1+m);
      if(!r.a[i]&&r.d[i]>0){g1[i]+=k[t]*r.d[i];g2[i]+=k[t]*r.d[i]*m;}}
    if(g==0){u[i]=d[i]=1;continue;}
    double v=l[i]-1;if(fabs(v)<1e-3)return -2;d[i]=(f2-f1)/v;u[i]=d[i]-f1;double q=g/fabs(v);s=min(s,min(nm(d[i],q),nm(u[i],q+g)));}
  if(s<=0)return s-1;
  dets(N,k,z1,d,0);dets(N,k,l,d,1);double P=1,Q=1;int e=w%27,c=w/27-1;P=pow(l[0],e%3-1)*pow(l[1],e/3%3-1)*pow(l[2],e/9-1);
  if(c>=0){P*=(u[c]+g2[c])/l[c];Q=u[c]+g1[c];}
  return nm(-(P*DT[0]+Q*DT[1]),P*DA[0]+Q*DA[1]);}
typedef vector<double> V;
// autovalores por Jacobi: C = B diag(w) B'
static void eig(int n,double C[8][8],double B[8][8],double*w){double A[8][8];for(int i=0;i<n;i++)for(int j=0;j<n;j++){A[i][j]=C[i][j];B[i][j]=i==j;}
  for(int s=0;s<12;s++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=A[i][j]*A[i][j];if(o<1e-22)break;
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(fabs(A[p][q])<1e-300)continue;double th=(A[q][q]-A[p][p])/(2*A[p][q]),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),z=t*c;
      for(int k=0;k<n;k++){double a=A[k][p],b=A[k][q];A[k][p]=c*a-z*b;A[k][q]=z*a+c*b;}
      for(int k=0;k<n;k++){double a=A[p][k],b=A[q][k];A[p][k]=c*a-z*b;A[q][k]=z*a+c*b;}
      for(int k=0;k<n;k++){double a=B[k][p],b=B[k][q];B[k][p]=c*a-z*b;B[k][q]=z*a+c*b;}}}
  for(int i=0;i<n;i++)w[i]=max(A[i][i],1e-30);}
int main(int c,char**v){tabla();ifstream f(v[1]);int nr=atoi(v[2]),ng=atoi(v[3]),sem=atoi(v[4]),pa=atoi(v[5]),ps=atoi(v[6]);string L;int id=0;double sd=getenv("SD")?atof(getenv("SD")):2.0;
  const char*sal=getenv("SALTA");vector<char> ya(400000,0);if(sal){ifstream g(sal);int x;while(g>>x)ya[x]=1;}
  while(getline(f,L)){istringstream q(L);vector<int>N;int x;while(q>>x)N.push_back(x);if(N.empty())continue;id++;if(id%ps!=pa||ya[id])continue;
    mt19937_64 g(sem*100003ull+id);normal_distribution<double> no;const int n=3+N.size(),la=14,mu=7;bool hay=false;printf("%d",id);for(int wt=0;wt<NW;wt++){double best=-9,bp[8];double W[mu],sw=0,s2=0;
    for(int i=0;i<mu;i++){W[i]=log(mu+.5)-log(i+1.);sw+=W[i];}for(int i=0;i<mu;i++){W[i]/=sw;s2+=W[i]*W[i];}
    double me=1/s2,cs=(me+2)/(n+me+5),ds=1+cs+2*max(0.,sqrt((me-1)/(n+1))-1),cc=(4+me/n)/(n+4+2*me/n),c1=2/((n+1.3)*(n+1.3)+me),cm=min(1-c1,2*(me-2+1/me)/((n+2.)*(n+2.)+me)),chi=sqrt(n)*(1-1./(4*n)+1./(21.*n*n));
    for(int r=0;r<nr&&best<1e-9;r++){double m[8],C[8][8]={{0}},B[8][8],w[8],pc[8]={0},pp[8]={0},sg=1,u[3],d[3],s0=-9;
      for(int t=0;t<30;t++){double p[8];for(int i=0;i<n;i++)p[i]=sd*no(g);double e=score(N,p,u,d,wt);if(e>s0){s0=e;copy(p,p+n,m);}}
      for(int i=0;i<n;i++)C[i][i]=1;eig(n,C,B,w);double ant=-9;
      for(int G=0;G<ng;G++){static double X[14][8],Y[14][8];pair<double,int>o[14];
        for(int a=0;a<la;a++){double z[8];for(int i=0;i<n;i++)z[i]=sqrt(w[i])*no(g);for(int i=0;i<n;i++){Y[a][i]=0;for(int j=0;j<n;j++)Y[a][i]+=B[i][j]*z[j];X[a][i]=min(max(m[i]+sg*Y[a][i],-25.),25.);}double e=score(N,X[a],u,d,wt);if(!(e>-1e9))e=-1e9;o[a]={-e,a};}
        sort(o,o+la);if(-o[0].first>best){best=-o[0].first;copy(X[o[0].second],X[o[0].second]+n,bp);}if(best>1e-9)break;
        double y[8]={0};for(int k=0;k<mu;k++)for(int i=0;i<n;i++)y[i]+=W[k]*Y[o[k].second][i];
        double t[8],nn=0;for(int j=0;j<n;j++){t[j]=0;for(int i=0;i<n;i++)t[j]+=B[i][j]*y[i];t[j]/=sqrt(w[j]);}
        for(int i=0;i<n;i++){m[i]+=sg*y[i];double z=0;for(int j=0;j<n;j++)z+=B[i][j]*t[j];pp[i]=(1-cs)*pp[i]+sqrt(cs*(2-cs)*me)*z;nn+=pp[i]*pp[i];}
        nn=sqrt(nn);bool hs=nn/sqrt(1-pow(1-cs,2*(G+1)))/chi<1.4+2./(n+1);for(int i=0;i<n;i++)pc[i]=(1-cc)*pc[i]+(hs?sqrt(cc*(2-cc)*me):0)*y[i];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){double q=0;for(int k=0;k<mu;k++)q+=W[k]*Y[o[k].second][i]*Y[o[k].second][j];C[i][j]=(1-c1-cm)*C[i][j]+c1*pc[i]*pc[j]+cm*q;}
        sg*=exp(cs/ds*(nn/chi-1));sg=min(sg,1e2);if(G%3==2)eig(n,C,B,w);if(sg<1e-9)break;
        if(G%40==39){double z=-o[0].first;if(z<ant+1e-7*fabs(ant))break;ant=z;}}}
    if(best<1e-12)printf(" %d:%.0e",wt,best);}
    puts("");fflush(stdout);}
}
