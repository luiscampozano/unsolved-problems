// Criba numérica de no_biestables_conos.py, en C++ (biblioteca para ctypes). Fijado l, prueba los subconjuntos C de m+1 desigualdades de las m+6: calcula
// los rayos y mira si P det J(x) + Q det J(y) tiene todos los coeficientes del signo bueno para cada peso (P,Q). Solo propone: lo exacto va aparte.
// g++ -O3 -march=native -shared -fPIC -o candidatos.so src/candidatos.cpp
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;
typedef double M3[3][3];
static double det(int n,const double*a){ // eliminación con pivote
  double b[25];memcpy(b,a,n*n*sizeof(double));double d=1;
  for(int c=0;c<n;c++){int p=c;for(int i=c+1;i<n;i++)if(fabs(b[i*n+c])>fabs(b[p*n+c]))p=i;if(b[p*n+c]==0)return 0;
    if(p!=c){for(int j=0;j<n;j++)swap(b[p*n+j],b[c*n+j]);d=-d;}d*=b[c*n+c];
    for(int i=c+1;i<n;i++){double f=b[i*n+c]/b[c*n+c];for(int j=c;j<n;j++)b[i*n+j]-=f*b[c*n+j];}}
  return d;}
static const int PE[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
static double pol(const M3&A,const M3&B,const M3&C,bool ab){double s=0;for(int p=0;p<6;p++){double q=1;const int*e=PE[p];
    // permanente de las tres matrices repartidas por filas
    double t=A[0][e[0]]*(B[1][e[1]]*C[2][e[2]]+C[1][e[1]]*B[2][e[2]])+B[0][e[0]]*(A[1][e[1]]*C[2][e[2]]+C[1][e[1]]*A[2][e[2]])+C[0][e[0]]*(A[1][e[1]]*B[2][e[2]]+B[1][e[1]]*A[2][e[2]]);
    if(!ab&&p>2)q=-1;s+=q*t;}return s;}
extern "C" int cand(int m,const double*H,const double*J1,const double*J2,int nw,const double*W1,const double*W2,int*out,int mx){
  // H: (m+6) x m; J1,J2: m x 9; peso w: W1[w*(m+1)] constante y luego m coeficientes lineales en k (igual W2). Salida: máscara de C, rayos (0 inf, 99 inf con ceros), peso (-1 en inf)
  int n=m+6,no=0;vector<int>C(m+1);for(int i=0;i<=m;i++)C[i]=i;
  while(1){
    double al[6];bool z[6];int nz=0;
    for(int p=0;p<=m;p++){double a[25];int q=0;for(int j=0;j<=m;j++)if(j!=p){memcpy(a+q*m,H+C[j]*m,m*sizeof(double));q++;}al[p]=(p%2?-1:1)*det(m,a);z[p]=fabs(al[p])<1e-9;nz+=z[p];}
    if(nz<=m){int I[6],J[6],ni=0,nj=0;for(int p=0;p<=m;p++)if(!z[p]){if(al[p]>0)I[ni++]=p;else J[nj++]=p;}
      int mk=0;for(int c:C)mk|=1<<c;
      if(!ni||!nj){if(no<mx){out[3*no]=mk;out[3*no+1]=nz?99:0;out[3*no+2]=-1;no++;}}
      else{int R[16][2],nr=0;for(int i=0;i<ni;i++)for(int j=0;j<nj;j++){R[nr][0]=I[i];R[nr++][1]=J[j];}for(int p=0;p<=m;p++)if(z[p]){R[nr][0]=I[0];R[nr++][1]=p;}
        if(nr<=12){static thread_local double g[16][5];static thread_local M3 X[16],Y[16],XA[16],YA[16];bool mal=false;
          for(int r=0;r<nr;r++){double M[25];int q=0;for(int j=0;j<=m;j++)if(j!=R[r][0]&&j!=R[r][1]){memcpy(M+q*m,H+C[j]*m,m*sizeof(double));q++;}
            double nn=0;for(int c=0;c<m;c++){double a[16];for(int i=0;i<m-1;i++){int t=0;for(int j=0;j<m;j++)if(j!=c)a[i*(m-1)+t++]=M[i*m+j];}g[r][c]=(c%2?-1:1)*det(m-1,a);nn+=g[r][c]*g[r][c];}
            double s=0;for(int c=0;c<m;c++)s+=H[C[R[r][1]]*m+c]*g[r][c];nn=sqrt(nn);if(nn<1e-300||s==0){mal=true;break;}nn=(s>0?1:-1)/nn;for(int c=0;c<m;c++)g[r][c]*=nn;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++){double x=0,y=0;for(int c=0;c<m;c++){x+=g[r][c]*J1[c*9+3*i+j];y+=g[r][c]*J2[c*9+3*i+j];}X[r][i][j]=x;Y[r][i][j]=y;XA[r][i][j]=fabs(x);YA[r][i][j]=fabs(y);}}
          if(!mal){static thread_local double TX[16][16][16],TY[16][16][16],AX[16][16][16],AY[16][16][16];
            for(int a=0;a<nr;a++)for(int b=a;b<nr;b++)for(int c=b;c<nr;c++){double x=pol(X[a],X[b],X[c],0),y=pol(Y[a],Y[b],Y[c],0),xa=pol(XA[a],XA[b],XA[c],1),ya=pol(YA[a],YA[b],YA[c],1);
              // tensor simétrico: guarda todas las permutaciones
              int e[3]={a,b,c};for(auto&p:PE){int i=e[p[0]],j=e[p[1]],k=e[p[2]];TX[i][j][k]=x;TY[i][j][k]=y;AX[i][j][k]=xa;AY[i][j][k]=ya;}}
            for(int w=0;w<nw;w++){const double*w1=W1+w*(m+1),*w2=W2+w*(m+1);bool ok=true;bool lin=w1[0]==0&&w2[0]==0;
              if(!lin){for(int a=0;a<nr&&ok;a++)for(int b=a;b<nr&&ok;b++)for(int c=b;c<nr;c++){double t=w1[0]*TX[a][b][c]+w2[0]*TY[a][b][c],ta=w1[0]*AX[a][b][c]+w2[0]*AY[a][b][c];if(t<-1e-8*ta-1e-300){ok=false;break;}}}
              else{double u[16],v[16];for(int r=0;r<nr;r++){u[r]=v[r]=0;for(int c=0;c<m;c++){u[r]+=w1[c+1]*g[r][c];v[r]+=w2[c+1]*g[r][c];}}
                for(int a=0;a<nr&&ok;a++)for(int b=a;b<nr&&ok;b++)for(int c=b;c<nr&&ok;c++)for(int d=c;d<nr;d++){double t=0,ta=0;int e[4]={a,b,c,d};
                  for(int q=0;q<4;q++){int h[3],s=0;for(int j=0;j<4;j++)if(j!=q)h[s++]=e[j];t+=u[e[q]]*TX[h[0]][h[1]][h[2]]+v[e[q]]*TY[h[0]][h[1]][h[2]];ta+=fabs(u[e[q]])*AX[h[0]][h[1]][h[2]]+fabs(v[e[q]])*AY[h[0]][h[1]][h[2]];}
                  if(t<-1e-8*ta-1e-300){ok=false;break;}}}
              if(ok&&no<mx){out[3*no]=mk;out[3*no+1]=nr;out[3*no+2]=w;no++;}}}}}}
    int i=m;while(i>=0&&C[i]==n-1-m+i)i--;if(i<0)break;C[i]++;for(int j=i+1;j<=m;j++)C[j]=C[j-1]+1;}
  return no;}
