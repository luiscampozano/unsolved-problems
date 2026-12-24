// Search for two stable positive states with common constants.  Points p=(1,1) and q, constants k>0 of the reactions of S.
// The flows u, d are forced (linear 2x2 system per species).  Objective: smallest of the normalised u1,u2,d1,d2,det(p),det(q);
// value > 0 means bistable (traces are automatic, and re-checked exactly in Python).
#include <bits/stdc++.h>
using namespace std;
static int CX[6][2]={{0,0},{1,0},{0,1},{2,0},{1,1},{0,2}}; static int R[26][4]; static bool init_=false;
static void init(){ int t=0; for(int a=0;a<6;a++)for(int b=0;b<6;b++){ if(a==b)continue; if((a==0&&(b==1||b==2))||(b==0&&(a==1||a==2)))continue;
  R[t][0]=CX[a][0];R[t][1]=CX[a][1];R[t][2]=CX[b][0]-CX[a][0];R[t][3]=CX[b][1]-CX[a][1];t++; } init_=true; }
static inline double pw(double x,int n){return n==0?1:n==1?x:x*x;}
static int EQ=-1; // if >=0: that constant is solved from d1=d2 (equal removal) instead of being free
static double val(const vector<int>&S,const double*z0){ // z = log x, log y of q, log k
  vector<double> zz; const double*z=z0; if(EQ>=0){ zz.assign(z0,z0+S.size()+2); double x=exp(z0[0]),y=exp(z0[1]),rest=0,co=0; if(fabs(x-1)<1e-6||fabs(y-1)<1e-6)return -2;
    for(size_t j=0;j<S.size();j++){ const int*r=R[S[j]]; double w=(pw(x,r[0])*pw(y,r[1])-1)*(r[2]/(x-1)-r[3]/(y-1)); if((int)j==EQ)co=w; else rest+=w*exp(z0[2+j]); }
    double k=-rest/co; if(!(k>1e-9&&k<1e9))return -2; zz[2+EQ]=log(k); z=zz.data(); }
  double x=exp(z[0]),y=exp(z[1]); int m=S.size(); double c[2][2]={{0,0},{0,0}},ab[2]={0,0}; double J[2][2][2]={}; double Dg[2]={0,0};
  for(int j=0;j<m;j++){ const int*r=R[S[j]]; double k=exp(z[2+j]); double mp=k,mq=k*pw(x,r[0])*pw(y,r[1]);
    for(int i=0;i<2;i++){ double C=r[2+i]; c[i][0]+=C*mp; c[i][1]+=C*mq; ab[i]+=fabs(C)*(mp+mq/(i?y:x)); }
    for(int i=0;i<2;i++)for(int l=0;l<2;l++){ J[0][i][l]+=r[2+i]*r[l]*mp; J[1][i][l]+=r[2+i]*r[l]*mq; } } // J diag(x,y)
  double q[2]={x,y},d[2],u[2],v=1; for(int i=0;i<2;i++){ if(fabs(q[i]-1)<1e-6)return -2; d[i]=(c[i][1]-c[i][0])/(q[i]-1); u[i]=d[i]-c[i][0];
    if(ab[i]==0){return -2;} v=min(v,min(d[i],u[i])/ab[i]); }
  for(int s=0;s<2;s++){ double X=s?x:1,Y=s?y:1; double a=J[s][0][0]-d[0]*X,b=J[s][0][1],e=J[s][1][0],f=J[s][1][1]-d[1]*Y; double D=a*f-b*e;
    v=min(v,D/(fabs(a*f)+fabs(b*e)+1e-300)); }
  return v; }
extern "C" void set_eq(int j){EQ=j;}
extern "C" double climb(const int*s,int m,int starts,int steps,unsigned long seed,double goal,double*out){ if(!init_)init(); vector<int> S(s,s+m); int n=m+2;
  mt19937_64 g(seed); normal_distribution<double> G; uniform_real_distribution<double> U; vector<double> z(n),w(n); double B=-9;
  for(int t=0;t<starts;t++){ double sp=1+3*U(g); for(auto&a:z)a=G(g)*sp; double v=val(S,z.data()); double h=1.0; 
    for(int i=0;i<steps;i++){ w=z; double r=h*exp(-3*U(g)); if(U(g)<0.5){ w[(int)(U(g)*n)]+=G(g)*r*2; } else for(auto&a:w)a+=G(g)*r;
      bool ok=true; for(auto a:w) if(fabs(a)>25)ok=false; if(!ok)continue; double e=val(S,w.data()); if(e>v){v=e;z=w;h=min(2.0,h*1.3);} else h=max(1e-3,h*0.99); if(v>goal)break; }
    if(v>B){B=v; copy(z.begin(),z.end(),out);} if(B>goal)break; }
  return B; }
