// Prueba exacta de un signo condicionado en el ortante t > 0:  f >= 0 en todo punto donde h_1 > 0, ..., h_q > 0.  Polinomios enteros en t0, t1, t2.
// En cada celda: si todos los coeficientes de f son >= 0, listo; si los de algun h_j son todos <= 0, ahi no se cumple la hipotesis; si no, se parte en dos:
//   0 i: t_i < 1 (t_i = s/(1+s)) | t_i > 1 (t_i = 1+s)        1 i j: t_i < t_j (t_j = t_i + s) | t_j < t_i (t_i = t_j + s)
// El corte se elige con numeros de maquina; la aceptacion es con enteros exactos (GMP). Devuelve el arbol: "F" (f >= 0), "Hj" (falla h_j), "(corte izq der)".
// El verificador (scripts/verifica_conos4.py) recorre el arbol con programa propio. g++ -O3 -march=native -shared -fPIC -o celdas.so src/celdas.cpp -lgmp
#include <gmpxx.h>
#include <vector>
#include <string>
#include <sstream>
#include <cmath>
#include <random>
#include <cstring>
using namespace std;
template<class T> struct Te{int n[3];vector<T>a;int st(int i)const{return i==2?1:i==1?n[2]:n[1]*n[2];}size_t sz()const{return a.size();}};
typedef Te<mpz_class> Z;typedef Te<double> W;
static int sg(const mpz_class&x){return sgn(x);}static int sg(double x){return (x>0)-(x<0);}
template<class T> static void desp(Te<T>&A,int i){int d=A.n[i],s=A.st(i);size_t N=A.sz();for(size_t b=0;b<N;b++)if((b/s)%d==0)for(int k=0;k<d-1;k++)for(int j=d-2;j>=k;j--)A.a[b+j*s]+=A.a[b+(j+1)*s];}   // t -> 1+t
template<class T> static void rev(Te<T>&A,int i){int d=A.n[i],s=A.st(i);size_t N=A.sz();for(size_t b=0;b<N;b++)if((b/s)%d==0)for(int j=0;j<d/2;j++)swap(A.a[b+j*s],A.a[b+(d-1-j)*s]);}
template<class T> static void recorta(Te<T>&A){int lo[3],hi[3];for(int i=0;i<3;i++){lo[i]=A.n[i];hi[i]=-1;}size_t x=0;for(int a=0;a<A.n[0];a++)for(int b=0;b<A.n[1];b++)for(int c=0;c<A.n[2];c++,x++)if(sg(A.a[x])){int q[3]={a,b,c};for(int i=0;i<3;i++){lo[i]=min(lo[i],q[i]);hi[i]=max(hi[i],q[i]);}}
 if(hi[0]<0)return;bool ig=true;for(int i=0;i<3;i++)if(lo[i]||hi[i]!=A.n[i]-1)ig=false;if(ig)return;Te<T>B;for(int i=0;i<3;i++)B.n[i]=hi[i]-lo[i]+1;B.a.resize((size_t)B.n[0]*B.n[1]*B.n[2]);x=0;
 for(int a=0;a<B.n[0];a++)for(int b=0;b<B.n[1];b++)for(int c=0;c<B.n[2];c++)B.a[x++]=A.a[((size_t)(a+lo[0])*A.n[1]+b+lo[1])*A.n[2]+c+lo[2]];A=move(B);}
template<class T> static Te<T> mezcla(const Te<T>&A,int i,int j){   // t_j = t_i + s
 Te<T>B;for(int h=0;h<3;h++)B.n[h]=A.n[h];B.n[i]=A.n[i]+A.n[j]-1;B.a.assign((size_t)B.n[0]*B.n[1]*B.n[2],T(0));int k=3-i-j;vector<T>r(A.n[j]);
 // Horner en t_j: r(t_i,s)
 for(int c=0;c<A.n[k];c++){size_t ba=c*A.st(k),bb=c*B.st(k);for(int q=A.n[j]-1;q>=0;q--){ // B = B*(t_i+s) + A[.,q]
   if(q<A.n[j]-1){for(int u=B.n[i]-1;u>=0;u--)for(int v=B.n[j]-1;v>=0;v--){T x(0);if(u)x+=B.a[bb+(u-1)*B.st(i)+v*B.st(j)];if(v)x+=B.a[bb+u*B.st(i)+(v-1)*B.st(j)];B.a[bb+u*B.st(i)+v*B.st(j)]=x;}}
   for(int u=0;u<A.n[i];u++)B.a[bb+u*B.st(i)]+=A.a[ba+u*A.st(i)+q*A.st(j)];}}return B;}
template<class T> static Te<T> parte(const Te<T>&A,int c,int lado){static const int P[3][2]={{0,1},{1,2},{0,2}};Te<T>B;if(c<3){B=A;if(lado==0)rev(B,c);desp(B,c);if(lado==0)rev(B,c);}else{int i=P[c-3][lado],j=P[c-3][1-lado];B=mezcla(A,i,j);}recorta(B);return B;}
template<class T> static void cuenta(const Te<T>&A,int&p,int&n){p=n=0;for(auto&x:A.a){int s=sg(x);p+=s>0;n+=s<0;}}
static double ev(const W&A,const double*t){double r=0;size_t x=0;for(int a=A.n[0]-1;a>=0;a--){double rb=0;for(int b=A.n[1]-1;b>=0;b--){double rc=0;for(int c=A.n[2]-1;c>=0;c--){x=((size_t)a*A.n[1]+b)*A.n[2]+c;rc=rc*t[2]+A.a[x];}rb=rb*t[1]+rc;}r=r*t[0]+rb;}return r;}
static W dob(const Z&A){W B;memcpy(B.n,A.n,sizeof B.n);B.a.resize(A.sz());long e,mx=-1000000;for(auto&x:A.a)if(sgn(x)){mpz_get_d_2exp(&e,x.get_mpz_t());mx=max(mx,e);}for(size_t i=0;i<A.sz();i++){if(!sgn(A.a[i]))B.a[i]=0;else{double d=mpz_get_d_2exp(&e,A.a[i].get_mpz_t());B.a[i]=ldexp(d,e-mx);if(B.a[i]==0)B.a[i]=d>0?1e-300:-1e-300;}}return B;}
struct Est{int nod,lim;bool ref;string s;size_t mxs;};
static bool rec(const vector<Z>&V,const vector<int>&id,int prof,Est&E){   // V[0]=f, los demas hipotesis
 int p,n;cuenta(V[0],p,n);if(n==0){E.s+="F";return true;}vector<Z>U;vector<int>iu;U.push_back(V[0]);iu.push_back(0);
 for(size_t j=1;j<V.size();j++){int a,b;cuenta(V[j],a,b);if(a==0){E.s+="H"+to_string(id[j]);return true;}if(b){U.push_back(V[j]);iu.push_back(id[j]);}}
 if(U.size()==1&&p==0){E.ref=true;return false;}if(++E.nod>E.lim||prof==0)return false;
 vector<W>X;for(auto&u:U)X.push_back(dob(u));
 static const double Q[][3]={{1,1,1},{.1,1,1},{10,1,1},{1,.1,1},{1,10,1},{1,1,.1},{1,1,10},{.01,.01,.01},{100,100,100},{.1,10,1},{10,.1,1},{1,.1,10},{1,10,.1},{.1,1,10},{10,1,.1},{.01,1,1},{100,1,1},{1,.01,1},{1,100,1},{1,1,.01},{1,1,100}};
 for(auto&t:Q){bool h=true;for(size_t j=1;j<X.size()&&h;j++){W y=X[j];double v=ev(y,t);for(auto&z:y.a)z=fabs(z);h=v>1e-9*ev(y,t);}if(!h)continue;double v=ev(X[0],t);W y=X[0];for(auto&z:y.a)z=fabs(z);if(v<-1e-9*ev(y,t)){E.ref=true;return false;}}
 double bm=1e9;int bc=0;for(int c=0;c<6;c++){double v=0;for(int l=0;l<2;l++){double m=1;for(size_t j=0;j<X.size();j++){if(c>=3&&X[j].sz()>E.mxs){m=2;break;}W y=parte(X[j],c,l);double sp=0,sn=0;int a,b;cuenta(y,a,b);sp=a;sn=b;double q=j==0?sn/(sp+sn):sp/(sp+sn);m=min(m,q);}v+=m;}if(c>=3)v+=0.02;if(v<bm){bm=v;bc=c;}}
 E.s+="("+to_string(bc)+" ";for(int l=0;l<2;l++){vector<Z>Y;for(auto&u:U)Y.push_back(parte(u,bc,l));if(l)E.s+=" ";if(!rec(Y,iu,prof-1,E))return false;}E.s+=")";return true;}
extern "C" int celdas(const char*in,char*out,int cap,int lim,int prof){istringstream f(in);int q;f>>q;vector<Z>V(q);vector<int>id(q);for(int j=0;j<q;j++){id[j]=j;auto&A=V[j];int nt;f>>A.n[0]>>A.n[1]>>A.n[2]>>nt;A.a.assign((size_t)A.n[0]*A.n[1]*A.n[2],mpz_class(0));for(int t=0;t<nt;t++){int a,b,c;string s;f>>a>>b>>c>>s;A.a[((size_t)a*A.n[1]+b)*A.n[2]+c]=mpz_class(s);}recorta(A);}
 Est E{0,lim,false,"",30000};bool ok=rec(V,id,prof,E);if(!ok)return E.ref?-1:0;if((int)E.s.size()+1>cap)return -2;strcpy(out,E.s.c_str());return 1;}
