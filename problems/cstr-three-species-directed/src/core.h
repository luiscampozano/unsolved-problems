// CSTR completamente abierto, n especies, complejos de hasta 2 moléculas. Utilidades comunes.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
typedef unsigned long long u64;
struct Rx { int a,b; int d[3]; };
struct Sys {
  int n; vector<array<int,3>> cx; vector<Rx> rx; vector<vector<int>> perm; // perm[g][r] = imagen de la reacción r
  vector<string> cname;
  Sys(int n_):n(n_){
    for(int s=0;s<=2;s++) for(int i=(n>0?s:0);i>=0;i--) for(int j=s-i;j>=0;j--){int k=s-i-j; if(n<3&&k) continue; if(n<2&&j) continue; cx.push_back({i,j,k});}
    const char*N="ABC";
    for(auto&c:cx){string t;for(int i=0;i<3;i++)if(c[i]){if(t.size())t+="+";if(c[i]==2)t+="2";t+=N[i];}if(t.empty())t="0";cname.push_back(t);}
    int m=cx.size();
    for(int a=0;a<m;a++)for(int b=0;b<m;b++)if(a!=b){int sa=cx[a][0]+cx[a][1]+cx[a][2],sb=cx[b][0]+cx[b][1]+cx[b][2];
      if((sa==0&&sb==1)||(sa==1&&sb==0))continue; Rx r;r.a=a;r.b=b;for(int i=0;i<3;i++)r.d[i]=cx[b][i]-cx[a][i];rx.push_back(r);}
    vector<int>p={0,1,2};
    do{ if(n==2&&p[2]!=2)continue; if(n==1&&(p[0]!=0||p[1]!=1))continue;
      auto im=[&](int c){array<int,3>v;for(int i=0;i<3;i++)v[p[i]]=cx[c][i];for(int t=0;t<m;t++)if(cx[t]==v)return t;return -1;};
      vector<int>q;for(auto&r:rx){int a=im(r.a),b=im(r.b);for(int t=0;t<(int)rx.size();t++)if(rx[t].a==a&&rx[t].b==b)q.push_back(t);}
      perm.push_back(q);
    }while(next_permutation(p.begin(),p.end()));
  }
  string name(int r)const{return cname[rx[r].a]+">"+cname[rx[r].b];}
};
struct Set { u64 w[2]={0,0}; bool has(int i)const{return w[i>>6]>>(i&63)&1;} void add(int i){w[i>>6]|=1ull<<(i&63);} void del(int i){w[i>>6]&=~(1ull<<(i&63));}
  bool sub(const Set&o)const{return !(w[0]&~o.w[0])&&!(w[1]&~o.w[1]);} int cnt()const{return __builtin_popcountll(w[0])+__builtin_popcountll(w[1]);}
  bool operator<(const Set&o)const{return w[1]!=o.w[1]?w[1]<o.w[1]:w[0]<o.w[0];} bool operator==(const Set&o)const{return w[0]==o.w[0]&&w[1]==o.w[1];}
  vector<int> list()const{vector<int>v;for(int i=0;i<128;i++)if(has(i))v.push_back(i);return v;} };
inline Set img(const Sys&S,const Set&s,int g){Set t;for(int i:s.list())t.add(S.perm[g][i]);return t;}
inline Set canon(const Sys&S,const Set&s){Set b=s;for(size_t g=0;g<S.perm.size();g++){Set t=img(S,s,g);if(t<b)b=t;}return b;}

// ¿Existe k>=0 con V k > 0 (m filas)? Juego matricial por símplex: max t, V k >= t, sum k = 1. Devuelve t normalizado.
// Se resuelve el dual del juego: símplex primal sobre  max sum u  con  M u <= 1, M = V + c > 0 (jugador columna/fila).
struct Game {
  int m; // filas
  // valor del juego max_k min_i (V k)_i ; usa filas como restricciones: min sum w? -> tablero m x (N)
  // Se resuelve: jugador fila minimiza. LP: max 1'z s.a. M' z <= 1 con z sobre filas (m vars, N restr) es grande; se usa el dual
  // min 1'k s.a. M k >= 1 -> símplex dual sobre m filas partiendo de k = 0 (base de holguras, dual factible).
  vector<double> k; vector<double> w;
  double solve(const vector<array<double,6>>&V,int m_){
    m=m_; int N=V.size(); if(!N)return -1; const double c=2.0; // columnas normalizadas a max|.|=1 -> M en [1,3]
    int W=N+m+1; static thread_local vector<double>T; T.assign((m+1)*W,0.0); vector<int>B(m);
    for(int i=0;i<m;i++){for(int j=0;j<N;j++)T[i*W+j]=-(V[j][i]+c);T[i*W+N+i]=1;T[i*W+W-1]=-1;B[i]=N+i;}
    for(int j=0;j<N;j++)T[m*W+j]=1;
    for(int it=0;it<2000;it++){
      int r=-1;double mn=-1e-11;for(int i=0;i<m;i++)if(T[i*W+W-1]<mn){mn=T[i*W+W-1];r=i;}
      if(r<0)break; int q=-1;double br=1e300;for(int j=0;j<N+m;j++){double a=T[r*W+j];if(a<-1e-11){double t=T[m*W+j]/-a;if(t<br-1e-13){br=t;q=j;}}}
      if(q<0)return -9; double p=T[r*W+q];for(int j=0;j<W;j++)T[r*W+j]/=p;
      for(int i=0;i<=m;i++)if(i!=r){double f=T[i*W+q];if(f!=0)for(int j=0;j<W;j++)T[i*W+j]-=f*T[r*W+j];}
      B[r]=q;
    }
    k.assign(N,0);double s=0;for(int i=0;i<m;i++)if(B[i]<N){k[B[i]]=T[i*W+W-1];s+=k[B[i]];}
    for(auto&x:k)if(x<0)x=0; w.assign(m,0);double sw=0;for(int i=0;i<m;i++){w[i]=T[m*W+N+i];sw+=w[i];}
    if(s<=0)return -9; for(auto&x:k)x/=s; if(sw>0)for(auto&x:w)x/=sw;
    double mn=1e300;for(int i=0;i<m;i++){double t=0;for(int j=0;j<N;j++)t+=V[j][i]*k[j];mn=min(mn,t);} return mn; // valor comprobado por sustitución
  }
};
// columna de la reacción r en el punto lam, filas de las especies con lam_i != 1 (dos por especie). Normalizada.
inline int column(const Sys&S,int r,const double*lam,array<double,6>&v){
  const Rx&x=S.rx[r];double mo=1;for(int i=0;i<3;i++)for(int e=0;e<S.cx[x.a][i];e++)mo*=lam[i];
  int m=0;double mx=0;v.fill(0);
  for(int i=0;i<S.n;i++)if(lam[i]!=1){double s=lam[i]>1?1:-1;v[m++]=s*x.d[i]*(mo-1);v[m++]=s*x.d[i]*(mo-lam[i]);}
  // filas en escala comparable
  int q=0;for(int i=0;i<S.n;i++)if(lam[i]!=1){double z=fabs(lam[i]-1);v[q++]/=z;v[q++]/=z;}
  for(int i=0;i<m;i++)mx=max(mx,fabs(v[i]));if(mx>0)for(int i=0;i<m;i++)v[i]/=mx;return m;
}

// Igual que column, con 6 filas fijas: (salida_i, entrada_i); las de especies con lam_i = 1 quedan en 0. Ruido < 1e-11 -> 0.
inline void column6(const Sys&S,int r,const double*lam,array<double,6>&v){
  const Rx&x=S.rx[r];double mo=1;for(int i=0;i<3;i++)for(int e=0;e<S.cx[x.a][i];e++)mo*=lam[i];v.fill(0);double mx=0;
  for(int i=0;i<3;i++)if(lam[i]!=1){double s=lam[i]>1?1:-1,z=fabs(lam[i]-1),R=max(1.0,mo);
    if(fabs(mo-1)>1e-11*R)v[2*i]=s*x.d[i]*(mo-1)/z;if(fabs(mo-lam[i])>1e-11*max(R,lam[i]))v[2*i+1]=s*x.d[i]*(mo-lam[i])/z;}
  for(double q:v)mx=max(mx,fabs(q));if(mx>0)for(double&q:v)q/=mx;}
