#include <stdio.h>
#include <stdlib.h>
int main(){FILE*f=fopen("/tmp/ck/d.txt","r");int a,b;unsigned m[400],x[100];fscanf(f,"%d%d",&a,&b);for(int i=0;i<a;i++)fscanf(f,"%u",m+i);for(int i=0;i<b;i++)fscanf(f,"%u",x+i);
int p[26];FILE*g=fopen("/tmp/ck/p.txt","r");for(int i=0;i<26;i++)fscanf(g,"%d",p+i);
unsigned N=1u<<26;unsigned char*h=calloc(N,1);for(int i=0;i<a;i++)h[m[i]]=1;for(int j=0;j<26;j++)for(unsigned s=0;s<N;s++)if(s>>j&1)h[s]|=h[s^(1u<<j)];
unsigned char*c=calloc(N,1);for(int i=0;i<b;i++)c[x[i]]=1;for(int j=0;j<26;j++)for(unsigned s=0;s<N;s++)if(!(s>>j&1))c[s]|=c[s|(1u<<j)];
long bad=0,B[27]={0},T[27]={0};for(unsigned s=0;s<N;s++){if(h[s]==c[s])bad++;unsigned t=0;for(int j=0;j<26;j++)if(s>>j&1)t|=1u<<p[j];if(s<=t){int k=__builtin_popcount(s);T[k]++;B[k]+=h[s];}}
printf("sin decidir o contradictorios: %ld\n",bad);long bt=0,tt=0;for(int k=0;k<27;k++){printf("%d:%ld/%ld ",k,B[k],T[k]);bt+=B[k];if(k)tt+=T[k];}printf("\ntotal %ld de %ld\n",bt,tt);}
