// reads graph6 lines (n<=10); prints 128-bit hash of the unordered family of per-vertex closed-walk vectors, controllable flag, graph6
#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u; static u mix(u x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
int main(int c,char**v){char s[64];int only=c>1;while(fgets(s,64,stdin)){int n=s[0]-63;int64_t A[10][10]={{0}};int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)A[i][j]=A[j][i]=1;
 int nb[10][10],d[10]={0};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i][j])nb[i][d[i]++]=j;
 int64_t P[10][10];memcpy(P,A,sizeof P);u h[10],g[10];for(int i=0;i<n;i++){h[i]=17;g[i]=99;}
 for(int t=2;t<=n;t++){int64_t Q[10][10]={{0}};for(int i=0;i<n;i++)for(int a=0;a<d[i];a++)for(int j=0;j<n;j++)Q[i][j]+=P[nb[i][a]][j];memcpy(P,Q,sizeof P);
  for(int i=0;i<n;i++){h[i]=mix(h[i]*31+(u)P[i][i]+t);g[i]=mix(g[i]*37+(u)P[i][i]+7*t);}}
 u H=0,K=0;for(int i=0;i<n;i++){H+=mix(h[i]+5);K+=mix(g[i]+11);}
 // walk matrix rank mod prime
 const int64_t p=2147483629LL;int64_t W[10][10];for(int i=0;i<n;i++)W[i][0]=1;for(int t=1;t<n;t++)for(int i=0;i<n;i++){int64_t x=0;for(int a=0;a<d[i];a++)x+=W[nb[i][a]][t-1];W[i][t]=x%p;}
 int r=0;for(int q=0;q<n;q++){int z=-1;for(int i=r;i<n;i++)if(W[i][q]){z=i;break;}if(z<0)break;if(z!=r)for(int j=0;j<n;j++){int64_t x=W[z][j];W[z][j]=W[r][j];W[r][j]=x;}
  int64_t b=W[r][q],inv=1,e=p-2;while(e){if(e&1)inv=inv*b%p;b=b*b%p;e>>=1;}for(int i=r+1;i<n;i++)if(W[i][q]){int64_t f=W[i][q]*inv%p;for(int j=q;j<n;j++)W[i][j]=((W[i][j]-f*W[r][j])%p+p)%p;}r++;}
 s[strcspn(s,"\n")]=0;printf("%016lx%016lx %d %s\n",H,K,r==n,s);}}
