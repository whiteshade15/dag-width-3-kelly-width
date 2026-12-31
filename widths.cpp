// Exact DAG-width and Kelly-width of small digraphs (n <= 20).
//  ./widths            : reads "n mask_0 ... mask_{n-1}" (out-neighbourhood bit masks) and prints both widths
//  ./widths all n      : all labelled digraphs on n <= 5 vertices; checks DAG-width <= 3  =>  equal widths
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int n; U A[24];
U reach(int v,U X){U r=1u<<v,f=r;while(f){int x=__builtin_ctz(f);f&=f-1;U g=A[x]&X&~r;r|=g;f|=g;}return r;}
int K; vector<signed char> memo;
// is every vertex of X caught by K cops (section 1 of README)?
bool win(U X){ if(!X)return true; if(memo[X]>=0)return memo[X]; bool ok=true;
  for(U s=X;s&&ok;s&=s-1){U R=reach(__builtin_ctz(s),X),N=0;for(U t=R;t;t&=t-1)N|=A[__builtin_ctz(t)];N&=~R;
    if(__builtin_popcount(N)>K-1){ok=false;break;}
    if(R!=X){ok=win(R);continue;}
    bool f=false;for(U t=R;t&&!f;t&=t-1)f=win(R&~(t&-t));ok=f;}
  return memo[X]=ok;}
int dagw(){for(K=1;;K++){memo.assign(1u<<n,-1);if(win((1u<<n)-1))return K;}}
int kelly(){ // min over elimination orders of max (1 + live vertices seen); dynamic programming over dead sets
  vector<signed char> b(1u<<n,127);b[0]=0;U F=(1u<<n)-1;
  for(U E=0;E<F;E++)for(U t=F&~E;t;t&=t-1){int v=__builtin_ctz(t);U R=reach(v,E|1u<<v),L=0;for(U q=R;q;q&=q-1)L|=A[__builtin_ctz(q)];
    int c=1+__builtin_popcount(L&~E&~(1u<<v));signed char m=max<int>(b[E],c);U e=E|1u<<v;if(m<b[e])b[e]=m;}
  return b[F];}
int main(int c,char**a){
  if(c==3){n=atoi(a[2]);int m=n*(n-1);map<pair<int,int>,long> h;for(U x=0;x<(1u<<m);x++){int k=0;for(int i=0;i<n;i++){A[i]=0;for(int j=0;j<n;j++)if(i!=j)A[i]|=(x>>k++&1)<<j;}h[{dagw(),kelly()}]++;}
    bool ok=true;for(auto&p:h){printf("n=%d DAG-width %d Kelly-width %d : %ld digraphs\n",n,p.first.first,p.first.second,p.second);if(p.first.first<=3&&p.first.first!=p.first.second)ok=false;}puts(ok?"OK":"FAIL");return !ok;}
  while(scanf("%d",&n)==1){for(int i=0;i<n;i++)scanf("%u",A+i);int d=dagw(),k=kelly();printf("n=%d DAG-width %d Kelly-width %d\n",n,d,k);}}
