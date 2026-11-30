#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using u64=uint64_t; using U=__uint128_t;
static const U LIMIT=(U)1000000000000000000ULL*1000;
std::vector<u64> primes; std::vector<std::pair<u64,int>> fac;
u64 B, powA, powAminus; int Amin;
u64 nodes=0, leaves=0, window=0, pans=0;
std::string dec(U n){if(!n)return "0";std::string s;while(n){s.push_back('0'+n%10);n/=10;}std::reverse(s.begin(),s.end());return s;}
// Minimum completion has all exponent1 except the final prime, exponent2.
bool fits(u64 n,int ix,int r){U z=n;for(int j=0;j<r;j++){z*=primes[ix+j];if(z>=B)return false;}z*=primes[ix+r-1];return z<B;}
bool can_abound(u64 n,u64 S,int ix,int r){U a=3*(U)S,b=4*(U)n;for(int j=0;j<r;j++){a*=primes[ix+j];b*=primes[ix+j]-1;}return a>b;}
bool above_window(u64 n,u64 S){return (U)(powA-1)*S >=4*(U)powAminus*n;}
void test(u64 n,u64 S){
 leaves++;
 if(3*(U)S<=4*(U)n || above_window(n,S))return;
 window++;
 u64 delta=3*S-4*n,pa=1;int a=0;
 while((U)pa*delta<=S){pa*=3;a++;}
 if(a<Amin ||(U)n*pa>=LIMIT ||(U)(pa/3)*delta>=S)return;
 U sig3=((U)pa*3-1)/2, N=(U)n*pa;bool pan=true;
 for(auto [p,e]:fac){u64 pe=1,sp=1;for(int j=1;j<=e;j++){pe*=p;sp+=pe;}
  U smaller=sig3*(S/sp)*(sp-pe);
  if(smaller>=2*(N/p)){pan=false;break;}}
 if(pan){pans++;std::cout<<"PAN a="<<a<<" m="<<n<<" S="<<S<<" delta="<<delta<<" n="<<dec(N)<<" factors 3^"<<a;for(auto [p,e]:fac)std::cout<<" "<<p<<"^"<<e;std::cout<<"\n";}
}
void dfs(u64 n,u64 S,int ix,int r){
 nodes++;
 if(!fits(n,ix,r)||above_window(n,S)||!can_abound(n,S,ix,r))return;
 for(int i=ix;i+r<=(int)primes.size();i++){
  if(!fits(n,i,r)||!can_abound(n,S,i,r))break;
  u64 p=primes[i],pe=1,sp=1;int lo=(r==1?2:1);
  for(int e=1;;e++){
   if((U)n*pe*p>=B)break;pe*=p;sp+=pe;
   u64 nn=n*pe,SS=S*sp;
   if(above_window(nn,SS))break;
   if(e<lo)continue;
   fac.push_back({p,e});
   if(r==1)test(nn,SS);else dfs(nn,SS,i+1,r-1);
   fac.pop_back();
  }
 }
}
int main(int argc,char**argv){
 Amin=argc>1?atoi(argv[1]):19;powA=1;for(int i=0;i<Amin;i++)powA*=3;powAminus=powA/3;
 B=(u64)((LIMIT+powA-1)/powA); // n < LIMIT/3^a gives m < ceil(LIMIT/3^A).
 int K=1000000;std::vector<bool> sieve(K+1,true);sieve[0]=sieve[1]=false;
 for(int p=2;p*p<=K;p++)if(sieve[p])for(int j=p*p;j<=K;j+=p)sieve[j]=false;
 for(int p=5;p<=K;p++)if(sieve[p])primes.push_back(p);
 auto start=std::chrono::steady_clock::now();
 std::cout<<"A="<<Amin<<" bound="<<B<<"\n";
 for(int r=5;r<=10;r++){u64 old=nodes;dfs(1,1,0,r);std::cerr<<"r="<<r<<" states="<<nodes-old<<" totalLeaves="<<leaves<<" window="<<window<<" pans="<<pans<<"\n";}
 auto end=std::chrono::steady_clock::now();
 std::cerr<<"Done seconds="<<std::chrono::duration<double>(end-start).count()<<" nodes="<<nodes<<" leaves="<<leaves<<" window="<<window<<" pans="<<pans<<"\n";
}
