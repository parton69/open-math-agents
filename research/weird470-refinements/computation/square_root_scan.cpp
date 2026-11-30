#include <iostream>
#include <numeric>
#include <cstdint>
#include <chrono>
#include <cassert>
using namespace std;
// Exhaustive square-root abundance and near-cube divisor exploration.
// Ratio C below means E^2/(M*p*q), not the cubic/fifth ratio.
// This independent computation is not a Lean certificate.
// For each 3 <= M <= N, 2 <= d < M, p=M+d and p<q, the range
// q <= M*(p+1)/(d+1) is exactly E=M*(p+1)-d*q >= q.
// Here E<M*p and E<M*q. Thus BlockFree is equivalent to
// (E-c*q) mod p > M for every 0 <= c <= floor(E/q): whenever
// a residue is <=M, the nonnegative quotient and c are both <=M.
// Restrict N<=1000 so all stored integers and exact __int128
// cross-products used in rational comparisons are safely in range.
struct Rec { long long M=1,d=0,q=0,E=0,num=0,den=1,s=0,h=0,e=0,t=0,l=0,r=0; };
bool better(const Rec&a,const Rec&b){return (__int128)a.num*b.den>(__int128)b.num*a.den;}
void print(const char* label,const Rec&a){long long g=gcd(a.num,a.den); cout<<label<<" M="<<a.M<<" d="<<a.d<<" p="<<a.M+a.d<<" q="<<a.q<<" E="<<a.E<<" C="<<a.num/g<<"/"<<a.den/g<<" decimal="<<(long double)a.num/a.den<<" s="<<a.s<<" h="<<a.h<<" e="<<a.e<<" t="<<a.t<<" l="<<a.l<<" r="<<a.r<<"\n";}
int main(int argc,char**argv){int N=argc>1?stoi(argv[1]):1000; if(N<3||N>1000){cerr<<"Require 3 <= N <= 1000 for the proved integer range.\n";return 2;} Rec best,pos,neg,dyadic,pos_l2,neg_a0,neg_a1; long long count=0,scanned=0,poscount=0,negcount=0,pos_l2_count=0,neg_a0_count=0,neg_a1_count=0; auto start=chrono::steady_clock::now();
 for(long long M=3;M<=N;M++){
  for(long long d=2;d<M;d++){
   long long p=M+d,top=M*(p+1)/(d+1);
   for(long long q=p+1;q<=top;q++){
    scanned++; long long E=M*(p+1)-d*q;
    long long rem=E%p;
    if(rem<=M)continue;
    long long h=E/q;
    bool free=true;
    for(long long c=1;c<=h;c++){rem=(E-c*q)%p;if(rem<=M){free=false;break;}}
    if(!free)continue;
    count++; long long e=p-E%p,s=q%p;if(s>=d)s-=p;
    long long t=s>0?(q-s)/p:(q-s)/p;
    long long l=s>0?(d*(s+1)-e)/p:(e+d*(-s-1))/p;
    long long r=s>0?M-d*t-l-h*t:M-d*t+l-h*t;
    assert((__int128)E*E < (__int128)M*p*q);
    if ((__int128)E*E*E >= (__int128)M*M*M*M*M) {
      assert(s>0 && l==1 && h==t-1 && r==t-1);
      assert(M%t==0 && t>=2 && t<M);
      assert(t*t*t+t*t+t<=M);
      assert((__int128)M*M < (__int128)t*t*t*(t+1)*(t+1)*(t+1));
    }
    Rec a{M,d,q,E,E*E,M*p*q,s,h,e,t,l,r};
    if(s>0){poscount++;if(better(a,pos))pos=a;}else{negcount++;if(better(a,neg))neg=a;}
    if(s>0&&l>=2){pos_l2_count++;if(better(a,pos_l2))pos_l2=a;}
    if(s<0&&-s-l*(t+1)<=0){neg_a0_count++;if(better(a,neg_a0))neg_a0=a;}
    if(s<0&&-s-l*(t+1)>=1){neg_a1_count++;if(better(a,neg_a1))neg_a1=a;}
    if(better(a,best)){best=a;print("new_max",a);}
    if(((M+1)&M)==0&&better(a,dyadic)){dyadic=a;print("new_dyadic_max",a);}
   }
  }
  if(M%100==0)cerr<<"progress M="<<M<<" candidates="<<scanned<<" free="<<count<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }
 print("FINAL_ALL",best);print("FINAL_POSITIVE",pos);print("FINAL_NEGATIVE",neg);print("FINAL_DYADIC",dyadic);
 print("FINAL_POSITIVE_L_GE2",pos_l2);print("FINAL_NEGATIVE_A_LE0",neg_a0);print("FINAL_NEGATIVE_A_GE1",neg_a1);
 cout<<"TOTAL candidates="<<scanned<<" free="<<count<<" positive="<<poscount<<" negative="<<negcount<<"\n";
 cout<<"BRANCHES positive_l_ge2="<<pos_l2_count<<" negative_a_le0="<<neg_a0_count<<" negative_a_ge1="<<neg_a1_count<<"\n";
}
