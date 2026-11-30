// Exact independent audit for weird numbers 2^k p q (p < q odd primes).
// Apache-2.0.  Prepared for Maurizio Parton, 2026-11-30.
// Compile: g++ -O3 -std=c++20 enumerate.cpp -o enumerate
// Run: ./enumerate 15 > enumeration.csv
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using u64 = std::uint64_t;
using u128 = __uint128_t;
int main(int argc, char** argv) {
  const unsigned maxk = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 12;
  if (maxk < 1 || maxk > 15) return 2;
  const u64 maxM = (u64(1) << (maxk + 1)) - 1;
  const u64 cap = maxM * (maxM + 3) / 2;
  std::vector<bool> composite(cap / 2 + 1, false);
  composite[0] = true;
  for (u64 r = 3; r * r <= cap; r += 2)
    if (!composite[r / 2])
      for (u64 s = r * r; s <= cap; s += 2 * r) composite[s / 2] = true;
  std::vector<std::uint32_t> primes;
  for (u64 r = 3; r <= cap; r += 2)
    if (!composite[r / 2]) primes.push_back(r);
  std::cerr << "Sieved through " << cap << "; " << primes.size() << " odd primes.\n";
  std::cout << "k,M,abundant_pairs_checked,weird_count,max_E,max_p,max_q,nonfermat_count,nonfermat_max_E,nonfermat_max_p,nonfermat_max_q,large_regime_count,large_regime_max_E,large_regime_p,large_regime_q\n";
  for (unsigned k = 1; k <= maxk; ++k) {
    const u64 M = (u64(1) << (k + 1)) - 1;
    u64 checked=0, count=0, maxE=0, bestp=0, bestq=0;
    u64 nf=0, nfE=0, nfp=0, nfq=0, high=0, highE=0, highp=0, highq=0;
    for (auto pi = std::upper_bound(primes.begin(), primes.end(), M);
         pi != primes.end() && *pi < 2 * M; ++pi) {
      const u64 p=*pi, d=p-M, C=M*(p+1);
      const u64 qmax=(C-1)/d;
      for (auto qi=std::upper_bound(primes.begin(),primes.end(),p);
           qi != primes.end() && *qi <= qmax; ++qi) {
        const u64 q=*qi, E=C-d*q;
        ++checked;
        // E < M*p < p*q. Every divisor subset with sum E therefore
        // consists of the three binary blocks 1,p,q. Their coefficients
        // are exactly the integers from 0 to M.
        bool free=true;
        for (u64 r=E;;r-=q) {
          if (r%p <= M) { free=false; break; }
          if (r < q) break;
        }
        if (!free) continue;
        ++count;
        if (E>maxE) { maxE=E; bestp=p; bestq=q; }
        assert(3*E < (M+1)*(M+2));
        assert(u128(E)*E < u128(M)*p*q);
        if (d>=4) {
          ++nf;
          assert(5*E < M*(M+5));
          if (E>nfE) { nfE=E; nfp=p; nfq=q; }
        }
        if (d*(d-2) <= M) {
          assert(E < q);
          assert((d+1)*E < M*(M+d+1));
        }
        if (d==4 && k>=7 && (k+1)%4==0)
          assert(5*E <= M*M - 21*M - 110);
        if (q<=E) {
          ++high;
          assert(u128(E)*E*E < u128(64)*M*M*M*M*M);
          assert(u128(2)*E*E*E < u128(3)*M*M*M*M*M);
          // This bounded scan tests the stronger experimental dyadic C=1
          // inequality. It implies the proved C_* bound because C_*>1.
          // No unbounded dyadic C=1 conclusion is inferred from this check.
          assert(u128(E)*E*E < u128(M)*M*M*M*M);
          if (!composite[M/2] || (k+1)%3==0)
            assert(u128(E)*E*E < u128(M)*M*M*M*M);
          if (E>highE) { highE=E; highp=p; highq=q; }
        }
      }
    }
    std::cout << k << ',' << M << ',' << checked << ',' << count << ',' << maxE << ',' << bestp << ',' << bestq
      << ',' << nf << ',' << nfE << ',' << nfp << ',' << nfq << ',' << high << ',' << highE << ',' << highp << ',' << highq << '\n' << std::flush;
    std::cerr << "k=" << k << ": " << checked << " abundant prime pairs, " << count << " weird.\n";
  }
}
