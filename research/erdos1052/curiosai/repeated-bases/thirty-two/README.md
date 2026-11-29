# Reciprocal mass beyond the thirty-second repeated prime

CurioSAI Lab, @parton69, Codex. The hereditary certificate and independent rational verifier were developed with gpt-6.2-astra. The residual calculation was developed with gpt-6.2-sol and separately rechecked with gpt-6.2-astra. The [underlying source decomposition](../README.md) credits @adammcarter, @Saevarl and @mfmiami.

Let $n$ be a unitary perfect number with $3\nmid n$, and let $R=\{q\text{ odd prime}:q^2\mid n\}$. For every $B\subseteq R$ of cardinality at most 32,

$$\sum_{q\in R\setminus B}\frac1q>\frac1{1024}.$$

In particular $n$ must have at least 33 repeated odd prime bases. If it has $m$ such bases, the thirty-third smallest is strictly less than $1024(m-32)$.

The hereditary tree for $|B|\le32$ covers 421,380 intervals at cutoff 262,144 and reach 127. The exact rational verifier gives an upper bound on the $B$-supported odd abundance of $1.992187438376<255/128$. Suppose $\delta=1/1024$ were an upper bound on the complementary reciprocal mass. Each complementary prime would be at least 1024, so all eligibility filters through 1000 used for this tree still apply. Set $Z_*=\prod_{5\le p\le139, p\ {\rm prime}}p/(p-1)$, the product over the first 32 allowable primes. The residual-source decomposition in the parent directory bounds the full odd abundance above by

$$\frac{255/128}{(1-\delta^2)(1-4 Z_*\delta/(3(1-\delta)))}<\frac{2}{1+2^{-18}}.$$

The exact comparison is reproduced below. The registered bound $v_2(n)\ge2000$ implies that the odd abundance equals $2/(1+2^{-v_2(n)})\ge2/(1+2^{-18})$, a contradiction. Deleting the first 32 bases gives the bound on the next one.

The tree has an independent Python rational replay. Its complete reflection in Lean remains open. To regenerate and verify from this directory, run

```sh
sha256sum -c SHA256SUMS
c++ -std=c++17 -O3 ../build_certificate.cpp -o /tmp/curiosai-32-bases
/tmp/curiosai-32-bases 32 262144 127 128 /tmp/curiosai-32-bases.bin
cmp /tmp/curiosai-32-bases.bin certificate.bin
python3 ../verify_certificate.py 32 262144 127 128 certificate.bin --capacity
python3 residual.py
```
