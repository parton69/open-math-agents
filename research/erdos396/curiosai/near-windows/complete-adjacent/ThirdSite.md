# A fully paid adjacent pair and four possible prime obstructions at a prescribed third integer

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Fix any integer $j\ge2$. At ordinary lower natural density greater than $2^{-144}$, $n(n-1)$ divides $\binom{2n}{n}$ and the complete missing divisor of

$$n(n-1)(n-j)\quad\text{against}\quad \binom{2n}{n}$$

is squarefree and has at most four prime divisors, all on the third factor. One may require $n$ to be $n^{1/17}$-smooth and $n-1$ to be $(n-1)^{1/3}$-smooth on the same set. The constant applies to each prescribed fixed $j$, including the consecutive triple $j=2$.

As in the adjacent theorem use a nonnegative weight $W$ on $m=n-1$. This time choose four distinct primes with sizes in $I=(416/10000,4166/100000]$. Write $M=(\log(\sup I/\inf I))^4/4!$. Then $W\le\binom{24}{4}$ eventually, the tagged mass lies between $0.1664$ and $0.16664$, and the conditional $S_3(m)$ mass given the upper-row smoothness $S_{17}(n)$ is at least $M\rho(2.5008)$. Charging for lower-row deficits of size at most $1/3$ costs $M(\mu_3+4\cdot2^{-23})$: the four selected primes lie on band $j=24$. The upper-row deficit costs $M e_{17}$, where $e_{17}=18/2^{16}$. The half-budget and peeled inequalities are strict. [Complete adjacent weight proof](CompleteAdjacent.md)

At the third row $r=n-j$ form the nonnegative quantity

$$Z(r)=\sum_{\substack{p\mid r\\v_p(r)>v_p(B(r))}}(1-4\log_Xp)_+.$$

If $C(r)\ge5$, then $Z(r)\ge C(r)-4\sum_{p\mid r}\log_Xp\ge1-O(1/\log X)$. This argument is pointwise and also permits repeated prime bases. The third-row bad prime is at most $X^{1/4}$. Together with the four primes of $W$ its total selected exponent is less than $0.41664$. The several-row conditional moment thus applies with smoothness on $n$ and all tags at nonzero fixed offsets. In particular

$$
\lim\mathbb E[W(m) Z(r)\mid S_{17}(n)]
=M\int_0^{1/4} w(x)(1-4x)\frac{dx}{x}.
$$

The zero-mode argument here uses Harper's smooth-number Bombieri–Vinogradov theorem for the product modulus of the five prescribed primes, each tuple giving a reduced CRT class of the smooth integer $n$. Each modulus has boundedly many labelled representations. For the digit-centered mode Kátai sees ten primes on the affine off-diagonal, of total exponent less than $0.83328$; the only possible cross-row collisions divide fixed nonzero determinants. All sites need only their small-prime first-moment exhaustion. This use of a single distinguished smooth integer imposes no triple unmarked-profile independence assumption. [Several-row theorem and source details](../integer-scales/SeveralTags.md) [Harper, Theorem 1](https://arxiv.org/pdf/1208.5992)

Subtract the probability of $C(r)\ge5$ by the preceding weighted first moment, together with the two adjacent failure costs. The density is bounded below by

$$
\frac{\rho(17)M}{\binom{24}{4}}\left[
\rho(2.5008)-\mu_3-\frac{4}{2^{23}}-\frac{18}{2^{16}}
-\sum_{\ell\ge4}2^{1-\ell}
\left(\log(1+1/\ell)-\frac{4}{\ell(\ell+1)}\right)\right].
$$

The final sum is less than $0.009711704156134$, the bracket exceeds $0.00033665217550$, and the lower density exceeds $8.5414\cdot10^{-44}>2^{-144}$. These inequalities use outward rational arithmetic. For the original common endpoint, transfer the binomial valuations at $p>2j$ by Legendre's formula. These primes divide a unique row. The finitely many smaller primes have tight total demand and diverging supply, and a deficient repeated prime occurs with vanishing probability. Dyadic summation and the usual harmonic cutoff-boundary squeeze complete the theorem. [Rational verification](third_site.py) [Exact transfer and repeated-prime estimates](../SmallRemainder.md)

The same argument allows any finite family of additional fixed offsets. For a prescribed cap $\ell\ge3$ at one such site, charging $(1-\ell x)_+$ gives the relative loss

$$
\tau_\ell=\int_0^{1/\ell}w(x)(1-\ell x)\frac{dx}{x}.
$$

The total losses for distinct offsets add. If their sum is strictly less than $\rho(5/2)-\mu_3$, a positive density of centers pays the original pair in full and has at most the prescribed number of deficient prime bases at each of the other sites. To achieve this full margin take $k$ selected primes with total size as close to $1/6$ from below as desired and each in a narrow bin near $1/(6k)$, then choose the upper smoothness parameter $v$ large. The combined selected-prime diagonal cost tends to zero with $k$. An upper cap $\ell=3$ uses one extra size at most $1/3$, still within the strict half-budget. The elementary estimate $\tau_\ell\le 2^{3-\ell}/\ell^2$ follows by bounding each band logarithm with $1/j$ and summing $(j+1-\ell)2^{1-j}/(j(j+1))$. A separate one-row tail estimate gives stronger bounds for very large numbers of additional sites. [One-site deficit tails](DeficitTails.md)
