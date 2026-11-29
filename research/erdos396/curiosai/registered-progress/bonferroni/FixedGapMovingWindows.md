# Two prime profiles and binomial divisibility on fixed progressions at any fixed gap

Fix $h\in\mathbb Z\setminus\{0\}$, $M\ge1$, and a residue $a\pmod M$. Write $B(n)=\binom{2n}{n}$ and $A(x)=\#\{n\le x:n\equiv a\pmod M,\,n,n-h\ge1,\,n(n-h)\mid B(n)\}$. Put
$$
 c_*=1111007473570249/10^{34}>2^{-63}.
$$
Then the relative lower logarithmic density and the relative upper ordinary density of these endpoints are at least $c_*$. The relative lower ordinary density is positive for each fixed $a,M,h$. For $h<0$ the divisibility set actually agrees up to zero ordinary relative density with the one-site set $n\mid B(n)$. The following proof distinguishes the types of averaging and supplies the fixed-period part of the moving-logarithmic argument.

## Equidistribution of real finite-bin tests

At a scale $x$ let $g$ be completely multiplicative, take values in $[0,1]$, and assign fixed real values to finitely many prime exponent bins away from zero and 1 to all primes $\le x^d$, for fixed $d>0$. Let $b=g*\mu$ be its Dirichlet difference, so $g=1*b$. The support of $b$ consists of 1 and $x^d$-rough numbers, and $|b(p^j)|=|(g(p)-1)g(p)^{j-1}|\le1$. For $x^{.4}\le N\le x$ the number of eligible $v\le2N$ is $O_d(N/\log x)$. To see this, write each $v>1$ as $pk$, choosing one prime divisor. For $2N/k\ge x^d$, Chebyshev bounds the number of choices of $p$ by $O_d(N/(k\log x))$. The eligible $k$ have bounded reciprocal sum by
$$
 \sum_{k\le 2x,\, P^-(k)>x^d}1/k
 \le\prod_{x^d<p\le 2x}(1-1/p)^{-1}\ll_d1
$$
with $k=1$ included. For $q\le\log x$ all eligible $v$ are coprime to $q$. The counts of multiples $n=vk$ in $(N,2N]$ in the class $r\pmod q$ differ from $1/q$ times the unrestricted counts by $O(1)$ per $v$. For larger $q$ use the trivial bound $N/q+1$. Thus, with $\delta_N=N^{-1}\sum_{N<n\le2N}g(n)$,
$$
 \sum_{N<n\le 2N,\ n\equiv r\bmod q}g(n)
 =\delta_N N/q+O_d(N/\log x).
$$
The intermediate-small-prime condition (3.2) is automatic. Tao–Teräväinen's Theorem 3.1(i) now applies, with $\mathcal L\asymp_d\log x$; (3.4) allows an arbitrary fixed residue and nonzero fixed shift. Finite Vandermonde interpolation in the multiplicity counts represents each bounded function of these bins. Distinct counts differ with probability $o(1)$ by the square tail. The common-scale argument with finitely many dyads and boundary strips gives full two-row finite-bin independence on every fixed residue along arbitrarily large common ordinary scales. Only two rows enter each test. [Tao and Teräväinen, §3, Theorem 3.1](https://arxiv.org/html/2512.01739v2#S3) [Common-scale transfer](SecondMomentProgressions.md)

## Moving-logarithmic two-row factorization with a residue mask

For any given $\omega(x)\to\infty$ with $\omega(x)\le\log(3x)$ write $E_{x,\omega}$ for $(\log\omega(x))^{-1}\sum_{x/\omega(x)<n\le x}(\cdot)/n$. We claim that for two real bin tests $g_1,g_2$ as above, fixed $h\ne0$ and any fixed class on the second position,
$$
 E_{x,\omega}\big[(g_1(n)-\delta_1)g_2(n+h)1_{n+h\equiv b\bmod M}\big]=o(1),
 \quad \delta_1=x^{-1}\sum_{x<n\le 2x}g_1(n).
 \tag{1}
$$
Teräväinen's 2018 Theorem 1.4 is stated with two real labels on unrestricted consecutive affine translates. Its entropy and circle-method lemmas yield (1), even though a general residue mask involves complex characters. The argument here does not require the two-real-label theorem to apply directly to a complex twist. [Teräväinen, *On binary correlations of multiplicative functions*, §§2–3](https://arxiv.org/pdf/1710.01195v2)

**Finite expansion of the residue mask.** Let $d_0=(b,M)$, $q=M/d_0$ and $b'=b/d_0$. First enforce $d_0\mid m$ and $(m/d_0,q)=1$. For each $\ell\mid q$ require $v_\ell(m)=v_\ell(d_0)$. For $\ell\mid M$ with $\ell\nmid q$ require $v_\ell(m)\ge v_\ell(d_0)$. Each local restriction is a finite linear combination of multiplicative functions, since $1_{v_\ell(m)\le j}$ is multiplicative for $j\ge0$, and its differences give single values and tails. On that support the remaining constraint is $m/d_0\equiv b'\pmod q$. Expand it using the Dirichlet characters modulo $q$. For each $\chi$ extend its values at good primes to the completely multiplicative unimodular function $\psi$ with $\psi(\ell)=1$ for $\ell\mid q$. Then $\chi(m/d_0)=\psi(m)/\psi(d_0)$ on the support. The residue mask times $g_2$ is therefore a finite linear combination, with constants depending on $M$, of complex multiplicative functions $u$ of modulus at most one. For all primes $p\le x^d$ outside $p\mid M$, $|u(p)|=1$. Here $d>0$ can be decreased to accommodate both original bin tests.

**Centered entropy identity.** Write $f_{g,u}(j)=E_{x,\omega}\,g(n)u(n+j)$ and $F(j)=f_{g_1,u}(j)-\delta_1 f_{1,u}(j)$. Apply Lemma 2.1 in the cited paper to the pairs $(g_1,u)$ and $(1,u)$. This lemma explicitly permits complex 1-bounded multiplicative functions and complex prime coefficients. For each small fixed $\epsilon$, take an integer
$$
 m\in [Y,Y^2],\qquad Y=\exp(\exp(1/\epsilon)),
$$
in the intersection of the two sets of good dyadic prime scales. Each exceptional complement has total harmonic weight $O(\epsilon^{-10})$ by (2.3), whereas $\sum_{Y\le m\le Y^2}1/m\sim\log Y$. The upper bound $m\le\log_2\omega(x)$ in that lemma holds throughout this fixed range once $x$ is large. For $\epsilon$ small in terms of $M,h$ this block avoids primes dividing $M$ and $|h|\le1/\epsilon$. For large $x$ the dilation primes $2^m\le p<2^{m+1}$ lie below $x^d$. On the block take $c_p=\overline{u(p)}$. Since $g_1(p)=1$, subtracting the two entropy identities gives
$$
 \left(\frac{m\log2}{2^m}\sum_{2^m\le p<2^{m+1}}1\right)F(h)
 =\frac{m\log2}{2^m}\sum_{2^m\le p<2^{m+1}} c_p F(ph)+o_{\epsilon\to0}(1).
$$
The coefficient on the left tends uniformly to one as $\epsilon\downarrow0$ by the prime number theorem.

**Circle estimate.** The right-hand main term is exactly the expression of (2.17), up to its constant prefactor, with first sequence $g_1-\delta_1$ and second sequence $u$. In §3 the step from (2.17) through (3.2) to (3.3) uses Lemmas 3.1 and 3.2 with *arbitrary* complex sequences of modulus at most two. In particular, all dependence on the second label drops out upon passing to (3.3); it need not be centered. Formula (3.3) is reduced there to the fixed-frequency short-average bound (3.4), which involves only $g_1-\delta_1$. Lemmas 3.6 and 3.7 give (3.4) for the printed range of $m$ and the corresponding short-interval lengths. Their uniform distribution hypothesis for the real function $g_1$ follows from the rough-convolution estimate above and Lemma 2.2 as in the proof of Theorem 1.4. More explicitly, for each fixed $Q$, Definition 1.1 at $x$ has error $O_d(1/\log x)$ and so meets its required accuracy uniformly for $q\le Q$; any constants fixed in terms of $\epsilon$ are permitted before $x\to\infty$. This proves (1) after sending $\epsilon$ to zero. [Teräväinen, Lemmas 2.1, 2.2, 3.1, 3.2, 3.6 and 3.7 and equations (2.17)–(3.4)](https://arxiv.org/pdf/1710.01195v2)

The uncentered second one-row label on the progression has the usual one-row limiting mean divided by $M$. This follows from the one-row fixed-residue bin law on each local dyad and partial summation. To check moving cutoffs, on $[x/\omega(x),2x]$ the relative difference between the local logarithmic scale and $\log x$ is $O(\log\log(3x)/\log x)$. Bracket every endpoint between fixed slightly expanded and contracted powers of the local argument. Any normalized harmonic discrepancy is bounded by a fixed constant times the sum of one-row reciprocal masses of the endpoint strips, plus a term tending to zero. Indeed each local indicator has ordinary dyadic first moment bounded by that mass in the limit, hence the same moving-logarithmic upper bound by partial summation. Send the fixed expansion to zero. Finite interpolation and (1) now give two-site independence for all bounded functions of finitely many prime-size bins in every fixed class at every permitted moving logarithmic window.

## Centered digits, valuation transfer and the three density conclusions

Use the four terms of the two-tag sieve with $m=n-h$. Insert the fixed progression mask in the bounded digit factor of each Kátai argument. For the lower digit, the affine forms $rt-h,st-h$ have gcd dividing $|h(r-s)|$ for distinct fixed dilation primes $r,s$. Thus every selected positive-exponent prime is disjoint between the two copies, and the half-budget bound $2(2b+1/3)=1$ persists. In the peeled upper digit calculation the shared prime divides $t$, so it can equal a tag divisor of $rt-h$ or $st-h$ only if it divides fixed $h$. The two tag pairs at these forms are again disjoint, and the modulus budget $4b+1/11<1$ is unchanged. The nonzero shared frequency is multiplied by $r-s$, exactly as for $h=1$. The additional congruences on $rt,st$ in each off-diagonal either are incompatible or select a fixed class for $t$; parameterizing that class merely adds a common nonzero slope to the affine estimate. The direct and peeled centered modes therefore have ordinary dyadic mean $o(1)$, and hence moving-logarithmic mean $o(1)$ by applying partial summation to the versions with local cutoffs. For a bounded sequence with ordinary partial sums $o(y)$, the endpoint terms are $o(1)/\log\omega(x)$ and the integral term is bounded by $\sup_{y\ge x/\omega(x)}o_y(1)$. The lower-exponent unbounded deficiency count is restored by the geometric positive first-moment tail, with the harmless factor $M$ from restriction to a progression. Reciprocal and bin-boundary strips are restored in the same order as in the original proof. The unmarked upper term $S_{11}(n)\sum_{q\mid n}w(\log_n q)$ uses a bounded first-row bin function after lower truncation; it is covered by the finite interpolation above, with no restriction to a lone smoothness label. The unmarked one-row reference constants and the rational bound $c_*$ are exactly those in the companion computation. [Two-tag identities and pointwise sieve](../../near-windows/complete-adjacent/verification/MixedMoments.md)

For $p\mid m$, $p>2|h|$, positive $h$ implies $v_p B(m+h)=v_p B(m)$, by multiplying the ratios $B(k)/B(k-1)=2(2k-1)/k$ for $m<k\le m+h$. When $h=-d<0$, the converse product is $B(m-d)/B(m)=\prod_{j=0}^{d-1}(m-j)/(2(2m-2j-1))$ and its valuation equals $v_p(m)$. These large primes cannot divide both $m$ and $n$. For the finitely many $p\le2|h|$, each of $v_p(n)$ and $v_p(m)$ is tight under ordinary averaging on the fixed progression. The supplied binomial valuation $v_pB(n)$ diverges in probability there, since finitely many low digits are fixed but the free higher digits in any fixed block become uniform, and many individual digits force carries. It follows that the small-prime demands are met except on a set of relative density zero. This also proves the stronger one-site equivalence for $h<0$.

The pointwise sieve and the preceding relative moving-logarithmic means give, for **every** permitted $\omega$,
$$
 \liminf_{x\to\infty}\frac{M}{\log\omega(x)}
   \sum_{x/\omega(x)< n\le x,\ n\ \mathrm{counted\ by}\ A}\frac1n\ge c_* .
$$
For each $\epsilon>0$ there are $L_0,x_0$ such that the same finite expression is at least $c_*-\epsilon$ whenever $x\ge x_0$ and $L_0\le L=\log\omega\le\log\log(3x)$. Otherwise one could choose divergent violating $x_i,L_i$ and prescribe one admissible function by setting $\omega(x_i)=e^{L_i}$ and $\omega(x)=\log(3x)$ elsewhere. Choose a fixed $L\ge L_0$ and enlarge $x_0$ so it is admissible for every $x\ge x_0$. Sum over the disjoint consecutive windows of logarithmic width $L$ ending at $x,xe^{-L},\ldots$ down to $x_0$. This proves full relative lower logarithmic density at least $c_*$. Partial summation shows that relative upper ordinary density dominates relative upper logarithmic density. Finally, the last window by itself gives $MA(x)/x\ge (c_*-\epsilon)Le^{-L}$ for all sufficiently large $x$, strictly positive on taking $\epsilon<c_*$. This last bound involves the window length chosen for the fixed $a,M,h$; the sharp constant is established for upper ordinary and lower logarithmic densities.

The earlier manuscript used moving logarithmic windows for the unconditioned $v=32$ sieve and established the $2^{-78}/h$ ordinary lower bound by restricting to multiples of $h$. The all-residue moving-window argument above permits the peeled $v=11$ term at the sharp constant, with arbitrary fixed gap. [Earlier moving-logarithmic argument](../../near-windows/complete-adjacent/CompleteAdjacent.md) [Earlier fixed-multiple anchor](../../near-windows/integer-scales/AnchorMultiples.md)
