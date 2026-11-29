# A lower density bound for the complete adjacent pair

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

An independent review establishes a lower bound of $11662837554483019/10^{35}$ and connects the four analytic moments to the exact divisor set in Lean. [Proof, literature review and verification](verification/README.md)

The lower ordinary natural density of
$$\{n\ge2:n(n-1)\mid\tbinom{2n}{n}\}$$
exceeds $2^{-63}$. For any fixed positive gap $d$, sampling endpoints $N=dt$ gives the same lower bound in $t$ for $N(N-d)\mid B(N)$. This yields a bound $2^{-63}/d$ among all endpoints. One may also require any prescribed fixed power of either factor while retaining a positive lower density. The original Erdős problem asks for all window lengths. The theorem here controls the full prime-power demand for a window of length two. [Main argument, literature and variants](CompleteAdjacent.md)

Here are independently chosen weights and an exact numerical proof for the stated constant. Put $m=n-1$, work on $X<n\le2X$, let $S_v$ denote smoothness with cutoff $X^{1/v}$, and let $C(y)$ count the deficient prime bases for $y\mid B(y)$. Set $v=11$. At $m$ let $K$ count primes with exponent $\log_Xp\in I=(81/1000,1/12]$. Put $W=\binom K2$ and $L=\log((1/12)/(81/1000))$. The one-site factorial law gives $E W=L^2/2$ and $E\binom K4=L^4/24$. The exponent sum of the four tags is at most $1/3$. For large $X$, $K\le12$ since $13\cdot81/1000>1$.

Mark a successful pair by the simultaneous event $S_{11}(n), S_3(m), C(n)=C(m)=0$. On $S_3(m)$ we only need to test the small primes $p\le X^{1/3}$; write $C_{\le1/3}(m)$ for their deficient count. For every nonnegative integer $K\le12$,
$$W\le3+3\tbinom K4.$$
It follows pointwise that, with the initial restriction $S_{11}(n)$,
$$3\,1_{\rm success}\ge W 1_{S_3(m)}-W C_{\le1/3}(m)-W C(n)-3\tbinom K4.$$
The smooth indicator and the unmarked tags factor between the two consecutive arguments by the joint unmarked profile law. After selecting the two tags of exponents $x,y$ at $m$, the remaining normalized log size is $1-x-y$. Thus the mean of the first term is at least $\rho(11)(L^2/2)\rho(3(1-2\cdot81/1000))$. The mixed law yields an upper bound $\rho(11)(L^2/2)(\mu_3+2/2048)$ for the second term, where $\mu_3=\int_0^{1/3}w(x)\,dx/x$. The two coincidences with a selected tag cost at most $2/2048$ since $\lfloor1/x\rfloor\ge12$ there. For a distinct deficient prime the total exponent cost is at most $2/12+1/3=1/2$; endpoint strips restore equality. The third term has mean $(L^2/2)\theta_{11}$ by the shared-tuple law: $2\cdot(2/12)+1/11<1$. Here
$$\theta_v=\int_0^{1/v} w(x)\rho(v(1-x))\,dx/x$$
is the one-site expectation $E[1_{S_v}C]$. Prime powers and the cutoff at small $x$ are covered by the first-moment exhaustion, with all tag counts uniformly bounded. The last term has mean $3\rho(11)L^4/24$. [Tagged and shared-tuple proof](../PeeledKatai.md) [One-site and small-prime justification](../MomentTails.md) [Unmarked joint law, §11.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf)

The script uses rational midpoint lower sums and trapezoidal upper sums for the logarithms. It bounds Dickman values by two outward integer recurrences on a mesh of width $1/8000$ and evaluates the numerator of $\theta_{11}$ using 16 boxes per reciprocal band with the remaining tail estimated geometrically. The resulting lower bound, rounded down, is $1111007473570249/10^{34}>2^{-63}$. A second proof with two different endpoints and a uniform cap on $W$ gives $2^{-78}$. The weaker qualitative proof in the main manuscript uses Teräväinen's published moving logarithmic correlation theorem and deduces positivity of ordinary lower density. [Independent rational computation](independent.py) [Finite Lean inequalities](WeightedSieve.lean) [Teräväinen, Theorem 1.4 and §4](https://doi.org/10.1017/fms.2018.10)

A uniform high-digit estimate gives the same fixed divisor throughout a square of binomial coefficients. Its side grows as a power of the endpoint. [Proof and explicit exceptional-set bound](MovingBinomials.md)

The [Lean divisibility transfer](AdjacentDivisibilityTransfer.lean) combines the prime powers of two consecutive rows. The [power bounds](AdjacentPowers.md) allow a fixed power on one endpoint. A [third specified row](ThirdSite.md) leaves a squarefree residual with at most four prime divisors. All but finitely many choices of the [third shift](CofiniteShifts.md) give complete divisibility at positive upper density. [Deficit tails](DeficitTails.md) give the single-row asymptotic.
