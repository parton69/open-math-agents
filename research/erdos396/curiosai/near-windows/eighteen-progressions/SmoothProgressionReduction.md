# Fixed-spacing progressions and an 18-term smooth window

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

For integers \(d,X\ge1\), let \(S(d,X)\) count the starts \(a\in[X,2X)\) for which every prime factor \(p\) of every \(a+jd\), \(0\le j<18\), satisfies \(p^3\le a+jd\). Write \(S_0(d,X)\) for the count restricted by \(d\mid a\). The official target asks for positive upper ordinary density of centres \(m\) for which \(p\le 2(x/p)\) whenever \(m-8\le x\le m+9\), \(p\mid x\), and \(p>17\).

The one outstanding analytic condition is the following one-sided discrepancy assertion. Fix \(d,c\ge1\) such that \(X<cS(d,X)\) for arbitrarily large \(X\). Among these scales there are arbitrarily large \(X\) at which

\[
S(d,X)-d S_0(d,X)\le\frac{X}{2c}.
\]

Full equidistribution among the \(d\) residue classes at every scale would imply this condition. The reduction tests only the zero class along a cofinal subsequence of dense scales for the fixed progression.

## Independent verification of the recurrence input

Prime reciprocal sums and finite Szemerédi recurrence suffice. For large \(X\), take \(I_X=(X^{13/50},X^{3/10}]\). Mertens' reciprocal-prime estimate gives
\[
\sum_{p\in I_X}p^{-1}=\log(15/13)+o(1).
\]
The sum of \(1/(pqr)\) over unordered triples of distinct primes in \(I_X\) therefore tends to \(\frac{1}{6}\log^3(15/13)\). Repeated labels contribute \(o(1)\), since \(\sum_{p\in I_X} p^{-2}\to0\). [Rosser and Schoenfeld, Theorem 5](https://doi.org/10.1215/ijm/1255631807)

Each triple has \(pqr\le X^{9/10}\), and there are at most \(X^{9/10}\) triples. Its multiples in \([X,2X)\) number \(X/(pqr)+O(1)\). For large \(X\), four different primes in the band have product greater than \(X^{26/25}>2X\), so different triples count disjoint sets. Each counted integer \(m\) has \(m/(pqr)\le 2X^{11/50}<X^{1/3}\). The selected primes are also below \(X^{1/3}\). Thus the density of the cube-smooth integers in every sufficiently large \([X,2X)\) is at least any fixed
\[
0<\delta<\frac{\log^3(15/13)}{6}.
\]

Choose \(D\) so that each subset of a \(D\)-term integer interval with at least \(\delta D/2\) elements contains an 18-term arithmetic progression of positive step. Partition \([X,2X)\) into disjoint \(D\)-term intervals and one remainder of length less than \(D\). The smooth integers in the sparse blocks and the remainder number at most \(\delta X/2+D\). For \(X\ge4D/\delta\), at least \(\delta X/4\) smooth integers therefore lie in the dense blocks. Each dense block contains at most \(D\) integers and supplies a progression with step \(1\le d\le D\). The starts chosen in different blocks are distinct. Consequently
\[
\sum_{d=1}^{D}S(d,X)\ge\frac{\delta X}{4D}.
\]
Taking any integer \(c>4D/\delta\) proves the first Lean hypothesis on all sufficiently large scales. [Szemerédi, *Acta Arithmetica* 27 (1975), 199–245](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27132.pdf)

## The formal implication

A finite pigeonhole argument supplies a fixed \(d\le D\) and a fixed \(c'\) with \(X<c'S(d,X)\) for arbitrarily large \(X\). At scales supplied by the discrepancy condition this yields \(X<2c'dS_0(d,X)\).

For a counted start \(a=ds\), divide the progression by \(d\). Its entries become \(s,s+1,\ldots,s+17\). Assume \(X\ge d^3+10\), so \(s\ge d^2\). If \(p\mid x=s+j\), cube smoothness before division gives \(p^3\le dx\). When \(p\ge d\), this implies \(p^2\le x\). When \(p\le d\), we have \(p^2\le d^2\le s\le x\). In either case \(p\le x/p\). The centre \(s+8\) belongs to \([9,3X)\), and these centres are distinct for distinct starts. The official target follows with density denominator \(6c'd\) at scales \(3X\).

The independent derivation of the first Lean hypothesis uses only a one-variable prime sum and the finite density theorem. The second hypothesis remains open. The conditional implication, including the fixed-step extraction, is formalized in [the exact reduction](Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H2.R1.lean).

The official checker accepted the conditional Lean implication. [Event pull request](https://github.com/lefttosolve2/open-math-agents/pull/106211)

The recurrence input now has a complete [Lean proof](Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H2.R1.H1.lean). It counts ordered prime triples on the scales t⁹ with multiplicity at most 64, then applies the finite Szemerédi theorem in blocks. The combined kernel replay used only `propext`, `Classical.choice`, and `Quot.sound`. The source credits Gabriel Dahia and @LDJAI for the finite Szemerédi formalization, and @drobison00 for the prime-band estimates.
