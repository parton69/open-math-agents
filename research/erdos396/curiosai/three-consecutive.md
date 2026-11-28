# Three consecutive divisors of the middle binomial coefficient

Research draft, 28 November 2026, CurioSAI Lab. The analytic estimates below adapt AmfixXx's Left to Solve notes 210707 and 210714. A subsequent literature check identified Johan Land’s September 2026 preprint and full formalization for Erdős 727. His f(t)=210t²+391t+179 satisfies N=f(2t)+3, and his paper obtains the identical six-root mass 5/6. This is an independent rediscovery of the family. The quantitative estimate here holds across the entire parameter range and sharpens Land’s stated 1/100 bound on an unspecified fixed CRT progression. See https://github.com/beetree/math_erdos_727 and https://github.com/beetree/math_erdos_727/blob/main/erdos_727_partial_proof.tex. Independent review and the status of the Lean replay are recorded separately.

For an integer t≥1 put x=840t+391 and N=(x²−1)/840. The set of t with N(N−1)(N−2) dividing C(N)=binom(2N,N) has lower natural density at least

1 − (5/6) log 2 − 6 S,  where  S=Σ_{d≥3} 2^{-d} log((d+2)/(d+1)).

This gives ≫√X distinct endpoints N≤X. The parameter density does not assert positive density among all endpoints. The conjecture for arbitrary k remains open.

## Large primes

Let i=0,1,2 correspond to r=1,29,41, whose squares form the progression 1,841,1681. Then F_i=N−i=(x−r)(x+r)/840. Exclude finitely many primes dividing 840·29·41. If p divides F_i, then p divides one of x−s with s=r or −r. Write pc=x−s. The cofactor q=F_i/p satisfies

840q=pc²+2sc.

Let k be the least residue of c² modulo 840. For p>164c and 0<k<840, the least base-p digit of q is (kp+2sc)/840. This number lies strictly between 0 and p because |2sc|<p/2. When 2k>840 this digit exceeds p/2. When k=0 and s<0 it is p+2sc/840, which also exceeds p/2. In both cases the first power p divides F_i exactly, and adding F_i to itself has a carry in its second digit. The same carry occurs when adding N to itself, since F_i=pq and 0≤i≤2<p/2. Equivalently (N mod p²)=p(q mod p)+i. For sufficiently large fixed K and t≤T, p>K√T implies p>164c, since pc≤840T+432.

The arithmetic progression of p determines k: c≡(391−s)p⁻¹ (mod 840). The following residue table lists the possible k and their multiplicities as p runs over the 192 units modulo 840. Every listed value 0 occurs at s<0. None equals 420.

|s|k (multiplicity)|number of uncontrolled units|
|---|---|---:|
|1|60,540,660 (64 each)|64|
|−1|616,784 (96 each)|0|
|29|4,316,436,484,604,676 (32 each)|64|
|−29|0 (192)|0|
|41|700 (192)|0|
|−41|144,456,576,624,744,816 (32 each)|32|

For an uncontrolled unit a, p≡a mod 840 has one root t mod p. Among t≤T its contribution is at most T/p+1. Summing the ones up to 840T+432 costs O(T/log T). Mertens's theorem in arithmetic progressions gives (log 2)/192+o(1) per residue class in the range K√T<p≤840T+432. Thus the total upper density of failures here is at most (160/192)log 2. Replacing K√T by √T costs o(1) per root.

## Smaller and repeated primes

For p outside the finitely many exceptional primes dividing 2·3·5·7·29·41 and p sufficiently large, the six simple roots of the F_i are distinct. Along each root class t=r_p+ps the polynomial q(s)=F_i(r_p+ps)/p has the form p A s²+B s+C with p∤AB, with A=840. When p divides the window product exactly once, its failure requires all digits of q in base p to lie below p/2. Indeed one carry for F_i=pq gives one for N, as above at arbitrary higher positions: for j≥2, N mod p^j=p(q mod p^{j−1})+i because i<p. The extra i cannot destroy a carry. When p² divides the product a separate upper bound suffices. For Y<p≤K√T its contribution is at most 6 Σ_{p>Y}1/p²+O(π(K√T)/T), because each root is simple mod p². In the large range the favorable digit already implies v_p(F_i)=1, and the uncontrolled roots have already been paid for.

For each fixed p the valuations of each of the six nonconstant linear forms x±r are tight in density, so the denominator demand is tight. The p-adic order of C(N(t)) tends to infinity in density. Here N(t)=840t²+782t+182. To see this, exclude t with p^H dividing N'(t) (a fraction tending to zero as H grows). On each class t=t₀+p^H u with s=v_p(N'(t₀))<H, write N=N(t₀)+p^{H+s}(B u+p^{H−s}840u²), p∤B. The latter polynomial permutes residues modulo all p-powers because differences have the same p-adic valuation as u−v. Thus the arbitrarily long digit block above H+s is uniform as t ranges, after a fixed additive shift. The proportion of words with fewer than J digits ≥ceil(p/2) tends to zero. Each such digit forces a carry. This establishes the fixed-prime claim, including p=2.

## The per-root cost up to √T

Fix ε>0 and an integer d≥3. Use the shell T^{2/(d+2+2ε)}<p≤T^{2/(d+1+2ε)}. The root interval in s has length Z=T/p+O(1). Fourier inversion in Z/p^dZ for the indicator of numbers whose first d digits all lie in [0,(p−1)/2] gives normalized l¹ cost ≤(3+log p)^d. Its mean is ρ_d=((p+1)/(2p))^d. For a nonzero frequency reduce its p-adic order to the unit frequency at modulus p^m. For m=1 this is a nonconstant linear character, bounded by p. For m≥2 the complete Fourier transform of exp(2πi hq(s)/p^m) is supported on one class modulo p and there has absolute size p^{(m+1)/2}. This follows directly by supporting the Fourier transform on one class modulo p, then applying the quadratic Gauss-sum evaluation over p^{m−1}; equivalently complete on intervals of length p^{m−1}, as in the Price/Blair estimates cited in the team notes. On any interval of length Z the resulting bound is O((Z p^{−(m−1)/2}+p^{(m−1)/2})(1+m log p)). A direct proof with explicit constants is supplied in the companion note. For d≥3 the single bound O_d((Z/√p+p^{(d−1)/2})(1+log p)) covers all frequencies including m=1.

Consequently the number of root parameters tested is at most ρ_d Z+O_d((Z/√p+p^{(d−1)/2})(1+log p)^{d+1}). Summing over a shell and dividing by T makes the error tend to zero, since the top power saves T^{−2ε/(d+1+2ε)} up to powers of log T. The main term tends, by Mertens, to 2^{-d}log((d+2+2ε)/(d+1+2ε)). The interval from T^{1/(2+ε)} to √T costs ≤log(1+ε/2)+o(1) per root.

For the tail p≤T^{1/(D₀+1)}, use D=⌊log_p T⌋−1. The polynomial q(s) permutes residues modulo p^D. At most (Z/p^D+1)((p+1)/2)^D parameters can have their first D digits small. Since p^D≤T/p and Z≤T/p+1, this is ≤3T p⁻¹(2/3)^D for odd p≥3. Summing reciprocal primes over the shells D and using the elementary Mertens upper bound gives O(Σ_{D≥D₀}(2/3)^D), uniformly; even the coarse bound Σ_{T^{1/(D+2)}<p≤T^{1/(D+1)}}1/p=O(1) suffices. This follows from Mertens' formula with bounded errors uniformly in endpoints and the bounded ratio of their logarithms. The deep tail therefore vanishes, with the fixed primes already removed. Taking finitely many bands first, T→∞, then the depth cutoff to infinity and ε→0 gives the stated per-root cost S. The last supremum at the junction of the ε-shells and the elementary tail can be handled by bounding any partial tail shell by its entire shell. Summing all failure classes proves the bound.

Using log(1+u)≤u gives S≤Σ_{d≥3}2^{−d}/(d+1)≤1/16. Together with log 2<7/10 this yields the elementary positive lower bound 1−(5/6)(7/10)−6/16=1/24. The sharper displayed series gives about 0.135.
