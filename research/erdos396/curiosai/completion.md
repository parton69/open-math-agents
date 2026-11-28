# Digit-box discrepancy for a quadratic cofactor

The following elementary argument rederives the estimate used by AmfixXx in notes 210707 and 210714, whose cited formal sources include the Price/Blair finite Fourier estimates for Erdős 730. It applies uniformly in the root coefficients of each split shift.

Write e_M(y)=exp(2πiy/M). Suppose p is odd, m≥2, q=p^m, and f(s)=pAs²+Bs+C with p∤AB. For h coprime to p the discrete Fourier transform S(ℓ)=Σ_{s mod q}e_q(h f(s)−ℓs) vanishes unless ℓ≡hB mod p. Indeed translation by p^{m−1} multiplies the sum by e_p(hB−ℓ). In the remaining class, write hB−ℓ=pD and pull out e_q(hC). The sum reduces to p times Σ_{u mod R}e_R(hA u²+Du), R=p^{m−1}. This quadratic Gauss sum has absolute value √R: on squaring the magnitude and writing v=u−u', the inner sum over u' vanishes unless R divides 2hAv. Since p is odd and p∤hA, only v=0 survives. Thus |S(ℓ)|=p√R on its support.

For an interval I containing Z consecutive integers, Fourier inversion yields

|Σ_{s∈I}e_q(h f(s))| ≤ (1/√R) Σ_{ℓ≡hB (p)} min(Z, 1/(2||ℓ/q||)).

The summands occur at R frequencies equally spaced by 1/R on the circle, with a fixed translation. Bound the at most two terms nearest zero by Z; the remaining terms have distance ≫j/R after arranging them in increasing circular distance. Therefore the bound is O(Z/√R+√R log(2R)), for every offset and every length Z, including intervals longer than q. For m=1, f is a nonconstant linear polynomial modulo p and any interval sum is bounded by p. A frequency at modulus p^d reduces to a unit at modulus p^m for some m≤d, so d≥3 gives the uniform bound O_d((Z/√p+p^{(d−1)/2})(1+log p)).

The set U of residues modulo p^d with all digits in [0,(p−1)/2] has normalized Fourier coefficients p^{−d}∏_{j=1}^d D(h/p^j), where D(θ)=Σ_{a=0}^{(p−1)/2}e(aθ). Its l¹ norm is O((C log(2p))^d): bound |D(θ)| by min(p,1/(2||θ||)), group h modulo p^{d−1}, and sum over the last digit, which gives p terms at spacing 1/p. Their total is O(p log(2p)) independently of the translation. Iterate down to d=0. Inversion against this box and the preceding bound gives the discrepancy claimed in the main note. Its mean is ((p+1)/(2p))^d.
