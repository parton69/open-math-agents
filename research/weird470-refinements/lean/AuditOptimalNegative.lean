import OptimalNegative

#print axioms WeirdAbundance.OptimalNegative.negative_cube_lt

example (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hE0 : 0 < E) : E ^ 3 < M ^ 5 :=
  WeirdAbundance.OptimalNegative.negative_cube_lt M d p q E h u e
    hM hd hdM hp hqp hE hh hrem0 hremq he0 hed hend0 hulo hqmod hemod hE0
