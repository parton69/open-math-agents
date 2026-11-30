import OptimalMonotonicity

#print axioms WeirdAbundance.OptimalMonotonicity.affine_cube_fifth_decreases
#print axioms WeirdAbundance.OptimalMonotonicity.d_endpoint
#print axioms WeirdAbundance.OptimalMonotonicity.endpoint_square_ratio_increases
#print axioms WeirdAbundance.OptimalMonotonicity.endpoint_ratio_increases

example (E M A t u : ℤ) (hE : 0 ≤ E) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 3*A*M ≤ 5*t*E) :
    (E+A*u)^3*M^5 ≤ E^3*(M+t*u)^5 :=
  WeirdAbundance.OptimalMonotonicity.affine_cube_fifth_decreases E M A t u
    hE hM hA ht hu hs

example (t B d : ℤ) (ht : 2 ≤ t) (hB : t+2 ≤ B) (hd : B+1 ≤ d) :
    (((t+1)*B-1)*d+B^2+B)^3*((t+1)*B+t)^5 ≤
      ((t+2)*B^2+(t+1)*B-1)^3*(t*d+B)^5 :=
  WeirdAbundance.OptimalMonotonicity.d_endpoint t B d ht hB hd

example (t B C : ℤ) (ht : 2 ≤ t) (hB : 1 ≤ B) (hBC : B ≤ C) :
    ((t+2)*B^2+(t+1)*B-1)^3*((t+1)*C+t)^5 ≤
      ((t+2)*C^2+(t+1)*C-1)^3*((t+1)*B+t)^5 :=
  WeirdAbundance.OptimalMonotonicity.endpoint_ratio_increases t B C ht hB hBC
