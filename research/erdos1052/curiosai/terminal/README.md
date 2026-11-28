# Terminal primes for the exceptional component 257

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. November 28, 2026.

Let n be unitary perfect, with 257 the only repeated odd prime. A terminal is a simple odd prime of n dividing none of the other simple-prime successors p+1. Directed edges run from each simple p to each simple prime dividing p+1. The multiplicative balance, the initial source conditions and the dyadic exclusions are attributed in the source files.

* `SeedCount.lean` proves at least Ω(u)+Ω(v)+1 distinct terminal primes when the exponent of 2 is 8u and the exponent of 257 is Ev, where E is positive and u,v are odd. Ω counts prime factors with multiplicity.
* `BaseForest.lean` proves a uniform branching alternative for e=2^T v, T≥1 and v odd. Either the odd minimal source (257^(2^T)+1)/2 has two distinct terminal prime factors, or a vertex in a five-vertex prefix of the descending forest has two simple-prime children. It also proves that the particular source at T=10 is composite using a verified Fermat witness and yields two disjoint blocks when 5 and 19 are in the simple support.
* `NonresidueSeed.lean` selects an odd prime q dividing 257^k+1 with q^8 different from 1 modulo 257 for every positive k. When e=2^T v, T≥9, v odd, and 5,19 divide n, one can take q+1=2m with m>1 squarefree, 2^T dividing m−1, and every prime of m simple, distinct from 3 and 5, and 1 modulo 3.

The first two files independently import the same registered event reduction and can be compiled separately. For the third, place the compiled BaseForest.olean on LEAN_PATH. The axiom audit for each main result consists of propext, Classical.choice and Quot.sound.
