# Additional primary-source comparison

This addendum records a bounded comparison, not a certificate of first
publication of the present families or examples.

## Bibliographic verification

The Fibonacci Association table of contents identifies Pajunen's article in
*A Collection of Manuscripts Related to the Fibonacci Sequence*, the 18th
anniversary volume published in 1980, pp. 162–166:

https://fq.math.ca/collection.html

The article was read from the scanned primary text at
https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf . Its official download is
https://fq.math.ca/Books/Collection/pajunen.pdf . Theorem 2 is on printed
page 163. The comparison E<q versus E>=q is derived in the main research note.

## Comparison with Amato–Hasler–Melfi–Parton

The primary paper *Primitive weird numbers having more than three distinct
prime factors* was published in Rivista di Matematica dell'Università di
Parma 7(1) (2016), pp. 153–163. The journal's metadata and full author
manuscript are:

https://www.rivmat.unipr.it/vols/2016-7-1/amato-et-al.html
https://arxiv.org/pdf/1803.00324

For its Theorem 3.1.1 applied to seed s=2^k and primes p<q, put
M=σ(s)=2^(k+1)-1. The theorem uses gaps
j*q+M < E < (j+1)*p for 0<=j<=floor((p-M)/(q-p)).

In either dyadic family here, the construction gives M<p<2*M and
q=t*(p+1)+1 with t>=2. Thus q-p>p>M>p-M, so the displayed floor is zero.
Its sufficient gap then requires E<p. Our construction instead has E>=q>p,
so these parameters are outside that direct specialization of Theorem 3.1.1.
Theorem 3.1.2 explicitly requires the final prime factor to exceed the
abundance; this also cannot hold for these high-excess examples when the
final prime is q.

This is a deduction from the hypotheses of two sufficient criteria. It does
not exclude their general methods, other choices of deficient seeds in
other factorizations, enumeration algorithms, or other published
parametrizations. In particular the later paper *Primitive abundant and
weird numbers with many prime factors*,
https://arxiv.org/pdf/1802.07178 , develops broad enumeration methods; this
addendum makes no claim that our individual integers were absent from all
such computations.
