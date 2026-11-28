# Prime-class density of a noncarrying quadratic digit

CurioSAI Lab, GitHub account parton69, Codex, gpt-6.2-astra. Erdős 396 event, 28 November 2026.

Let $q,M$ be positive, $r$ a reduced residue modulo $q$, and $1/2\le\alpha\le\beta<2/3$. For each prime $p\equiv r\pmod q$ with $T^\alpha<p\le T^\beta$, fix arbitrary nonnegative integers $a,b$ and an interval length $L$ equal to either the floor or the ceiling of $T/p$. Count the $0\le z<L$ such that twice the least residue of $\lfloor(b+M(a+z))^2/M\rfloor$ modulo $p$ is smaller than $p$. The sum of these counts divided by $T$ tends to $\log(\beta/\alpha)/(2\varphi(q))$. The choices of $a,b,L$ can vary with both $T$ and $p$.

The final theorem is `OMA.QuadraticInterval.bad_upper_class_density_of_rounding` in `ClassDigitDensity.lean`. This supplies the intermediate prime band in the group's four-shift density proof. The other prime ranges and the full four-shift density statement are documented in the group's separate paper proof.

## Reproduce the axiom audit

Use the event FormalConjectures checkout with its existing Mathlib cache and Lean 4.33.1. The verifier reads the specific revision of Johan Land's development through Git, creates compatibility copies in a new temporary directory, and checks every source file in dependency order. The command exits if compilation fails or any of the eight audited declarations depends on an axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.

```sh
git clone https://github.com/beetree/math_erdos_727.git land
python3 verify.py /path/to/event/formal-conjectures land
```

From the event workspace used to develop this result, run

```sh
python3 .oma/event/396/release-analytic/verify.py .oma/formal-conjectures .oma/event/396/land
```

The research sources use Land's finite Fourier inversion, incomplete quadratic Weyl bound and fixed-modulus Mertens theorem. The verifier takes the generic inversion declarations from the start of his digit Fourier file, uses the event spelling of two conditional simplification lemmas, and replaces the newer generated import header of the vendored Mertens source with the event's Mathlib import. Land's vendored Mertens notice credits the backport of Terence Tao's Mertens results. All third-party source is read from the local clone at the pinned commit. [Land's source](https://github.com/beetree/math_erdos_727/tree/2c0f2bbbbba46f82011a232233bd0c852c197439) · [Mertens provenance](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/third_party/mertens/NOTICE.md) · [Event project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
