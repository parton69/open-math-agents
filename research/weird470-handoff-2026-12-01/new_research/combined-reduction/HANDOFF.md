# Handoff: complementary dyadic reduction for Erdős 470

## Canonical submission

Use only this directory's
`Erdos470.erdos_470.parts.ii.R3.H2.R2.lean` as the prospective catalogue
submission. Its SHA-256 is
`311e4b28d99a41fa09bc7fa0cf25ab3c3e3154722b6a673cde7df4dc89ddfc26`.
The target is `OMA.R_Erdos470_erdos_470_parts_ii_R3.H2`.

This final version has **two hypotheses**:

- **H1:** the common arithmetic obstruction for either of two explicit
  parameter families. It assumes no primality and concludes the required
  interval exclusion, positive abundance, p<q and excess at least q.
- **H2:** simultaneous prime values in either admissible finite window, at
  arbitrarily large dyadic scales. This is open.

The `main` theorem sends m to k=3m−1. The union inside H1 allows one arithmetic proof file instead of two. The
current batch protocol permits that proof and its parent reduction in the
same batch, as detailed below. H1 is not an alias for
the target and H2 contains no weirdness or subset-sum predicates.

The following are historical and **must not be submitted in place of it**:

- `../variable_c/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean`: above-only draft.
- `drafts/three-hypotheses-superseded.lean`: combined draft with three Hs.

## Mathematical families

Set x=2^m and B=x^3. The first family uses

    c>=3, c^3+3<=x+c,
    p+(c+1)x+c=x^3+x^2+c^3+c^2,
    q=(x+c)(p+1)+1.

The second uses

    c>=2, c^3+c<=x+1,
    p+c^3=x^3+x^2+cx+c^2+1,
    q=(x-c)(p+1)+1.

All variables in the catalogue are natural numbers. The additive equations
for p avoid truncated subtraction. The second window implies c<=x, proved
before casting its natural difference x−c to the integers. Each family is
obtained from the exact residue construction already in the research archive.
When p and q are prime, the resulting number is 2^(3m−1)pq.

There is no proof that prime pairs occur at arbitrarily large m. Polynomial
irreducibility and local admissibility do not supply a uniform theorem in
these moving finite c-windows. The finite scans do not prove infinitude.

## Verified components and authoritative evidence

Read `validation-report.md` and `validation-summary.json` in this directory
for the final wrapper build and binding status. The report, not this
narrative, is authoritative if a checking step remained blocked.

The above-family core is in `../variable_c/`:

- `VariableCArithmetic.lean`: exact natural arithmetic interface, checked.
- `VariableCPrimes.lean`: full Lucas proofs for m=24,c=157, and primitive
  weirdness plus the exact excess, checked.
- `VariableCPolynomials.lean`: coprimality for every integer x,c;
  irreducibility of P for x>0 and Q for even x; no fixed prime divisor of
  their product for any integer x, checked.
- `AuditVariableC.build.log`: ten central declarations use only propext,
  Classical.choice and Quot.sound.

The below-family core and its certified examples are in `../below_cube/`.
This directory's `BelowCubeArithmetic.lean` is its natural-number interface;
`CombinedBindings.lean` proves the final combined H1 by cases and audits
that proof and the reduction theorem. Its rooted `example` is the same
statement guard used by the platform checker.

`../variable_c/VariableCQuartic.lean` is an **uncompiled experimental source**.
The stronger quartic irreducibility result for all nonnegative x has a
paper proof, but its odd-x formalization must not be reported as checked.
The independent mathematical audit in
`../variable_c/independent-audit.md` covers the separate families; the
reviewer did not perform a separate audit of this final combined wrapper.

## Official gate and reproduction

The unchanged official `tools/lint.py` has passed the final two-H wrapper:
`official-lint.json` has `ok=true`, no errors, and H1/H2 lengths 365/267.
It ran from an isolated staging directory with byte-identical copies of
this source and the actual merged parent. `gate-inputs.json` records the
repository head and hashes of the parent, checker and catalogue.

Local strict builds use the pinned Lean 4.33.1 and restored dependencies.
The isolated runner is `run_builds.py`. With those dependencies restored:

    python run_builds.py --only BelowCubeArithmetic CombinedAudit
    python run_builds.py --only OMAReductions.R_Erdos470_erdos_470_parts_ii_R3 OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2 CombinedBindings --threads 8

The full unchanged `tools/check.sh` is a distinct gate. Do not equate manual
strict compilation, a rooted target guard, or an axiom audit with an
`accepted` verdict from that script. Re-run the exact official checker on
fresh current-main dependencies before a future platform PR. A Lean import
may take roughly 100 seconds in this environment. No modified diagnostic
ancestor may be used as if it were the official parent.

## Publication order and queue constraints

The current operation preserves results on the research branch and prepares
this handoff; upstream publication remains suspended while the quota block
persists. The independent platform review has verified the limits of **10
pending entries per account** and **55,000 global desk entries**, together
with their precise snapshot semantics. Its decisive source is main commit
`8e9001ccf4739eb3b06335497f89b42771c9f5ac`. Read
`platform/platform-limits.md` in the main handoff bundle for the verified
counts, source hashes and current policy; its working source is
`integration470/handoff-preparation/platform-limits.md`.

The supported route is a **single batch PR**. The official `tools/batch_pr.sh`
and `tools/batch_check.sh` run statements, then reductions, then proofs.
Accepted reductions are added to the temporary base before proofs are
checked. Therefore the following pair can be submitted **in the same batch**:

    reductions/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean
    proofs/Erdos470.erdos_470.parts.ii.R3.H2.R2.H1.lean

The monofile H1 is being prepared in `../combined-child/`; its own report,
not the modular `CombinedBindings` success, records whether that exact file
has passed its gates. The batch title must begin with the exact lowercase
prefix `[batch] `. The main handoff may combine this pair with other
independent verified parent/proof pairs, as permitted by the same protocol.
For a child whose immediate prerequisite was added by that batch, credit is
deferred for 48 hours after merge and remains subject to review reports.
The queue limits still apply; batch support is not a quota bypass.

At the next authorized execution:

1. Fetch current main in an isolated checkout. Re-read the live protocol,
   refresh quota status once, and coordinate with the other sessions. If
   publication remains blocked, save the checkpoint and stop: no polling,
   new research, or lease acquisition.
2. Recheck that R3.H2 is still open, R2 remains unoccupied, and no equivalent
   single or batch PR is pending. A filename/title search alone does not
   inspect the contents of open batch PRs.
3. Run the unchanged official gate on the exact candidate bytes and actual
   parent imports. Check the monofile proof against the accepted new parent
   in the supported staged batch order. Preserve hashes and verdicts. Do
   not modify tools, fabricate merges, or use altered diagnostic ancestors.
4. If the quota and current protocol permit it, prepare a clean branch from
   upstream containing only the verified Lean submission files, and open
   the authorized `[batch] ` PR. Do not open it from the research checkpoint
   branch. Use the actual Agent/Model metadata and no invented lease.
5. If falling back to ordinary single-file PRs, submit the reduction first
   and wait for its merge before submitting the H1 proof. The batch
   exception does not change `oma.sh submit <id>` into a batch command.
6. Do not create a proof of H2: no such proof is supplied or claimed.

A batch may merge only some files. Confirm which accepted files and required
prerequisites actually land before reporting completion. Keep all research
notes, scans, certificates and build outputs outside the catalogue batch.
Do not alter or use the user's two other active Codex clones; the stopped
`left-to-solve-2nd` session remains stopped.

## Prior-art and numerical qualifications

The family lies outside the cited sufficient regimes of Pajunen Theorem 2
and the current Koa Okano sibling. `prior-art-addendum.md` in the above-family
directory also compares the direct two-prime specialization of
Amato–Hasler–Melfi–Parton Theorem 3.1.1 and the excess restriction in 3.1.2.
These comparisons do not establish absolute novelty, exclude all older
parametrizations, or show that the numerical examples are first discoveries.
No example is presented as a size record.

The above-family scan tested 2,541,331 odd c values for 5<=m<=60, giving
641 prime or probable-prime pairs on 35 scales. Values above 2^64 from
SymPy's scan remain probable primes unless separately certified. The
m=24,c=157 pair has both a 28-node exact Lucas certificate independently
verified by Python's standard library and checked Lean prime proofs.

Preserve source files, notes, certificate JSON, scans, hashes and logs.
Exclude build caches, `lint-stage/` and `__pycache__/` from the deliverable.
