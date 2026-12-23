# Erdős Problem 216 in Lean: g(5) = 10 (Harborth 1978)


A Lean 4 proof of `Erdos216.erdos_216.variants.g5` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/216.lean)
(commit `f7c94ead`), one of the statements of
[Erdős Problem 216](https://www.erdosproblems.com/216):

| formal-conjectures declaration | statement | proof here |
|---|---|---|
| `Erdos216.erdos_216.variants.g5` | `(cardSet 5).Nonempty ∧ g 5 = 10` | `Erdos216.G5C.erdos_216_variants_g5_proof` (`Erdos216G5Lean/Harborth.lean`) |

`cardSet k` is the set of `N` such that every `N` points of `ℝ²`, no three collinear, contain an
empty convex `k`-gon (`k` points in convex position with no point of the set inside their convex
hull), and `g k = sInf (cardSet k)`. So the theorem says: every ten points in general position
contain an empty convex pentagon, and some nine points do not.

**Source of the mathematics.** The result and the proof are Harborth's: H. Harborth, *Konvexe
Fünfecke in ebenen Punktmengen*, Elemente der Mathematik 33 (1978), 116-118. The mathematics is
not ours; this repository contributes the Lean proof. It follows Harborth's case analysis:

1. ten points in general position contain a convex pentagon (Harborth cites `f(5) = 9`; we prove
   the ten-point statement directly, by convex-hull layers and finite checks over orientation
   sign patterns, `conv5_of_ten`);
2. a convex pentagon with two or more points of the set inside yields one with fewer, so there is
   a convex pentagon `F` with at most one interior point `m` (`reduce_interior`);
3. with no interior point `F` is a hole; with one, either some quadrilateral `m P_i P_{i+1} P_{i+2}`
   is not convex and `m` with four vertices is a hole (`hole_of_inside_triangle`), or every other
   point lies in one of five regions `A_i` at the edges of `F` (`region_cover`);
4. Harborth's case analysis on how the remaining four points fall into the `A_i`: a point of
   `A_i` on the inner side of an adjacent edge line (`hole_of_outside_B`), three points in one
   region (`hole_of_three_in_A`), exactly two (`hole_of_two_in_A`), one point in each of four
   regions (`hole_of_one_each`). These are Harborth's paragraphs "g(5) ≤ 17", "g(5) ≤ 12" and
   "g(5) ≤ 10".

In the three-points-in-one-region paragraph Harborth's text picks "a third point" without
specifying it further; the choice made here (the third nearest point to the edge, then the point
closing the hole by least triangle area) and the sub-cases that follow are our own completion of
his argument. The two-point lemma is stated for ten points, so that two further points outside
`F ∪ A_0` are available to the proof.

The lower bound uses a nine-point integer configuration with no empty convex pentagon, found by
computer search and checked in Lean by exact orientation signs over its 126 five-point subsets
(Harborth's figure gives another such configuration), together with the fact that `cardSet k` is
closed upwards (`N ∈ cardSet k → N + 1 ∈ cardSet k`, by removing an extreme point).

Everything is expressed through the orientation determinant `det3` (twice the signed area);
`pentagon_good` transfers a sign-language hole to the upstream `HasEmptyConvexNGon 5`. Finite
sign-pattern checks are kernel-checked (`decide +kernel`); the proof uses no `native_decide`,
no external SAT certificate, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## Earlier Lean work

Our proof was developed independently; we found afterwards that others had already formalized
this result in Lean, in their own wording. No code is shared.

- [CollinYuanjieRen/awards](https://github.com/CollinYuanjieRen/awards/tree/b8bb4f7803f921a7970abc880291ad9372111360/submissions/jsp-000198-smallk-cyr)
  (2026-09-16): `forces_empty_pentagon_iff` (`ForcesEmptyKGon 5 n ↔ 10 ≤ n`, in
  `EmptyPentagon/SmallHoles.lean`), submitted for the Justin Sun Prize problem JSP-000198, with
  its own definitions, not the formal-conjectures declaration. It also follows Harborth's argument.
- [competemath/tengoku](https://github.com/competemath/tengoku) (2026-11-19): the same files,
  reused under MIT (`Tengoku/Jsp000198Lean/EmptyPentagon/`).

Dates are the first public commit of the relevant proof.

What this repository adds is narrow: a proof of `erdos_216.variants.g5` exactly as stated in
formal-conjectures at the pinned commit `f7c94ead` (where it is stated with `sorry`), packaged for
Palomar. Neither the result nor its Lean proof is new.

Related: [EmptyHexagonLean](https://github.com/bsubercaseaux/EmptyHexagonLean) (Subercaseaux et
al., ITP 2024) formalizes the empty hexagon number `h(6) = 30` with its own definitions, with the
CNF unsatisfiability checked outside the Lean kernel. No code is shared.

## Layout

- `Challenge.lean`: definitions copied verbatim from formal-conjectures and the statement
  (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos216G5Lean/Defs.lean`: the same definitions as `Challenge.lean`;
  `Erdos216G5Lean/FCApi.lean`: one lemma (`Set.Triplewise.mono`) copied from formal-conjectures.
- `Erdos216G5Lean/Basic.lean`: `det3`, half-plane and hull lemmas, pentagons in sign language,
  the five-point sign oracle, `pentagon_good`, `hole_of_inside_triangle`, the nine points.
- `Erdos216G5Lean/Conv5Base.lean`, `SignVectors8.lean`, `SignVectors9.lean`, `Oracle5.lean`,
  `HullCases.lean`, `Layers332.lean`, `Layers332R.lean`, `Layers342o.lean`, `Layers342oR.lean`,
  `Layers431.lean`, `Conv5OfTen.lean`: ten points in general position contain a convex pentagon
  (`conv5_of_ten`), by convex-hull layers and finite checks.
- `Erdos216G5Lean/Harborth.lean`: Harborth's case analysis, the lower bound, and the theorem.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator. Memory:
the finite check in `Layers342o` peaks at about 33 GB (measured on the build recorded in
`VERIFICATION.md`); the lakefile compiles the proof library with `--threads=1` and
`Elab.async = false`, which only affects compile time and memory, not what is proved.

```sh
lake exe cache get
lake build                                 # under an hour; Layers342o alone takes about 20 minutes
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statement
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«216»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles the proof modules in order inside the formal-conjectures checkout
with this repository's definitions replaced by the upstream file, and checks
`example : type_of% @Erdos216.erdos_216.variants.g5 := @Erdos216.G5C.erdos_216_variants_g5_proof`
and `#print axioms`. It recompiles `Layers342o` (about 33 GB of memory). The cheaper
`python3 scripts/check_defs_text.py fc` checks instead that every declaration in `Defs.lean` and
the statement in `Challenge.lean` occur character for character in the upstream files (the one
difference it allows: upstream's `variable {α : Type*}` is inlined into `Set.Triplewise`).

## Verification output

See `VERIFICATION.md` (axioms: `propext`, `Classical.choice`, `Quot.sound` only).

Two checks were not completed for lack of memory. Comparator's nanoda kernel and Lean's default
kernel accept the solution, but its con-ron leg needs more than about 30 GB of RAM on this proof
and was killed by the OOM daemon on our 39 GB machine, twice, so Comparator's full "Your solution
is okay!" was not obtained here. `check_upstream.py` passed for the first eight modules and was
killed on `Layers342o` (about 31-33 GB); the textual check `check_defs_text.py` passes. Both need
to be re-run on a machine with more memory.

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement between the
formal and informal statements was checked mechanically; the author reviewed the proof repository
and the verification results but did not audit the statements line by line by hand. Jingze Liu is
responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions and statement are from formal-conjectures
(Apache-2.0, The Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
