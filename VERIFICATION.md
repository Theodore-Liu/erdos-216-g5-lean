# Verification output (2026-12-22/23, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree on a 39 GB machine that runs
`earlyoom -m 12` (it SIGTERMs the largest process when less than 12% of memory is available);
formal-conjectures checkout at `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
    17 ./Erdos216G5Lean.lean
    22 ./Solution.lean
    28 ./Erdos216G5Lean/FCApi.lean
    47 ./Erdos216G5Lean/Oracle5.lean
    66 ./Erdos216G5Lean/Conv5Base.lean
    99 ./Erdos216G5Lean/Defs.lean
   113 ./Challenge.lean
   185 ./Erdos216G5Lean/Layers332.lean
   210 ./Erdos216G5Lean/Layers332R.lean
   264 ./Erdos216G5Lean/SignVectors9.lean
   270 ./Erdos216G5Lean/SignVectors8.lean
   300 ./Erdos216G5Lean/Layers342o.lean
   338 ./Erdos216G5Lean/Layers342oR.lean
   706 ./Erdos216G5Lean/Basic.lean
   754 ./Erdos216G5Lean/HullCases.lean
   872 ./Erdos216G5Lean/Layers431.lean
  1944 ./Erdos216G5Lean/Conv5OfTen.lean
  5149 ./Erdos216G5Lean/Harborth.lean
 11384 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema (python3 jsonschema)
schema errors: 0
$ lake build        (proof library with --threads=1, Elab.async=false, as in lakefile.toml)
warning: Challenge.lean:110:8: declaration uses `sorry`
Built Erdos216G5Lean.Defs (5.6s) ... Basic (10s), Conv5Base (2.9s), SignVectors8 (8.6s),
  Oracle5 (6.4s), SignVectors9 (12s), HullCases (37s), Layers332 (189s), Layers332R (6.0s),
  Layers431 (243s), Layers342o (875s), Layers342oR (6.8s), Conv5OfTen (32s), FCApi (2.5s),
  Harborth (134s), Solution (3.7s)
Build completed successfully (18288 jobs).
peak lean RSS during the build: 32812 MiB (Layers342o)
$ lake env lean <file with #print axioms>
'Erdos216.G5C.erdos_216_variants_g5_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos216.erdos_216.variants.g5' depends on axioms: [propext, Classical.choice, Quot.sound]
$ ./scripts/verify-comparator.sh          (run 1, con-ron with its default workers)
Exporting #[..., Erdos216.erdos_216.variants.g5, ...] from Solution
Running con-ron kernel on solution
con-ron kernel rejected the solution      <- earlyoom SIGTERMed con-ron at VmRSS 29429 MiB
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
exit 1
$ CONRON_JOBS=1 ./scripts/verify-comparator.sh   (run 2, nothing else of ours running)
Running con-ron kernel on solution
con-ron kernel rejected the solution      <- earlyoom SIGTERMed con-ron at VmRSS 29527 MiB
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
exit 1   (47m37s; peak RSS sampled every 5 s: leanexport 6725 MiB, con-ron 29414 MiB at the
          kill, nanoda_bin 19318 MiB, leanchecker 29805 MiB)
$ python3 scripts/check_defs_text.py <formal-conjectures>
OK   protected def Triplewise {α : Type*} (s : Set α) ...  (upstream's `variable {α : Type*}` inlined)
OK   scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
OK   noncomputable instance Module.orientedEuclideanSpaceFinTwo ...
OK   instance fact_finrank_euclideanSpace_fin_two ...
OK   def NonTrilinear (A : Set P) : Prop :=
OK   def ConvexIndep (S : Set ℝ²) : Prop :=
OK   def HasEmptyConvexNGon (n : ℕ) (P : Set ℝ²) : Prop :=
OK   def cardSet (k : ℕ) := ...
OK   noncomputable def g (k : ℕ) : ℕ :=
OK   theorem erdos_216.variants.g5 : (cardSet 5).Nonempty ∧ g 5 = 10 := by
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: 10 declarations compared, 0 differ
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos216G5Lean/Basic.lean: rc=0
PASS Erdos216G5Lean/Conv5Base.lean: rc=0
PASS Erdos216G5Lean/SignVectors8.lean: rc=0
PASS Erdos216G5Lean/SignVectors9.lean: rc=0
PASS Erdos216G5Lean/Oracle5.lean: rc=0
PASS Erdos216G5Lean/HullCases.lean: rc=0
PASS Erdos216G5Lean/Layers332.lean: rc=0
PASS Erdos216G5Lean/Layers332R.lean: rc=0
FAIL Erdos216G5Lean/Layers342o.lean: rc=-15   <- earlyoom SIGTERMed lean at VmRSS 31371 MiB
UPSTREAM CHECK FAIL
```

## What this does and does not establish

- The package builds; `Solution.lean` proves `Erdos216.erdos_216.variants.g5` with the statement
  of `Challenge.lean`, and `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
- Comparator: the nanoda kernel and Lean's default kernel both accept the solution. The con-ron
  leg did not complete on this machine: con-ron grows to about 30 GB on this proof (with its
  default workers and with `--jobs=1`) and the OOM daemon killed it both times, which Comparator
  reports as "rejected". It is a resource limit, not a logical rejection; Comparator's full
  "Your solution is okay!" was therefore not obtained here and must be re-run on a machine with
  more memory (or without an OOM daemon at 12%).
- Statement match with formal-conjectures: the textual check passes for every definition and
  the statement. The `type_of%` check (`check_upstream.py`) passed for the first eight modules
  and was killed by the OOM daemon on `Layers342o` (about 31-33 GB); it, too, needs a larger
  machine to complete.
