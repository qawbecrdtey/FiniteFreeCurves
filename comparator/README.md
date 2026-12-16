# Checking this repository with Comparator

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's *trustworthy judge for
Lean proofs*, written for the AIMO competitions: you hand it a **challenge** module, which states
theorems and leaves them `sorry`, and a **solution** module, which states the same theorems and
proves them. It then reports whether the solution really proved the challenge — without trusting
the elaborator, the `.olean` files, or `#print axioms`. Since Lean 4.35.0 it is part of Lake, as
`lake comparator`, and needs nothing beyond the toolchain and
[bubblewrap](https://github.com/containers/bubblewrap).

This directory applies it to the repository's own headline results. It answers, mechanically, the
question an outside reader of an autoformalization project actually has: *are those theorems the
ones the paper states, and is anything smuggled in?*

## What a run certifies

For every theorem named in a config, Comparator checks that

1. the **statement** in `Solution.lean` is character-for-character the type in `Challenge.lean`,
   and that every constant either statement mentions is the *same declaration* in both
   environments — so the solution cannot quietly redefine `defect` or `SplitsIntoLines`;
2. the **whole proof-term closure** of the solution's proof uses no axiom outside the config's
   `permitted_axioms`;
3. that closure is **accepted by the Lean kernel**, replayed from a text export rather than from
   the `.olean` files the build produced.

Point 3 is the one `#print axioms` cannot give: the toolchain's `leanexport` writes the closure
as NDJSON, and the toolchain's `leanchecker` replays it in a separate, sandboxed process that
never maps an `.olean` built from this repository. With `--paranoid` the export is replayed as
well by the five other checkers the toolchain ships: `leanchecker-paranoid`, which is
`leanchecker` itself (the same `LeanChecker.lean`, Lean's own kernel) statically linked against a
hardened allocator, and four independent implementations of the kernel, `lean4lean`, `nanoda`,
`con-leche` and `con-ron`.

## What it does *not* certify here

* **The definitions are trusted input.** The challenge states the theorems in the project's own
  vocabulary — `conv`, `curvePoly`, `defect`, `IsHermiteRoots`, … — which it restates (see
  below), and point 1 checks that each restated definition *is* the library's. So what is
  certified is that the library's theorems have the shape claimed for them, about exactly these
  definitions, and rest only on the permitted axioms, not that `defect` is the right notion. Justifying the definitions is the book's job
  (`papers/`), and its Appendix A maps each of them to the paper.
* **Not a different Lean.** The exporter and the default kernel come from the toolchain that
  compiled the library (the exporter has to: the export format must match the compiler that
  wrote the `.olean` files). Independence from the elaborator comes from the separate process
  and the text export; independence from Lean's own kernel implementation comes from the four
  independent kernels `--paranoid` adds (not from `leanchecker-paranoid`, which is that kernel).

The sandbox, on the other hand, is in force: Lake evaluates the package configuration, builds
and exports inside `bwrap`, with `/` read-only, the home directories hidden, only `.lake`
writable and no network after dependency resolution. Here both modules are files of this
repository, so there is nothing hostile to contain, but the verdict does not depend on that.

## Why the challenge copies `FiniteFreeCurves/Vocabulary.lean`

The challenge must be readable, and judged, without the library: the
[Palomar](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) registry of
Lean proofs admits only Lean core, Mathlib, Tau Ceti and CSLib in a challenge's transitive import
closure ("No other project-specific source may occur in the Challenge's transitive import
closure"). So `Challenge.lean` imports only Mathlib and restates the 29 definitions its
statements mention.

Point 1 then compares each restated definition with the library's **as a term** — Lake's
`Lake/Check/Compare.lean` asks `ConstantInfo ==` for every constant reached from the statements,
bodies of definitions and proofs inside them included. Elaboration puts more into that term than
the text shows, and a restatement that reads the same can elaborate differently:

* **auxiliary proofs** — a proof nested in a definition (the `Nat.AtLeastTwo 2` behind the
  numeral `2 : ℝ`, a `CharZero ℝ`, the fields of a `Submodule`) becomes a theorem
  `<definition>._proof_N`, and Lean reuses one such theorem for every later definition of *the
  same module* that needs the same proof (`mkAuxLemma`'s cache, per module, with no option to
  turn it off). In the library `heatOp` owned `FiniteFree.heatOp._proof_2`; in a single challenge
  file it reused `FiniteFree.defect._proof_1`, and `lake comparator` failed with `Const does not
  match between challenge and target 'FiniteFree.splitLocus'`;
* **instances** — `•` in `conv` elaborated to `Algebra.toSMul` under `import Mathlib` and to
  `SMulZeroClass.toSMul` under the narrower imports of the library module;
* **universe names** — a definition binding `(R : Type*)` after a section `variable {R : Type*}`
  is in `u_2`, the same text without the section variable in `u_1`;
* **private names** — `simp [← h]` creates `_private.<Module>.0.…._simp_N`, whose name contains
  the module, so it differs in any other module;
* **the statements' own instances** — each statement elaborates in its own file's environment.
  `Matrix.IsHermitian` over `ℂ` reaches the normed ring structure of `ℂ` through
  `CommCStarAlgebra.toNormedCommRing` in `Solution.lean` (which imports the library) but through
  `NormedField.toNormedCommRing` in a challenge that does not import
  `Mathlib.Analysis.CStarAlgebra.Classes`, so `heltonVinnikovHermitian` and
  `theorem_1_1_eq_9_hermitian` did not match until it did.

Hence the arrangement (as in Palomar's `anthropics/formal-math/zeta23`, whose challenge copies its
`ChallengeDeps.lean`): every definition a headline statement mentions is made in **one** library
module, `FiniteFreeCurves/Vocabulary.lean`, which imports only Mathlib, and `Challenge.lean`
consists of that module's import lines, its text from `@[expose] public section` on copied
verbatim between the lines `-- BEGIN: …` and `-- END …`, and the theorems. The same text with the
same imports in a module of the same shape elaborates to the same terms, so every definition,
auxiliary proof, instance and universe agrees by construction. Two rules keep it so:

* **Edit a definition in `Vocabulary.lean`, then copy the module into `Challenge.lean`.**
  `python3 tools/check-formalization-yaml.py` fails when the copy is not exact (imports and block,
  whitespace included) or when the vocabulary imports anything but Mathlib.
* **No proof in `Vocabulary.lean` may create a private auxiliary** (`simp [← h]` does;
  `separatelyCentered` closes its scalar case with `rw` for that reason).
* **The vocabulary's imports cover the statements too**: `Mathlib.LinearAlgebra.Matrix.Hermitian`
  and `Mathlib.Analysis.CStarAlgebra.Classes` are there for the challenge's statements alone (its
  docstring says so). A new statement that elaborates to a different instance in the challenge
  than in the solution needs the import that provides the solution's instance, in the vocabulary.

When a run fails on a `Const does not match`, `tools/comparator-mismatches.sh` lists *every*
mismatching constant with its first differing subterm (`lake comparator` stops at the first): it
exports both modules with `leanexport` and walks the same worklist as `compareAt`, in five to ten
minutes.

## The files

| File | |
|---|---|
| `Challenge.lean` | a verbatim copy of `FiniteFreeCurves/Vocabulary.lean` (the definitions; imports Mathlib only), then the statements, each `:= sorry`. The trusted half: this is what the repository claims |
| `Solution.lean` | the same statements, each proved by one application of the library |
| `../comparator.json` | the config, at the repository root where `lake comparator` looks for it: the twenty-one headline results; permits `propext`, `Quot.sound`, `Classical.choice` |
| `bwrap-compat.sh` | a `bwrap` for systems without `/run/user` (see *Running*) |
| `../tools/comparator-mismatches.sh`, `.lean` | every constant on which a run fails, not only the first |

`Challenge.lean` and `Solution.lean` are Lake libraries of this package (`lakefile.toml`), but
deliberately **not** in `defaultTargets`: `Challenge.lean` is `sorry` throughout by design, and a
plain `lake build` should stay free of `sorry` warnings, the package itself having none.
`lake comparator` builds them itself.

## The config

`comparator.json` names twenty-one results: Walsh's theorem, Fujie's atom theorem and the
Hermitian Helton–Vinnikov theorem, and one theorem for each Lean declaration of the results table
of the repository's `README.md`, whose last column gives its name. These are paper Theorem 1.1
(eq. (9) in both its Hermitian and its real symmetric form, (10), (34)), Theorem 1.2 (eq. (11);
the split locus as the set of splitting velocities, and its dimension, eq. (12)), Corollary 1.3
(the contraction bound, its attainment at the radial direction, and the simplicity of the
singular value one, eq. (13)), Corollary 3.2, Theorem 1.5 (both halves and their agreement) and
Theorem 1.6 (the ordinary singularities and their converse, the single fiber, and eq. (16)). Its
permitted axioms are Lean's three standard ones, so a run that succeeds *is* the claim that none
of these rests on anything else. Every other declaration the `README.md` names is a result of the
wider development: `lake check` replays it through the kernel and audits its axioms, but no
challenge states it.

Until G7 of `records/20260922_013530` there was a second configuration,
`config-assumption.json`, holding `theorem_1_1_eq_9_symmetric` alone — paper eq. (9) with a
*real symmetric* pencil, which goes through Hanselka's Theorem 4.1 — and permitting `sorryAx` as
well, because that theorem was the package's single `sorry`; its point was to pin down that the
assumption reached exactly there. G6 of the same record proved the theorem
(`FunctionField.isPicZeroDivisible`, its geometric form: the Jacobian is a divisible group), and
G7 folded the statement into the main config and deleted the second configuration. The invariant
the split enforced still holds in the simpler form: a theorem whose proof reaches `sorryAx`
cannot be added to `comparator.json` without making the run fail, which is the intended behaviour.

## Running

```sh
lake comparator              # the twenty-one headline results
lake comparator --paranoid   # and five more checkers
```

from the repository root, where Lake finds `comparator.json`; about six minutes, and twenty
with `--paranoid`, under which all six checkers accept the closure of the twenty-one proofs (91 486
declarations, as `lean4lean` counts them). A run builds `Challenge` and `Solution` in the sandbox, exports each, compares,
audits the axioms and replays the closure through the kernel(s); `Your solution is okay!` and
exit status 0 mean all three checks passed. Exit status 1 is a rejection (statement mismatch,
forbidden axiom, kernel rejection, failed build) **or a failure inside the run**, `bwrap`
included: one that cannot create its user namespaces or its mounts (the `/run/user` case below)
also ends in 1, so read the message before reading 1 as a verdict. Exit status 2 means the run
could not start: `bwrap` not found, no `lake-manifest.json`, or a bad config. `lake help
comparator` has the rest.

The sandbox covers `/run/user` with a `tmpfs` on top of a read-only `/`, so on a system without
that directory (OpenRC without elogind, for instance) `bwrap` stops with `Can't create file
/run/user: Read-only file system`. There, run

```sh
COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator
```

`bwrap-compat.sh` passes everything to `bwrap` except the `--tmpfs` of a path that does not
exist, which would hide nothing; on a system that has every such path it changes nothing.
