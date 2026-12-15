# Session 2026-12-15 10:40 UTC — `lake comparator` fails on the Mathlib-only challenge; the vocabulary module

## Prompt

> I couldn't successfully run `lake comparator` here. Could you please take a look at why things
> are not working properly?

Asked in plan mode. The working tree held the user's uncommitted rewrite of the comparator pair
(on top of `bb25046` "Fixed Challenge.lean."): `comparator/Challenge.lean` no longer imported the
library but restated its 28 definitions itself under `public import Mathlib`, with the `⊞[n]`
notation replaced by `conv n p q`; `comparator/Solution.lean` imported `FiniteFreeCurves` only.
Asked why (AskUserQuestion), the user answered that **Palomar** (the Lean proof registry the
challenge is submitted to) did not accept the previous challenge, which imported the library,
and asked for a fix Palomar would accept.

## Diagnosis

Both halves built. `lake comparator` then failed with
`error: Const does not match between challenge and target 'FiniteFree.splitLocus'`, exit 1. The
failure was reproduced read-only: both modules exported with `lake env leanexport <Module> --
<theorems> <primitives>` (challenge 100 MB in 31 s, solution 911 MB in 40 s) and the comparison
rerun with `lake comparator --challenge-from-export=… --solution-from-export=…`.

How Comparator compares (toolchain `src/lake/Lake/Check/Compare.lean`, `compareAt`): a worklist
from the constants of every statement (plus the kernel's primitives); for every non-target
constant it demands `challengeConst == solutionConst`, the derived `BEq` of `ConstantInfo` —
name, universe parameters, type, **value** (theorem values too), hints, safety, `all` — and
follows type, value, constructors and recursor rules. `Expr ==` is `Expr.eqv`, which ignores
binder names and binder annotations. `definition_names` would compare only the types of named
definitions (rejected: it would no longer certify that the challenge's definitions are the
library's).

A scratch program walking the same worklist but collecting every mismatch (21 599 constants)
found **6 mismatches with 4 causes**; every statement itself matched:

| Constant | Challenge | Library |
|---|---|---|
| `splitLocus` | uses `FiniteFree.defect._proof_2` (`CharZero ℝ`) | `splitLocus._proof_1` |
| `entropyPower` | uses `defect._proof_1` (`(1+1).AtLeastTwo`) | `entropyPower._proof_1` |
| `heatOp` | uses `defect._proof_1` | `heatOp._proof_2` |
| `conv` | `•` is `Algebra.toSMul` | `SMulZeroClass.toSMul (AddMonoidAlgebra.smulZeroClass …)` |
| `separatelyCentered._proof_4` | `_private.Challenge.0.….separatelyCentered._simp_3` | `_private.FiniteFreeCurves.Score.Transport.0.…._simp_3` |
| `RepresentsOver` | universe `u_1` | `u_2` |

1. **Auxiliary proofs are shared per module.** `abstractNestedProofs` (Lean/Meta/
   AbstractNestedProofs.lean) turns every non-atomic proof inside a definition body — Prop-class
   instance arguments such as `Nat.AtLeastTwo (1 + 1)` for the numeral `2 : ℝ` included — into a
   theorem `<decl>._proof_N` through `mkAuxLemma` (Lean/Meta/Tactic/AuxLemma.lean), which
   **caches by type in `auxLemmasExt`, per module** (the cache is not stored in `.olean`s). A
   later definition of the same module needing the same proof reuses the earlier one; no option
   disables this (`cacheProofs := false` exists only for well-founded recursion). In the library
   `defect`, `heatOp`, `entropyPower`, `splitLocus` live in four modules and each owns its proof;
   in one challenge file the last three reuse `defect`'s. **No single file can reproduce the
   library's terms while the library makes these definitions in several modules.**
2. **Instances depend on the imports.** Under `import Mathlib` the `•` of `conv` resolves to
   `Algebra.toSMul`; under `Convolution/Def.lean`'s narrower imports to `SMulZeroClass.toSMul`.
3. **Universe names depend on section variables.** `Curve/TernaryForm.lean` declared `variable
   {R : Type*}` and then bound `(R : Type*)` again in `RepresentsOver`, so the definition's
   universe was `u_2` (seen with `run_cmd` printing `levelParams`; `#check` displays `u_1`
   misleadingly).
4. **`simp [← h]` makes a private auxiliary** `_private.<Module>.0.<decl>._simp_N`, whose name
   contains the module name.

**Palomar's rules** (PalomarPolicy `CONTRIBUTING.md`,
https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md; template
https://github.com/PalomarRegistry/PalomarTemplate): §2.4, the challenge's transitive import
closure may contain only Lean core, Mathlib, Tau Ceti and CSLib — "No other project-specific
source may occur in the Challenge's transitive import closure"; prefer Mathlib-only imports and
theorem statements to new definitions; every definition with a precise docstring; "keep
`Challenge.lean` ordinary and readable"; every `.lean` file starts with `module` (the template's
`scripts/check-lean-sources.py`; only `lakefile.lean` exempt), ≤ 10 000 lines; the challenge ≤
1000 lines and 100 KiB (warning above 300 lines / 32 KiB); `comparator.json` keys
`challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms` (+ optional
`definition_names`, `enable_nanoda`), the three standard axioms only; Lean's kernel plus `con-ron`
(or `con-leche`) must accept; editorial review by an LLM. So the challenge must be **one file
importing only Mathlib**: splitting it into mirror modules (this session's first plan) is
forbidden.

**The fix**, the pattern of `anthropics/formal-math/zeta23`
(https://github.com/anthropics/formal-math/tree/main/zeta23), whose challenge copies its
`ChallengeDeps.lean` "character-for-character" and imports only Mathlib: the library makes all
the definitions in **one** module, and the challenge copies it verbatim, imports included. The
same text, with the same imports, in a module of the same shape elaborates deterministically to
the same terms, so causes 1–3 disappear by construction; cause 4 needs only no private
auxiliaries in the copied text. Rejected: co-locating only the four colliding definitions and
pinning `conv`'s instance (arbitrary, and it relies on 24 other definitions elaborating alike
under different imports by coincidence); resetting the aux-lemma cache by metaprogramming (not an
"ordinary and readable" challenge).

## What changed

**A fifth cause, found while verifying.** With the definitions identical, the mismatch tool still
reported two **statements** differing: `Comparator.heltonVinnikovHermitian` and
`theorem_1_1_eq_9_hermitian`. Statements elaborate in each file's own environment, and
`Matrix.IsHermitian` over `ℂ` reaches the normed ring structure of `ℂ` through
`CommCStarAlgebra.toNormedCommRing` (`instCommCStarAlgebraComplex`,
`Mathlib/Analysis/CStarAlgebra/Classes.lean`) in `Solution.lean`, which imports the library, but
through `NormedField.toNormedCommRing` in a challenge without that import (under `import Mathlib`
the two agreed, which is why the old mismatch list had no statement in it). The vocabulary, and so
the challenge, imports `Mathlib.Analysis.CStarAlgebra.Classes` for that reason, and
`Mathlib.LinearAlgebra.Matrix.Hermitian` because the first `lake build Challenge` failed on
`Matrix.IsHermitian` (`Function.IsHermitian` "not in the environment") with only the
definitions' five imports.

**Lean.**
- New `FiniteFreeCurves/Vocabulary.lean`: the 28 definitions (not 29 as the plan said — a
  miscount), docstrings verbatim from the library, binders explicit (`{n : ℕ}`, `{K : Type*}
  [Field K]`, …: no section variables, so `RepresentsOver` is in `u_1`), `conv n p q` for `⊞[n]`
  in `curvePoly` and `rootMap`, grouped by subject under `/-! ### … -/` headers (polynomials,
  convolution, score, heat operator, root map, ternary forms, curve, Hermite roots, arrangement;
  the challenge's order interleaved `Represents`/`RepresentsOver` and `RealRooted`/`SimpleRooted`,
  which the book's excerpts quote together). `separatelyCentered.smul_mem'` is `change ∑ i, c * u i
  = 0 ∧ ∑ i, c * v i = 0; rw [← Finset.mul_sum, ← Finset.mul_sum, hu, hv, mul_zero, and_self]`
  (no private `_simp_N`). Imports: seven Mathlib modules, `lake shake`'s answer for the
  definitions (`Polynomial.Splits`, `Calculus.FDeriv.Defs`, `SpecialFunctions.Pow.Real`,
  `Matrix.Charpoly.Basic`, `MvPolynomial.Homogeneous`) plus the two for the statements; the
  module docstring says why it exists, the two editing rules, and why each statement-only import
  is there.
- The 15 modules lost their definitions (none had an attribute) and kept their lemmas;
  `Polynomial/RealRooted.lean` and `Convolution/Def.lean` import the vocabulary (RealRooted's
  `Mathlib.Algebra.Polynomial.Splits`, `Mathlib.Basic.Real.Basic` dropped as implied); each
  docstring ends with a paragraph naming the definitions and pointing to the vocabulary;
  `RealRooted.lean`/`TernaryForm.lean` say "develops", not "fixes", the predicates, and
  TernaryForm no longer claims to import nothing about the convolution (it reaches `conv`'s
  definition through the vocabulary; no convolution theory). `Curve/Defect.lean` lost its empty
  `### The defect` header. `HeltonVinnikov/Statement.lean`'s docstring says where `Represents` is
  made. `FiniteFreeCurves.lean` imports the vocabulary first.
- `lake shake` then reported 15 imports as removable that the vocabulary's public Mathlib imports
  now bring (`--keep-public --keep-implied --keep-prefix --add-public`, which must report nothing
  but `TypeStar`, listed the 10 private ones among them): removed `Tactic.LinearCombination` (`RootVector`, `Moments`, `Symbol`,
  `Score/Hermite`), `Tactic.FieldSimp` (`Convolution/Def`, `Covariance`, `Derivative`, `Symbol`,
  `Score/Hermite`), `Polynomial.Eval.SMul`, `Polynomial.Degree.Lemmas`, `Polynomial.Derivative`,
  `LinearAlgebra.BilinearMap` (`Convolution/Def`, which now imports only the vocabulary),
  `GroupTheory.Perm.Fin` (`Permutation`), `SpecialFunctions.Pow.Real` (`Score/Information`).
  Accounting: the `--keep-public` report had 62 removals against the 47 of
  `records/20261209_010420`; 39 are `ToMathlib/`, so the old 47 had 8 in the main library
  (`RootMap`, `Transport` ×2, `Defect`, `Tangent/Convolution`, `Branches`, `EntropyCriterion`,
  `Score/Hermite`'s `Hermite.Basic`), and the other 15 were these.
- `comparator/Challenge.lean`: the vocabulary's import lines; the module docstring (rewritten:
  why the file restates the definitions and that Comparator checks them); `-- BEGIN: …` (two
  comment lines), the vocabulary from `@[expose] public section` to `end FiniteFree` verbatim,
  `-- END …`; then `set_option linter.unusedVariables false` (back, with its comment) and the 16
  theorems, unchanged. 364 lines, 21 KB (Palomar: ≤ 1000 lines / 100 KiB; warns above 300 lines).
  `comparator/Solution.lean`: the user's working-tree version, untouched.

**Tools.**
- `tools/check-formalization-yaml.py` gains `check_challenge_copy`: the import lines equal the
  vocabulary's, all `Mathlib.*`; one `-- BEGIN:` and one `-- END` line; the lines between (after
  the `BEGIN` comment) equal the vocabulary from its `@[expose] public section` line on, whitespace
  included; a failure names the first differing line of each file. Tested by the first, broken
  copy (my script had taken the first *occurrence* of `@[expose] public section`, inside the
  vocabulary's docstring): "line 39 is not the copy of line 42".
- `tools/comparator-mismatches.lean` (with a `module` header, as Palomar wants of every `.lean`
  file) and `tools/comparator-mismatches.sh`: the scratch diagnostic made permanent. The script
  reads `comparator.json`, builds both modules, exports the theorems' closure with `lake env
  leanexport`, and runs the program, which walks `compareAt`'s worklist and prints every
  mismatching constant with its first differing subterm and every constant on one side only.
  Run on the old exports it found the six mismatches above (6 min 53 s interpreted). Two traps:
  under the module system `import LeanExport.Parse` gives "Could not find native implementation of
  external declaration 'LeanExport.parseStream'" in `lean --run` (the interpreter needs the code,
  and `LeanExport` is not in the toolchain's shared library): `import all LeanExport.Parse` works
  (`public meta import` also does). And a first version also reported binder-annotation
  differences: it flagged untouched Mathlib lemmas (`subset_refl`, `mem_upperBounds`, 13 in all),
  so the annotations in an export are not reliable, and the feature was removed.

**`formalization.yaml`.** Alignment entries naming moved definitions list
`FiniteFreeCurves/Vocabulary.lean` among their modules (eqs. (1)–(2), (5)/(26)–(27), (7)/(28),
(20), (22), (24)–(25), Theorem 1.2); `scope` and `review.notes` say the challenge copies the
vocabulary and imports only Mathlib. Appendix A regenerated (no change).

**Book.** Ch. 2 §2.4.1: 60 modules, the `RealRooted.lean` header excerpt, a paragraph *The
vocabulary module* (what it holds, the exception to one concept per file, the Comparator reason,
its seven imports); §2.4.3: what the subprojects import; §2.5.2: the challenge imports only
Mathlib and restates the 28 definitions, a paragraph *Why the challenge copies a module*
(elaboration, auxiliary proofs shared per module, instances, the copy, the checker, the mismatch
script), and "what Comparator does not check" now says the definitions are restated in the
challenge; §2.5.3: the checker's copy check. A forked agent re-pointed the 33 excerpts of the 28
definitions (42 files), split the five that mixed a moved definition with a declaration that
stayed (ch. 7 §2.2 `entropy`, ch. 9 §3.1, ch. 10 §1.4 and §3.3, ch. 12 §2.1; the `⊞[n]` notation
line of ch. 2 §2.3 and ch. 4 §1.1 is its own `Convolution/Def.lean` excerpt), rewrote the
`rootPoly` explanation of ch. 2 §1.1 (no `variable` lines to show any more; `ssec:lean-names`
explains `variable` through `Curve/Pencil.lean` and needed nothing) and the "defined in" prose of
the chapter overviews, and regenerated Appendix C (one new row).

**Docs.** `comparator/README.md` (a section on why the challenge copies the vocabulary: Palomar's
rule, the five causes, the zeta23 pattern, the rules, the mismatch script; files table),
`README.md` (Comparator section, layout: 60 modules, tools), `.claude/comparator.md` (Palomar's
constraints; the copy rule), `.claude/library-rules.md` (the vocabulary exception to one concept
per file), `.claude/repository-layout.md` (the definitions the interfaces use are made in the
vocabulary), `.claude/rules/chapter-status.md` (where the 28 definitions are made).

## Verification

- `lake build`: green after each of the four rebuilds this session needed (the move; the reorder
  and docstrings; `Matrix.Hermitian`; `CStarAlgebra.Classes` and the 15 import removals), **no
  warning, no error, no `sorry`**; the first build after the move broke nothing downstream (the
  definitions elaborate to terms the library's proofs accept, binder infos included).
- `tools/comparator-mismatches.sh`: **0 mismatches, 21 594 constants checked** (before the
  `CStarAlgebra.Classes` import: the two Hermitian statements and their two one-sided constants).
- `COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator`: **`Your solution is
  okay!`**, exit 0, 7 min 8 s.
- With `--paranoid`: **all six checkers accept** (`leanchecker-paranoid`, `lean4lean` checking
  **91 297** declarations, `nanoda`, `con-leche --verified` and `con-ron --verified` 91 296 each,
  then the default kernel), `Your solution is okay!`, exit 0, 24 min 36 s. The book (§2.5.2) and
  `comparator/README.md` said 91 242, the v4.35.0 figure (`records/20261209_010420` measured
  91 292 at v4.36.0 but left the text); both now say 91 297. The README's running times say "about six" and "twenty" minutes (it said
  five and fifteen; the unloaded runs of `records/20261209_010420` took 6:13 and 18:49 — this
  session's 7:08 and 24:36 ran beside `lake shake` and the book build).
- `python3 tools/check-formalization-yaml.py --lean`: OK (19 main results, 78 alignment entries,
  144 declarations resolved), copy check included.
- `lake shake --keep-public --keep-implied --keep-prefix --add-public`: only the 87 `TypeStar`
  lines; `lake shake --keep-public`: the same 47 removals as `records/20261209_010420` (39 in
  `ToMathlib/`, 8 in the main library).
- Palomar's mechanical rules: all 261 `.lean` files of the repository (tracked and new) start with
  `module`; the largest has 701 lines; the challenge imports seven `Mathlib.*` modules and nothing
  else, 364 lines, 21 KB; `comparator.json` unchanged (allowed keys only, the three axioms).
- Book: `make` passes every guard (595 pages); `make check-lean`: 420 files, 1430 declarations
  resolve, 27 examples compile. Pages 46 (§2.4.1, *The vocabulary module*) and 52 (§2.5.2, *Why
  the challenge copies a module*) rendered and read; the agent rendered 25, 85, 154, 193.
- CLAUDE.md budget 90.2k (< 100k); `.claude/comparator.md` 4.5k, `chapter-status.md` 14.2k
  (< 15k).
- Nothing committed.

## Notes for later sessions

- Palomar builds the challenge itself; whether its build applies this package's `leanOptions`
  (`maxSynthPendingDepth = 3` changes instance search) was not checked. If Palomar reports a
  mismatch that `lake comparator` here does not, that is the first suspect.
- A new headline statement: put every definition it mentions in `Vocabulary.lean`, re-copy, and
  run `tools/comparator-mismatches.sh` — a statement can also differ by an instance the
  challenge's environment lacks (as `Matrix.IsHermitian` over `ℂ` did).

**Mathlib/Lean names.** `Lake/Check/Compare.lean` (`compareAt`, `runForUsedConsts`),
`Lean.Meta.mkAuxLemma` (`auxLemmasExt`, per module), `abstractNestedProofs`, `LeanExport.Parse`
(`parseStream`, `ExportedEnv.constMap`; `import all` for `lean --run`), `lake env leanexport
<Module> -- <names>`, `lake comparator --challenge-from-export/--solution-from-export`;
`instCommCStarAlgebraComplex` (`Mathlib/Analysis/CStarAlgebra/Classes.lean`),
`CommCStarAlgebra.toNormedCommRing`, `NormedField.toNormedCommRing`.
