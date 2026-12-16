# The Comparator check (`comparator/`)

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's judge for Lean proofs,
built into Lake since Lean 4.35.0 (`lake comparator`; `lake help comparator`);
`comparator/README.md` is the full description. `comparator/Challenge.lean` states the paper's
headline results with `sorry` proofs; `comparator/Solution.lean` states the same theorems,
character for character, each proved by *one application* of the library. Comparator checks that
the statements match, that every constant they mention is the same declaration in both, that the
proof closure uses only the config's `permitted_axioms`, and that the kernel accepts the closure
replayed from a text export — `leanchecker` in another, sandboxed process that never reads an
`.olean`, which `#print axioms` cannot give; `--paranoid` adds five checkers: four independent
kernels (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) and `leanchecker-paranoid`, which is
`leanchecker` on a hardened allocator, not an independent kernel.

`comparator.json` (at the root) holds the twenty-one headline results and permits only `propext`,
`Quot.sound`, `Classical.choice`. **A theorem whose proof reaches `sorryAx` never goes in
`comparator.json`**: if the package acquires a documented stub again, a statement resting on it gets
a config of its own permitting `sorryAx` (as `config-assumption.json` did until G7 of
`records/20260922_013530`).

Run `lake comparator` from the repository root, in the background (about five minutes); it
builds `Challenge` and `Solution` in a `bwrap` sandbox and passes with `Your solution is okay!`,
exit 0. Exporter and kernels ship with the toolchain. **This machine has no `/run/user`**
(OpenRC), which the sandbox covers, so prefix `COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh`
(it drops the `--tmpfs` of a missing path), here and for `lake check`.

- `Challenge.lean` and `Solution.lean` keep **identical statements**: change the statement in
  `Challenge.lean`, mirror it, and replace each `:= sorry` by the proving application.
- **Palomar** ([policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
  the registry the challenge is submitted to): the challenge is **one file importing only
  Mathlib** (its import closure may hold only core, Mathlib, Tau Ceti, CSLib); ≤ 1000 lines and
  100 KiB (warning above 300 / 32 KiB); every `.lean` file of the repository starts with
  `module`; config keys only `challenge_module`, `solution_module`, `theorem_names`,
  `permitted_axioms` (+ `definition_names`, `enable_nanoda`), axioms the standard three; Lean's
  kernel and `con-ron` (or `con-leche`) must accept (`--paranoid` runs both).
- **The challenge's definitions are a verbatim copy of `FiniteFreeCurves/Vocabulary.lean`**: its
  import lines, and the text from `@[expose] public section` on between `-- BEGIN:` and `-- END`.
  Comparator compares every constant reached as a *term* (`ConstantInfo ==`), and a restatement
  that reads the same elaborates differently in another module: aux proofs `X._proof_N` are
  shared per module (`mkAuxLemma`'s cache), instances depend on the imports (`conv`'s `•`),
  universe names on section variables, and `simp [← h]` makes a private `_simp_N` named after the
  module. So every definition a headline statement mentions lives in `Vocabulary.lean` (a new one
  too); edit it there and re-copy; no proof there creates a private auxiliary; its imports are
  Mathlib only and cover the challenge's statements, *with the solution's instances*: statements
  elaborate in each file's environment (`Matrix.IsHermitian` over `ℂ` needs
  `Mathlib.Analysis.CStarAlgebra.Classes`, else `NormedField.toNormedCommRing` ≠ the solution's
  `CommCStarAlgebra.toNormedCommRing`). `tools/check-formalization-yaml.py` checks
  the copy; `tools/comparator-mismatches.sh` lists *every* mismatching constant (`lake comparator`
  stops at the first), in 5–10 minutes.
- The `sorry`s of `Challenge.lean` are not open `sorry`s of the package and are not listed in
  records. `Challenge`/`Solution` are outside `defaultTargets`.
- When a headline theorem changes shape or a new one enters `README.md`'s table, update both
  files, the config and `formalization.yaml` (`status.main_results` names every config theorem as a
  `comparator_theorem`) in the same session.
- The definitions are trusted input: a run certifies the shape of the theorems and the axioms
  under them, not that the definitions are the paper's (the book's job).
