# Repository layout: one main library, three subprojects, and `ToMathlib/`

```
ToMathlib.lean, ToMathlib/                 general lemmas destined for Mathlib (imports Mathlib only)
FiniteFreeCurves.lean, FiniteFreeCurves/   the paper itself (Sections 2–8)
Walsh/                                     Walsh's theorem: ⊞_n preserves real-rootedness
Fujie/                                     Fujie's atom theorem: multiplicities of repeated output roots
HeltonVinnikov/                            Helton–Vinnikov (Lax conjecture in three variables)
comparator/                                the Comparator check (`.claude/comparator.md`)
comparator.json                            its config, at the root where `lake comparator` looks
papers/                                    the book
records/                                   session summaries
tools/                                     the checker of `formalization.yaml` and its vendored schema
formalization.yaml                         the project's self-report (`.claude/formalization-yaml.md`)
LICENSE                                    Apache-2.0
```

All five libraries are `[[lean_lib]]`s in `defaultTargets` (roots `FiniteFreeCurves.lean`,
`ToMathlib.lean`, `Walsh.lean`, `Fujie.lean`, `HeltonVinnikov.lean`); `Challenge`/`Solution`
(comparator) are libraries deliberately outside `defaultTargets`.

**The three external theorems are subprojects** (the user's decision): each a top-level
directory, its own library, its own chapters in the book (Walsh ch. 5, Fujie ch. 6,
Helton–Vinnikov Part VII, ch. 18–24). **All three are proved and the package has no `sorry`** —
Walsh in `records/20260914_055709`, Fujie in `records/20260914_150828`, Helton–Vinnikov from Hanselka's
theorem in `records/20260917_160239`, whose last input (Hanselka's Theorem 4.1) was proved in G6
of `records/20260922_013530`. The rules, which still bind:

- **One interface statement per subproject**, in `Walsh/Statement.lean`, `Fujie/Statement.lean`,
  `HeltonVinnikov/Statement.lean`, in namespace `FiniteFree` (internal lemmas in `Walsh`,
  `Fujie`, `HeltonVinnikov`). While unproved it is a documented `sorry` stub
  (`sorry -- the Fujie subproject; see the book, the chapter on Fujie's theorem`). No second copy
  of an interface statement anywhere, no ad-hoc `axiom`s. A subproject may state a *different*,
  proved theorem (`HeltonVinnikov/HermitianStatement.lean`, `heltonVinnikovHermitian`) and hold
  internal documented stubs for planned milestones.
- **Exactly one consumer file** of `FiniteFreeCurves/` imports each `Statement.lean` and restates
  it in the library's forms; everything else uses the restatements. Mechanical invariant: no other
  module of `FiniteFreeCurves/` imports a subproject's `Statement.lean`. Consumers:
  `Convolution/RealRooted.lean` (Walsh: `realRooted_rootPoly_conv`, `rootPoly_sortedRoots_conv`,
  `exists_rootPoly_conv`), `Convolution/Atoms.lean` (Fujie: `SimpleRooted.conv_of_left/right`,
  `exists_collision_blocks_of_not_nodup` — it does not restate `RealRooted.conv` or
  `exists_atom_of_two_le_rootMultiplicity_conv`, already in library vocabulary and used directly
  through the `public import`), `Curve/Defect.lean` (Helton–Vinnikov: `exists_symm_pencil` in
  terms of `Represents`; it imports both `HeltonVinnikov.Statement` and
  `HeltonVinnikov.HermitianStatement`, still one consumer file). Finishing a subproject must
  discharge the assumption without touching consumers; a session that changes a statement
  records it and mirrors it in the book.
- **Import direction.** Statements are phrased in the main library's foundational definitions
  (`RealRooted`, `SimpleRooted`, `⊞[n]`, `IsMonicTernaryForm`, `Represents`, all made in
  `Vocabulary.lean`), so a subproject may import foundational modules (`Polynomial/…`,
  `Convolution/Def`, `Curve/TernaryForm`, which import it) and downstream modules import the
  statement. Keep the
  graph acyclic; put a definition in the lowest layer that needs it. Subprojects import each
  other's `Statement.lean` in one direction only: `Fujie/` imports `Walsh.Statement`.
- **In the book**: `sec:lean-layout` (ch. 2) describes the libraries and the interfaces, the
  chapters of each subproject explain its interface file, and Appendix C (generated) lists every
  module.
