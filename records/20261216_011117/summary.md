# Session 2026-12-16 01:11 UTC — Palomar's review: Comparator's scope and Corollary 1.3's docstring

## Prompt

> I got a review from Palomar: […] What do you think about this? How should we fix the issue?

Asked in plan mode. Palomar's AI review of the submitted challenge made two comments:

1. The README says the Comparator setup checks "the results presented above" its verification
   section, but for Corollary 1.3 the config selects only the norm-preserving-direction
   equivalence (the README also presents the operator-norm bound and its radial attainment), and
   for Theorem 1.6 only the one-fiber assertion and the collision arrangement (the README also
   presents the ordinary-singularity and tangent-cone results). The reviewer asked to name the
   selected parts and describe the rest as results of the wider development.
2. The docstring of `Comparator.corollary_1_3_eq_13` describes an operator norm of one and a
   simple singular value one, but the declaration admits `n ≤ 1`, where the separately centered
   space is `0`, the restriction has operator norm `0` and no singular value `1`, while the
   equivalence still holds. The reviewer asked to qualify the interpretation by `n ≥ 2`.

## Assessment

Both comments are right. Checked against the files:

- `README.md` said Comparator is applied "to the results above" and that a run "is the claim that
  none of … Corollary 1.3, … Theorem 1.6 rests on anything else"; `comparator/README.md` said
  the config "names the sixteen results the repository's `README.md` advertises as proved". The
  README's results table and "statements in full" present five declarations the config did not
  hold: `sum_sq_jacobian_le`, `sum_sq_jacobian_balance` (Corollary 1.3),
  `homogeneousComponent_localEq`, `two_le_rootMultiplicity_of_homogeneousComponent`
  (Theorem 1.6), and — not raised by the reviewer — `splitsIntoLines_curvePoly_iff_mem_splitLocus`
  (Theorem 1.2's eq. (12) row). The book's ch. 2 table was already exact (it lists the sixteen by
  name).
- The challenge/solution docstring also claimed "operator norm one", which that theorem does not
  state at all (the bound is `sum_sq_jacobian_le`). The same unqualified wording was in
  `Curve/SingularDirection.lean` (module docstring, `sum_sq_jacobian_balance`,
  `sum_sq_jacobian_eq_iff`) and in README's "statements in full". The book already had the
  `n ≥ 2` qualification (departure box `dep:split-singular`).

**Decision (the user's, AskUserQuestion):** not only reword but extend the challenge to every
declaration of the README's results table, 16 → 21 theorems, and reword so that the README
names exactly what the config checks. The alternatives offered were "Corollary 1.3 + Theorem 1.2
only" (no new definition, 16 → 19) and "reword only" (the reviewer's suggestion).

## Changes

**Vocabulary.** `IsLocalEquation` moved from `FiniteFreeCurves/Geometry/LocalEquation.lean` to
`FiniteFreeCurves/Vocabulary.lean` (new section "The local equation at a point", before the
collision arrangement), since `theorem_1_6_ordinary` mentions it: 28 → 29 definitions. The
vocabulary's imports already cover `MvPolynomial.eval` and `![X, Y]`, so neither the vocabulary
nor the challenge gained an import. The block was re-copied into `comparator/Challenge.lean`.
`LocalEquation.lean`'s module docstring now says the predicate is made in the vocabulary.

**Challenge/Solution: five theorems**, identical statements, each one application:

| `Comparator.` | library |
|---|---|
| `theorem_1_2_mem_splitLocus` | `splitsIntoLines_curvePoly_iff_mem_splitLocus` |
| `corollary_1_3_contraction` | `sum_sq_jacobian_le` (hypotheses `hout`, `∑ i, u i = 0`, as in the library) |
| `corollary_1_3_radial` | `sum_sq_jacobian_balance` |
| `theorem_1_6_ordinary` | `homogeneousComponent_localEq` |
| `theorem_1_6_ordinary_converse` | `two_le_rootMultiplicity_of_homogeneousComponent` |

`corollary_1_3_eq_13`'s docstring rewritten (comment 2): the norm-equality form of eq. (13),
valid in every degree; for `n ≥ 2`, with the two new theorems, operator norm one and a simple
singular value one; for `n ≤ 1`, `𝒱 = 0`, the restriction is the zero map and both sides hold.
The challenge's header now says what it states (the three external theorems and every
declaration of the README's results table), "twenty-one". `comparator.json`: the five names, in
file order (21).

**Library docstrings** (`Curve/SingularDirection.lean`): module docstring,
`sum_sq_jacobian_balance` (the radial direction is nonzero for `n ≥ 2` because a simple output of
degree `≥ 2` cannot come from two constant root vectors), `sum_sq_jacobian_eq_iff` qualified by
`n ≥ 2`; also fixed its pre-existing "in two other files" (one of the two is this file).

**README.md.** The results table gained a "Comparator theorem" column and rows for Corollary
1.3's bound and attainment and for Corollary 3.2 (`stam`), so its declarations are exactly the
config's paper theorems. The verification section names the 21 (the three external theorems and
the table), lists per headline result what the 21 cover, points to `formalization.yaml`'s
`alignment` for what a result leaves out (Theorem 1.6: that the subspaces of (16) are the
components of `Σ_r`, `partial` there — so "covered in full", in a first draft, would have
overclaimed), and calls every other declaration it names a result of the wider development
(`lake check`, no challenge). "Statements in full": Corollary 1.3's `n ≥ 2`/`n ≤ 1` paragraph;
Theorem 1.6's four theorems all checked. Counts 16 → 21, 28 → 29.

**comparator/README.md**: counts; "The config" paragraph names the 21 by result and the rest as
the wider development; the `--paranoid` closure figure (below).

**Book.** Ch. 2 §5.2: counts, five table rows (`thm:split`, `cor:defect-stam`,
`prop:split-radial`, `thm:geometry-ordinary` ×2), `corollary_1_3_eq_13`'s row "the singular value
1 is simple", a sentence that every other theorem is checked by the build and `lake check` but
stated in no challenge, the closure figure; counts in ch. 2 §0, §4.1 (twenty-nine definitions,
`IsLocalEquation` in the list), §4.3, §5. Ch. 16 §1.2: the `IsLocalEquation` excerpt now quotes
`FiniteFreeCurves/Vocabulary.lean`, with a sentence on why it is made there.

**formalization.yaml**: five `main_results` entries (24 in all), "twenty-one" in `automation`
and `review.notes`, and `fidelity` now says which results Comparator checks (every main result
with a `comparator_theorem`) and that the rest are checked by the kernel and `lake check` only.
`alignment` already named all five declarations; Appendix A is unchanged.

**`.claude/`**: `comparator.md` (twenty-one), `library-rules.md` (29), `rules/chapter-status.md`
(29 definitions with `IsLocalEquation`; `LocalEquation.lean` develops it).

## Verification

- `lake build`: 9026 jobs, no warning.
- `python3 tools/check-formalization-yaml.py --lean`: OK (24 main results, 78 alignment entries;
  146 declarations resolved in Lean).
- `COMPARATOR_BWRAP=… lake comparator`: `Your solution is okay!`, exit 0, on the first try — the
  moved `IsLocalEquation` and the five new statements (`MvPolynomial.homogeneousComponent`,
  `MvPolynomial.X 0`, `∏ ℓ` over `Fin (rootMultiplicity …)`) elaborated to the same terms in the
  challenge and in the solution; no `Const does not match`.
- `lake comparator --paranoid`: all six checkers accept (Lean paranoid, `lean4lean` "checked
  91486 declarations", `nanoda`, `con-leche` and `con-ron` "accepted 91485 declarations",
  default kernel), exit 0. The closure grew from 91 297 to 91 486 declarations (`lean4lean`'s
  count, the one quoted); `comparator/README.md` and the book's ch. 2 §5.2 now quote 91 486.
- `make` in `papers/` (596 pages) with every guard; `make check-lean` (1430 declarations, 27
  examples); Appendices A and C unchanged. Pages 51–52 (the Comparator table) and 321–322 (the
  excerpt) rendered and looked at; `theorem_1_6_ordinary_converse` breaks at an underscore in
  its table cell, inside the column.
- `lake shake --keep-public --keep-implied --keep-prefix --add-public`: only the standing
  `Mathlib.Tactic.TypeStar` suggestions (never added); `LocalEquation.lean` still needs its
  `Mathlib.Algebra.MvPolynomial.Funext` (for `IsLocalEquation.unique`).
- `comparator/Challenge.lean`: 435 lines, 25 920 bytes (Palomar: at most 1000 lines and 100 KiB,
  a warning above 300 lines or 32 KiB — the line warning already applied at 366 lines).
- `CLAUDE.md` with its imports: 90 226 characters (budget 100k).

No commits (the user makes them); every change is in the working tree.

## Open `sorry`s

None.
