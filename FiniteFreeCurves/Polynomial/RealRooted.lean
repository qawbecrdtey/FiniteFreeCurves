module

public import FiniteFreeCurves.Vocabulary
public import ToMathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Real-rooted and simple-rooted polynomials

The paper works with "monic real-rooted polynomials of degree `n`". This file develops the two
predicates the whole project uses for the roots of a real polynomial (book, ch. 3):

* `FiniteFree.RealRooted p`: `p` splits over `ℝ`, i.e. it has `natDegree p` real roots counted
  with multiplicity. It is an `abbrev` for `Polynomial.Splits`, so every Mathlib lemma about
  `Splits` applies to it directly and is used as such rather than restated here:
  `Polynomial.splits_iff_card_roots` and `Polynomial.Splits.natDegree_eq_card_roots` for the
  root count, `Polynomial.Splits.mul` and `Polynomial.Splits.prod` for products,
  `Polynomial.Splits.of_dvd` for divisors.
* `FiniteFree.SimpleRooted p`: real-rooted with pairwise distinct roots.

Besides the two predicates the file keeps the handful of facts about them that are needed in
more than one place and are not Mathlib lemmas about `Splits`: the two factors of a real-rooted
product are real-rooted, and a real-rooted polynomial with only simple roots has as many
distinct roots as its degree (`card_roots_toFinset_eq_natDegree`, which the Fujie subproject
also uses), and the converse
(`simpleRooted_of_natDegree_le_card_roots_toFinset`): as many distinct real roots as the degree
forces simple real roots.

`SimpleRooted` is stated with `Multiset.Nodup` of the roots, which is how Mathlib says
"pairwise distinct", but every consumer reads it as "every multiplicity is at most one";
`SimpleRooted.rootMultiplicity_le_one` and `simpleRooted_of_rootMultiplicity_le_one` are the two
directions, through `Polynomial.nodup_roots_iff_rootMultiplicity_le_one` in `ToMathlib/`. They
replace the three-line unfolding through `Multiset.nodup_iff_count_le_one` and
`Polynomial.count_roots` that ten call sites had written out.

The zero polynomial splits vacuously; the project always pairs `RealRooted` with `Monic`, which
excludes it.

The definitions of `RealRooted` and `SimpleRooted` are made in `FiniteFreeCurves/Vocabulary.lean`,
with every other definition that a headline statement of `comparator/` mentions (that module says
why); this file develops them.
-/

open Polynomial

namespace FiniteFree

/-- Every root of a simple-rooted polynomial is simple. -/
theorem SimpleRooted.rootMultiplicity_le_one {p : ℝ[X]} (hp : SimpleRooted p) (x : ℝ) :
    p.rootMultiplicity x ≤ 1 :=
  Polynomial.nodup_roots_iff_rootMultiplicity_le_one.1 hp.nodup x

/-- A real-rooted polynomial all of whose roots are simple is simple-rooted. -/
theorem simpleRooted_of_rootMultiplicity_le_one {p : ℝ[X]} (hr : RealRooted p)
    (h : ∀ x, p.rootMultiplicity x ≤ 1) : SimpleRooted p :=
  ⟨hr, Polynomial.nodup_roots_iff_rootMultiplicity_le_one.2 h⟩

/-- The left factor of a real-rooted product is real-rooted. The hypothesis `q ≠ 0` cannot be
dropped: `p * 0 = 0` splits for every `p`. -/
theorem RealRooted.of_mul_left {p q : ℝ[X]} (h : RealRooted (p * q)) (hq : q ≠ 0) :
    RealRooted p :=
  (splits_mul'.1 h).1.resolve_right hq

/-- The right factor of a real-rooted product is real-rooted. -/
theorem RealRooted.of_mul_right {p q : ℝ[X]} (h : RealRooted (p * q)) (hp : p ≠ 0) :
    RealRooted q :=
  (splits_mul'.1 h).2.resolve_right hp

/-- A real-rooted polynomial with only simple roots has as many distinct roots as its degree. -/
theorem card_roots_toFinset_eq_natDegree {p : ℝ[X]} (hp : RealRooted p)
    (h : ∀ β, p.rootMultiplicity β ≤ 1) : p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup
    (Polynomial.nodup_roots_iff_rootMultiplicity_le_one.2 h), hp.natDegree_eq_card_roots]

/-- A polynomial with at least as many distinct real roots as its degree is simple-rooted:
the distinct roots then exhaust the degree, so there is no room for a non-real or a repeated
root. This is how real-rootedness is proved when the roots are found one at a time (Rolle's
theorem for the heat polynomials, `Score/HermiteRoots.lean`). -/
theorem simpleRooted_of_natDegree_le_card_roots_toFinset {p : ℝ[X]}
    (h : p.natDegree ≤ p.roots.toFinset.card) : SimpleRooted p := by
  have h1 := Multiset.toFinset_card_le p.roots
  have h2 := p.card_roots'
  exact ⟨splits_iff_card_roots.2 (by lia), Multiset.toFinset_card_eq_card_iff_nodup.1 (by lia)⟩

end FiniteFree
