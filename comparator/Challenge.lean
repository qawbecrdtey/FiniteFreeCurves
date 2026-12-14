module

import FiniteFreeCurves
import HeltonVinnikov

/-!
# The comparator challenge: the paper's headline results

This file is the *challenge* half of a [Comparator](https://github.com/leanprover/comparator)
setup (see `comparator/README.md`). It states the results of *When Finite Free Curves Split*
that the repository's `README.md` advertises, each with a `sorry` for a proof, and
`comparator/Solution.lean` states the same theorems again and proves them from the library.
Comparator then checks, without trusting the elaborator that produced the library, that

* every theorem named in a config has *exactly* the same statement here and there,
* every constant its statement mentions is the same declaration in both environments,
* the proofs in `Solution.lean` use no axiom outside the config's `permitted_axioms`, and
* the whole proof term closure is accepted by the Lean kernel, replayed from a text export.

The statements are phrased in the project's own vocabulary (`conv`, `curvePoly`, `defect`, …),
so those *definitions* are trusted input; what is certified is that the library's theorems have
the shape claimed for them and rest on nothing but the permitted axioms. The definitions
themselves are what the book (`papers/`) explains and justifies.

All sixteen statements are certified against `propext`, `Quot.sound` and `Classical.choice`
alone, `Comparator.theorem_1_1_eq_9_symmetric` included — paper eq. (9) with a *real symmetric*
pencil, the one statement here that goes through Hanselka's Theorem 4.1.
-/

-- Every hypothesis below is unused, because every proof is `sorry`: that is what makes
-- this the challenge half.
set_option linter.unusedVariables false

namespace Comparator

/-- **Walsh's theorem** (book, ch. 5): the finite free additive convolution of two
real-rooted polynomials of degree `n` is real-rooted. Proved in `Walsh/`, not assumed. -/
theorem walsh {n : ℕ} {p q : Polynomial ℝ} (hp : FiniteFree.RealRooted p)
    (hq : FiniteFree.RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) :
    FiniteFree.RealRooted (FiniteFree.conv n p q) := sorry

/-- **Fujie's atom theorem**, part (ii) (book, ch. 6): a repeated root of `p ⊞[n] q` comes
from a colliding pair of input roots, whose multiplicities add up as stated. Proved in
`Fujie/`, not assumed. -/
theorem fujie {n : ℕ} {p q : Polynomial ℝ} (hp : FiniteFree.RealRooted p)
    (hq : FiniteFree.RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) {c : ℝ}
    (hc : 2 ≤ Polynomial.rootMultiplicity c (FiniteFree.conv n p q)) :
    ∃ a b, a + b = c ∧ p.IsRoot a ∧ q.IsRoot b ∧
      Polynomial.rootMultiplicity a p + Polynomial.rootMultiplicity b q =
        n + Polynomial.rootMultiplicity c (FiniteFree.conv n p q) := sorry

/-- **The Hermitian Helton–Vinnikov theorem** (book, ch. 10; its proof, ch. 18 and ch. 21): a
monic hyperbolic ternary form of degree `n` is the characteristic polynomial of a Hermitian
complex pencil. Proved in `HeltonVinnikov/`; unlike the real symmetric statement it needs no
class-group divisibility (Hanselka's Theorem 4.1). -/
theorem heltonVinnikovHermitian {n : ℕ} {h : ℝ → ℝ → Polynomial ℝ}
    (hform : FiniteFree.IsMonicTernaryForm n h)
    (hhyp : ∀ y t, FiniteFree.RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      FiniteFree.RepresentsOver ℂ A B h := sorry

/-- **Paper Theorem 1.1, eq. (9)**, Hermitian form: the finite free curve `h_w` is the
characteristic polynomial of a Hermitian pencil. This is the form every consequence of the
determinantal representation actually uses. -/
theorem theorem_1_1_eq_9_hermitian {n : ℕ} (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      FiniteFree.RepresentsOver ℂ A B (FiniteFree.curvePoly α β u v) := sorry

/-- **Paper Theorem 1.1, eq. (9)**, as the paper states it: a *real symmetric* pencil exists.
This is the one statement of this file that goes through Hanselka's Theorem 4.1, the
divisibility of the class group of a curve. -/
theorem theorem_1_1_eq_9_symmetric {n : ℕ} (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧
      FiniteFree.Represents A B (FiniteFree.curvePoly α β u v) := sorry

/-- **Paper Theorem 1.1, eq. (10)**: the matrix defect identity
`‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F`. -/
theorem theorem_1_1_eq_10 {n : ℕ} {α β u v : Fin n → ℝ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β)))
    (hB : B.IsSymm) (hrep : FiniteFree.Represents A B (FiniteFree.curvePoly α β u v))
    (hU : U.transpose * U = 1)
    (hdiag : U.transpose * A * U = Matrix.diagonal (FiniteFree.rootMap α β)) :
    FiniteFree.defect α β u v = FiniteFree.offDiagEnergy U B := sorry

/-- **Paper Theorem 1.1, eq. (34)**: the defect vanishes exactly when the finite free curve
splits into `n` real lines. -/
theorem theorem_1_1_eq_34 {n : ℕ} {α β u v : Fin n → ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β))) :
    FiniteFree.defect α β u v = 0 ↔
      FiniteFree.SplitsIntoLines n (FiniteFree.curvePoly α β u v) := sorry

/-- **Paper Theorem 1.2, eq. (11)**: the classification of the split directions. -/
theorem theorem_1_2_eq_11 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) (u v : Fin n → ℝ) :
    FiniteFree.SplitsIntoLines n (FiniteFree.curvePoly α β u v) ↔
      ∃ a b c : ℝ, u = a • 1 + c • Fintype.balance α ∧
        v = b • 1 + c • Fintype.balance β := sorry

/-- **Paper Theorem 1.2, eq. (12)**: the split locus is three-dimensional. -/
theorem theorem_1_2_eq_12 {n : ℕ} {α : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (β : Fin n → ℝ) : Module.finrank ℝ (FiniteFree.splitLocus α β) = 3 := sorry

/-- **Paper Corollary 1.3, eq. (13)**: on separately centered directions the Jacobian of the
root map has operator norm one, and the singular value one is simple, its eigendirection being
the radial one. -/
theorem corollary_1_3_eq_13 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) {u v : Fin n → ℝ}
    (hw : (u, v) ∈ FiniteFree.separatelyCentered n) :
    ∑ i, FiniteFree.jacobian α β (u, v) i ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 ↔
      ∃ c : ℝ, (u, v) = c • (Fintype.balance α, Fintype.balance β) := sorry

/-- **Paper Corollary 3.2**: the finite free Stam inequality. -/
theorem corollary_3_2 {n : ℕ} (α β : Fin n → ℝ) :
    FiniteFree.invFisher α + FiniteFree.invFisher β ≤
      FiniteFree.invFisher (FiniteFree.rootMap α β) := sorry

/-- **Paper Theorem 1.5**, Stam half: equality in the finite free Stam inequality holds exactly
when both inputs are translated, positively scaled Hermite root vectors. -/
theorem theorem_1_5_stam {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    FiniteFree.invFisher (FiniteFree.rootMap α β) =
        FiniteFree.invFisher α + FiniteFree.invFisher β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧
        FiniteFree.IsHermiteRoots α τa ∧ FiniteFree.IsHermiteRoots β τb := sorry

/-- **Paper Theorem 1.5**, entropy-power half. -/
theorem theorem_1_5_entropyPower {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    FiniteFree.entropyPower (FiniteFree.rootMap α β) =
        FiniteFree.entropyPower α + FiniteFree.entropyPower β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧
        FiniteFree.IsHermiteRoots α τa ∧ FiniteFree.IsHermiteRoots β τb := sorry

/-- **Paper Theorem 1.5**: the two equality cases are the same. -/
theorem theorem_1_5_agree {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    FiniteFree.invFisher (FiniteFree.rootMap α β) =
        FiniteFree.invFisher α + FiniteFree.invFisher β ↔
      FiniteFree.entropyPower (FiniteFree.rootMap α β) =
        FiniteFree.entropyPower α + FiniteFree.entropyPower β := sorry

/-- **Paper Theorem 1.6**: the real singularities of a finite free curve lie in at most one
fiber — in the chart `t = 1`, two repeated output roots occur at the same parameter. -/
theorem theorem_1_6_one_fiber {n : ℕ} {α β u v : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) {y₁ y₂ x₁ x₂ : ℝ}
    (h₁ : 2 ≤ Polynomial.rootMultiplicity x₁ (FiniteFree.curvePoly α β u v y₁ 1))
    (h₂ : 2 ≤ Polynomial.rootMultiplicity x₂ (FiniteFree.curvePoly α β u v y₂ 1)) :
    y₁ = y₂ := sorry

/-- **Paper Theorem 1.6, eq. (16)**: the velocities whose curve carries a real point of
multiplicity at least `r` form the arrangement `Σ_r = ⋃_{|S| = n-r} (L_{α,β} + ℝ^S)`. -/
theorem theorem_1_6_eq_16 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α) {r : ℕ}
    (h2 : 2 ≤ r) (hrn : r ≤ n) :
    FiniteFree.collisionLocus α β r =
      ⋃ S ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).powersetCard (n - r),
        ((FiniteFree.splitLocus α β ⊔ FiniteFree.coordSubspace S :
          Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ))) : Set ((Fin n → ℝ) × (Fin n → ℝ))) := sorry

end Comparator
