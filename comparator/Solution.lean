module

public import FiniteFreeCurves

/-!
# The comparator solution: the paper's headline results, proved

This file is the *solution* half of the [Comparator](https://github.com/leanprover/comparator)
setup described in `comparator/README.md`. Every theorem restates, character for character, the
statement `comparator/Challenge.lean` gives it, and proves it by applying the library.

Nothing here is new mathematics: each proof is a single application. The point is that
Comparator, which trusts neither this file nor the library that produced it, can check the
statements against the challenge, walk the whole proof term closure for axioms, and replay it
through the Lean kernel from a text export.
-/

@[expose] public section

namespace Comparator

/-- **Walsh's theorem** (book, ch. 5): the finite free additive convolution of two
real-rooted polynomials of degree `n` is real-rooted. Proved in `Walsh/`, not assumed. -/
theorem walsh {n : ℕ} {p q : Polynomial ℝ} (hp : FiniteFree.RealRooted p)
    (hq : FiniteFree.RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) :
    FiniteFree.RealRooted (FiniteFree.conv n p q) :=
  FiniteFree.RealRooted.conv hp hq hpn hqn

/-- **Fujie's atom theorem**, part (ii) (book, ch. 6): a repeated root of `p ⊞[n] q` comes
from a colliding pair of input roots, whose multiplicities add up as stated. Proved in
`Fujie/`, not assumed. -/
theorem fujie {n : ℕ} {p q : Polynomial ℝ} (hp : FiniteFree.RealRooted p)
    (hq : FiniteFree.RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) {c : ℝ}
    (hc : 2 ≤ Polynomial.rootMultiplicity c (FiniteFree.conv n p q)) :
    ∃ a b, a + b = c ∧ p.IsRoot a ∧ q.IsRoot b ∧
      Polynomial.rootMultiplicity a p + Polynomial.rootMultiplicity b q =
        n + Polynomial.rootMultiplicity c (FiniteFree.conv n p q) :=
  FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv hp hq hpn hqn hc

/-- **The Hermitian Helton–Vinnikov theorem** (book, ch. 10; its proof, ch. 18 and ch. 21): a
monic hyperbolic ternary form of degree `n` is the characteristic polynomial of a Hermitian
complex pencil. Proved in `HeltonVinnikov/`; unlike the real symmetric statement it needs no
class-group divisibility (Hanselka's Theorem 4.1). -/
theorem heltonVinnikovHermitian {n : ℕ} {h : ℝ → ℝ → Polynomial ℝ}
    (hform : FiniteFree.IsMonicTernaryForm n h)
    (hhyp : ∀ y t, FiniteFree.RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      FiniteFree.RepresentsOver ℂ A B h :=
  FiniteFree.heltonVinnikovHermitian hform hhyp

/-- **Paper Theorem 1.1, eq. (9)**, Hermitian form: the finite free curve `h_w` is the
characteristic polynomial of a Hermitian pencil. This is the form every consequence of the
determinantal representation actually uses. -/
theorem theorem_1_1_eq_9_hermitian {n : ℕ} (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      FiniteFree.RepresentsOver ℂ A B (FiniteFree.curvePoly α β u v) :=
  FiniteFree.exists_herm_pencil α β u v

/-- **Paper Theorem 1.1, eq. (9)**, as the paper states it: a *real symmetric* pencil exists.
This is the one statement of this file that goes through Hanselka's Theorem 4.1, the
divisibility of the class group of a curve. -/
theorem theorem_1_1_eq_9_symmetric {n : ℕ} (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧
      FiniteFree.Represents A B (FiniteFree.curvePoly α β u v) :=
  FiniteFree.exists_symm_pencil α β u v

/-- **Paper Theorem 1.1, eq. (10)**: the matrix defect identity
`‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F`. -/
theorem theorem_1_1_eq_10 {n : ℕ} {α β u v : Fin n → ℝ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β)))
    (hB : B.IsSymm) (hrep : FiniteFree.Represents A B (FiniteFree.curvePoly α β u v))
    (hU : U.transpose * U = 1)
    (hdiag : U.transpose * A * U = Matrix.diagonal (FiniteFree.rootMap α β)) :
    FiniteFree.defect α β u v = FiniteFree.offDiagEnergy U B :=
  FiniteFree.defect_eq_offDiagEnergy hout hB hrep hU hdiag

/-- **Paper Theorem 1.1, eq. (34)**: the defect vanishes exactly when the finite free curve
splits into `n` real lines. -/
theorem theorem_1_1_eq_34 {n : ℕ} {α β u v : Fin n → ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β))) :
    FiniteFree.defect α β u v = 0 ↔
      FiniteFree.SplitsIntoLines n (FiniteFree.curvePoly α β u v) :=
  FiniteFree.defect_eq_zero_iff hout

/-- **Paper Theorem 1.2, eq. (11)**: the classification of the split directions. -/
theorem theorem_1_2_eq_11 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) (u v : Fin n → ℝ) :
    FiniteFree.SplitsIntoLines n (FiniteFree.curvePoly α β u v) ↔
      ∃ a b c : ℝ, u = a • 1 + c • Fintype.balance α ∧
        v = b • 1 + c • Fintype.balance β :=
  FiniteFree.splitsIntoLines_curvePoly_iff hα hβ u v

/-- **Paper Theorem 1.2, eq. (12)**: the split locus is three-dimensional. -/
theorem theorem_1_2_eq_12 {n : ℕ} {α : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (β : Fin n → ℝ) : Module.finrank ℝ (FiniteFree.splitLocus α β) = 3 :=
  FiniteFree.finrank_splitLocus hn hα β

/-- **Paper Corollary 1.3, eq. (13)**: on separately centered directions the Jacobian of the
root map has operator norm one, and the singular value one is simple, its eigendirection being
the radial one. -/
theorem corollary_1_3_eq_13 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) {u v : Fin n → ℝ}
    (hw : (u, v) ∈ FiniteFree.separatelyCentered n) :
    ∑ i, FiniteFree.jacobian α β (u, v) i ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 ↔
      ∃ c : ℝ, (u, v) = c • (Fintype.balance α, Fintype.balance β) :=
  FiniteFree.sum_sq_jacobian_eq_iff hα hβ hw

/-- **Paper Corollary 3.2**: the finite free Stam inequality. -/
theorem corollary_3_2 {n : ℕ} (α β : Fin n → ℝ) :
    FiniteFree.invFisher α + FiniteFree.invFisher β ≤
      FiniteFree.invFisher (FiniteFree.rootMap α β) :=
  FiniteFree.stam α β

/-- **Paper Theorem 1.5**, Stam half: equality in the finite free Stam inequality holds exactly
when both inputs are translated, positively scaled Hermite root vectors. -/
theorem theorem_1_5_stam {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    FiniteFree.invFisher (FiniteFree.rootMap α β) =
        FiniteFree.invFisher α + FiniteFree.invFisher β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧
        FiniteFree.IsHermiteRoots α τa ∧ FiniteFree.IsHermiteRoots β τb :=
  FiniteFree.stam_eq_iff hn hα hβ

/-- **Paper Theorem 1.5**, entropy-power half. -/
theorem theorem_1_5_entropyPower {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    FiniteFree.entropyPower (FiniteFree.rootMap α β) =
        FiniteFree.entropyPower α + FiniteFree.entropyPower β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧
        FiniteFree.IsHermiteRoots α τa ∧ FiniteFree.IsHermiteRoots β τb :=
  FiniteFree.entropyPower_eq_iff hn hα hβ

/-- **Paper Theorem 1.5**: the two equality cases are the same. -/
theorem theorem_1_5_agree {n : ℕ} {α β : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    FiniteFree.invFisher (FiniteFree.rootMap α β) =
        FiniteFree.invFisher α + FiniteFree.invFisher β ↔
      FiniteFree.entropyPower (FiniteFree.rootMap α β) =
        FiniteFree.entropyPower α + FiniteFree.entropyPower β :=
  FiniteFree.invFisher_eq_iff_entropyPower_eq hn hα hβ

/-- **Paper Theorem 1.6**: the real singularities of a finite free curve lie in at most one
fiber — in the chart `t = 1`, two repeated output roots occur at the same parameter. -/
theorem theorem_1_6_one_fiber {n : ℕ} {α β u v : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) {y₁ y₂ x₁ x₂ : ℝ}
    (h₁ : 2 ≤ Polynomial.rootMultiplicity x₁ (FiniteFree.curvePoly α β u v y₁ 1))
    (h₂ : 2 ≤ Polynomial.rootMultiplicity x₂ (FiniteFree.curvePoly α β u v y₂ 1)) :
    y₁ = y₂ :=
  FiniteFree.eq_of_two_le_rootMultiplicity hα hβ h₁ h₂

/-- **Paper Theorem 1.6, eq. (16)**: the velocities whose curve carries a real point of
multiplicity at least `r` form the arrangement `Σ_r = ⋃_{|S| = n-r} (L_{α,β} + ℝ^S)`. -/
theorem theorem_1_6_eq_16 {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α) {r : ℕ}
    (h2 : 2 ≤ r) (hrn : r ≤ n) :
    FiniteFree.collisionLocus α β r =
      ⋃ S ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).powersetCard (n - r),
        ((FiniteFree.splitLocus α β ⊔ FiniteFree.coordSubspace S :
          Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ))) : Set ((Fin n → ℝ) × (Fin n → ℝ))) :=
  FiniteFree.collisionLocus_eq hα h2 hrn

end Comparator
