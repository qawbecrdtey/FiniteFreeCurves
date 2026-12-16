module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The comparator challenge: the paper's headline results

This file is the *challenge* half of a [Comparator](https://github.com/leanprover/comparator)
setup (see `comparator/README.md`). It states the three external theorems that *When Finite
Free Curves Split* rests on, and every declaration of the results table of the repository's
`README.md`, each with a `sorry` for a proof, and `comparator/Solution.lean` states the same
theorems again and proves them from the library.
Comparator then checks, without trusting the elaborator that produced the library, that

* every theorem named in a config has *exactly* the same statement here and there,
* every constant its statement mentions is the same declaration in both environments,
* the proofs in `Solution.lean` use no axiom outside the config's `permitted_axioms`, and
* the whole proof term closure is accepted by the Lean kernel, replayed from a text export.

The statements are phrased in the project's own vocabulary (`conv`, `curvePoly`, `defect`, …).
This file imports only Mathlib and restates those definitions itself, so that it can be read on
its own: the block between the `BEGIN` and `END` lines below is a verbatim copy of the library
module `FiniteFreeCurves/Vocabulary.lean`, whose import lines are also this file's, and
Comparator checks that each definition is the same declaration as the library's. The definitions
are trusted input: what is certified is that the library's theorems have the shape claimed for
them and rest on nothing but the permitted axioms, not that the definitions are the paper's —
that is what the book (`papers/`) explains and justifies.

All twenty-one statements are certified against `propext`, `Quot.sound` and `Classical.choice`
alone, `Comparator.theorem_1_1_eq_9_symmetric` included — paper eq. (9) with a *real symmetric*
pencil, the one statement here that goes through Hanselka's Theorem 4.1.
-/

-- BEGIN: a verbatim copy of `FiniteFreeCurves/Vocabulary.lean` from `@[expose] public section`
-- on (checked by `tools/check-formalization-yaml.py`). Edit it there, then copy it here.
@[expose] public section

namespace FiniteFree

open Finset Polynomial
open scoped BigOperators Matrix

/-! ### Real roots and root vectors (book, ch. 3) -/

/-- A real polynomial is real-rooted when it splits over `ℝ`. -/
abbrev RealRooted (p : ℝ[X]) : Prop := p.Splits

/-- Real-rooted with pairwise distinct roots. -/
structure SimpleRooted (p : ℝ[X]) : Prop where
  /-- A simple-rooted polynomial is real-rooted. -/
  realRooted : RealRooted p
  /-- The multiset of roots of a simple-rooted polynomial has no repetition. -/
  nodup : p.roots.Nodup

/-- `P_α = ∏ᵢ (X - αᵢ)`, the monic polynomial with root vector `α` (paper §2). -/
noncomputable def rootPoly {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R[X] :=
  ∏ i, (X - C (α i))

/-- The increasingly ordered roots of `p`, as a vector of length `n`: the `i`-th entry of the
sorted list of roots, with default `0` if there are fewer than `n` roots. -/
noncomputable def sortedRoots (n : ℕ) (p : ℝ[X]) : Fin n → ℝ :=
  ((p.roots.sort (· ≤ ·)).getD · 0)

/-! ### The finite free convolution (book, ch. 4) -/

/-- The weight `(n-i)! (n-j)! / (n! (n-i-j)!)` of the coefficient formula (paper eq. (20)), as an
element of the coefficient field `K`. -/
def convWeight (K : Type*) [Field K] (n i j : ℕ) : K :=
  ((n - i).factorial * (n - j).factorial : K) / (n.factorial * (n - (i + j)).factorial)

/-- Finite free additive convolution of degree `n`, by the coefficient formula (paper eq. (20)). -/
noncomputable def conv {K : Type*} [Field K] (n : ℕ) (p q : K[X]) : K[X] :=
  ∑ k ∈ range (n + 1), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
    (convWeight K n ij.1 ij.2 * p.coeff (n - ij.1) * q.coeff (n - ij.2)) • X ^ (n - k)

/-! ### Score, Fisher information and entropy power (book, ch. 7) -/

/-- The score vector `s(α)ᵢ = ∑_{j ≠ i} (αᵢ - αⱼ)⁻¹` (paper eq. (1)). -/
noncomputable def score {n : ℕ} (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j ∈ univ.erase i, (α i - α j)⁻¹

/-- Finite free Fisher information `Φₙ(P_α) = 4 / (n (n-1)²) · ‖s(α)‖²` (paper eq. (1)). -/
noncomputable def fisherInfo {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  4 / (n * ((n : ℝ) - 1) ^ 2) * ∑ i, score α i ^ 2

open Classical in
/-- Reciprocal Fisher information `1 / Φₙ`, extended by `0` to repeated roots. -/
noncomputable def invFisher {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  if Function.Injective α then (fisherInfo α)⁻¹ else 0

/-- The product of the root gaps `∏_{i ≠ j} |αᵢ - αⱼ| = ∏_{i<j} (αᵢ - αⱼ)²`, the discriminant
of `P_α`. -/
noncomputable def gapDisc {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, |α i - α j|

/-- Entropy power `𝒩ₙ(P_α) = exp (2 χₙ(P_α))`, extended by `0` to repeated roots. -/
noncomputable def entropyPower {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  gapDisc α ^ (2 / (n * ((n : ℝ) - 1)))

/-! ### The heat operator and the Hermite polynomials (book, ch. 8) -/

/-- The heat operator `exp(-(σ/2) ∂²)` on polynomials, truncated after `n + 1` terms
(enough for polynomials of degree `≤ 2n + 1`), as a linear endomorphism of `K[X]`. -/
noncomputable def heatOp {K : Type*} [Field K] (n : ℕ) (σ : K) : K[X] →ₗ[K] K[X] :=
  ∑ k ∈ range (n + 1), ((-σ / 2) ^ k / k.factorial) • (derivative ^ (2 * k))

/-- The Hermite polynomial `H_{n,τ} = exp(-(τ/2) ∂²) Xⁿ` (paper eq. (5)). -/
noncomputable def heatPoly {K : Type*} [Field K] (n : ℕ) (τ : K) : K[X] := heatOp n τ (X ^ n)

/-! ### The root map and its Jacobian (book, ch. 9) -/

/-- The ordered root map `Ω(α, β) = roots↑(P_α ⊞[n] P_β)` (paper eq. (22)). -/
noncomputable def rootMap {n : ℕ} (α β : Fin n → ℝ) : Fin n → ℝ :=
  sortedRoots n (conv n (rootPoly α) (rootPoly β))

/-- The Jacobian `J = DΩ(α, β)` of the root map (paper eq. (22)), as the Fréchet derivative of
`(α, β) ↦ Ω(α, β)`. Total: it is `0` where `Ω` is not differentiable, and `hasFDerivAt_rootMap`
says it is the true derivative when the output is simple-rooted. -/
noncomputable def jacobian {n : ℕ} (α β : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (α, β)

/-- The separately centered tangent space `𝒱 = {u ⊕ v : ∑ u = 0, ∑ v = 0}` (paper eq. (24)). -/
def separatelyCentered (n : ℕ) : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) where
  carrier := {w | ∑ i, w.1 i = 0 ∧ ∑ i, w.2 i = 0}
  add_mem' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨hu, hv⟩ ⟨hu', hv'⟩
    simp [Finset.sum_add_distrib, hu, hv, hu', hv']
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨hu, hv⟩
    change ∑ i, c * u i = 0 ∧ ∑ i, c * v i = 0
    rw [← Finset.mul_sum, ← Finset.mul_sum, hu, hv, mul_zero, and_self]

/-! ### Ternary forms and determinantal representations (book, ch. 10) -/

/-- A family `h : ℝ → ℝ → ℝ[X]` is a ternary form of degree `n` in `(x, y, t)`, monic in `x`:
each `h y t` is monic of degree `n`, and its coefficient of `Xᵐ` is a homogeneous polynomial of
degree `n - m` in `(y, t)`. -/
structure IsMonicTernaryForm (n : ℕ) (h : ℝ → ℝ → ℝ[X]) : Prop where
  /-- Every fiber is monic. -/
  monic : ∀ y t, (h y t).Monic
  /-- Every fiber has degree `n`. -/
  natDegree : ∀ y t, (h y t).natDegree = n
  /-- The coefficient of `Xᵐ` is a homogeneous polynomial of degree `n - m` in `(y, t)`. -/
  homogeneous : ∀ m, ∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧
    ∀ y t, (h y t).coeff m = MvPolynomial.eval ![y, t] P

/-- A family splits into `n` real lines when it is the product of the `n` forms
`x - yγᵢ - tzᵢ`, i.e. `h y t = P_{yγ + tz}` (paper: "`h_w` is a product of real linear forms",
Theorem 1.1). The linear forms are normalised to be monic in `x`; for a family whose fibers are
monic this is no loss (`splitsIntoLines_iff_isProductOfLinearForms`). -/
def SplitsIntoLines (n : ℕ) (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∃ γ z : Fin n → ℝ, ∀ y t, h y t = rootPoly (y • γ + t • z)

/-- `(A, B)` represents the family `h` when `h y t = det (X I - y A - t B)` for all `y`, `t`
(paper eq. (9), "`h_w = det (xI - yA_w - tB_w)`"). -/
def Represents {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∀ y t, (y • A + t • B).charpoly = h y t

/-- `(A, B)` represents the family `h` **over the `ℝ`-algebra `R`**: `h y t = det (X I - yA - tB)`
after extending the scalars of the fiber from `ℝ` to `R`. The parameters `(y, t)` stay real —
the form is a family of real polynomials, and only the matrices live over `R`.

For `R = ℝ` this is `Represents` (`representsOver_real_iff`). The case `R = ℂ` with `A` and `B`
Hermitian is the *Hermitian* determinantal representation: it is what the Hermitian chain of
`HeltonVinnikov/` produces (`FiniteFree.heltonVinnikovHermitian`), and it is enough for the
defect identity of Theorem 1.1, which is why that identity is unconditional although the real
symmetric representation rests on Hanselka's Theorem 4.1. -/
def RepresentsOver
    {n : ℕ} (R : Type*) [CommRing R] [Algebra ℝ R] (A B : Matrix (Fin n) (Fin n) R)
    (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∀ y t : ℝ, (y • A + t • B).charpoly = (h y t).map (algebraMap ℝ R)

/-! ### The curve, the defect and the split locus (book, ch. 10–12) -/

/-- `h_w(·, y, t) = 𝓕ₙ(·, yα + tu, yβ + tv)`, as a polynomial in `x` (paper eq. (28)): the
finite free convolution of the root polynomials of the moving inputs `yα + tu` and `yβ + tv`. -/
noncomputable def curvePoly {n : ℕ} (α β u v : Fin n → ℝ) (y t : ℝ) : ℝ[X] :=
  conv n (rootPoly (y • α + t • u)) (rootPoly (y • β + t • v))

/-- The off-diagonal energy of `B` in the eigenbasis `U` of `A`: `∑_{i ≠ j} ‖(Uᴴ B U)ᵢⱼ‖²`, the
right-hand side `‖off_{A}(B)‖²_F` of Theorem 1.1. -/
noncomputable def offDiagEnergy
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (U B : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ‖(Uᴴ * B * U) i j‖ ^ 2

/-- The Jacobian defect `‖w‖² - ‖Jw‖² + 2n ū v̄`, the left-hand side of paper eq. (10). It
depends only on the root map, not on any determinantal representation. -/
noncomputable def defect {n : ℕ} (α β u v : Fin n → ℝ) : ℝ :=
  ∑ i, u i ^ 2 + ∑ i, v i ^ 2 - ∑ i, jacobian α β (u, v) i ^ 2 +
    2 * n * (𝔼 i, u i) * (𝔼 i, v i)

/-- The split locus `L_{α,β}` of a pair of root vectors (paper eq. (12)): the span of the two
independent translations `1 ⊕ 0`, `0 ⊕ 1` and the common dilation `α° ⊕ β°`. -/
noncomputable def splitLocus {n : ℕ} (α β : Fin n → ℝ) : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  Submodule.span ℝ {(1, 0), (0, 1), (Fintype.balance α, Fintype.balance β)}

/-! ### Hermite root vectors (book, ch. 13) -/

/-- `α` is, up to translation, the root vector of the Hermite polynomial `H_{n,τ}`. -/
def IsHermiteRoots {n : ℕ} (α : Fin n → ℝ) (τ : ℝ) : Prop :=
  ∃ m : ℝ, rootPoly α = taylor m (heatPoly n τ)

/-! ### The local equation at a point (book, ch. 16) -/

/-- `G` is *the* local equation of the family `h` at the point `(x₀, y₀)` of the chart `t = 1`:
`G(X, Y) = h(x₀ + X, y₀ + Y, 1)`. -/
def IsLocalEquation (h : ℝ → ℝ → ℝ[X]) (x₀ y₀ : ℝ) (G : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ X Y : ℝ, MvPolynomial.eval ![X, Y] G = (h (y₀ + Y) 1).eval (x₀ + X)

/-! ### The collision arrangement (book, ch. 16) -/

/-- The coordinate functional of an input label on a velocity `w = u ⊕ v`: the label `inl i`
reads the `i`-th coordinate of the first velocity, the label `inr i` the `i`-th coordinate of
the second. The `2n` labels are the indices of the paper's `ℝ^S`. -/
def coordFun {n : ℕ} (j : Fin n ⊕ Fin n) : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  j.elim (fun i ↦ (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))
    fun i ↦ (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- `ℝ^S`: the velocities supported on the input labels of `S` (paper eq. (89)). -/
def coordSubspace {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) :
    Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) where
  carrier := {w | ∀ j ∉ S, coordFun j w = 0}
  add_mem' hw hw' j hj := by rw [map_add, hw j hj, hw' j hj, add_zero]
  zero_mem' j _ := map_zero _
  smul_mem' c _ hw j hj := by rw [map_smul, hw j hj, smul_zero]

/-- `Σ_r`: the velocities for which some real fiber of the curve carries a root of multiplicity
at least `r` (paper Theorem 7.2). -/
def collisionLocus {n : ℕ} (α β : Fin n → ℝ) (r : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {w | ∃ y t x : ℝ, (y, t) ≠ 0 ∧ r ≤ (curvePoly α β w.1 w.2 y t).rootMultiplicity x}

end FiniteFree
-- END of the copy of `FiniteFreeCurves/Vocabulary.lean`.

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

/-- **Paper Theorem 1.2**, with the split locus: the velocities whose curve splits into lines
are exactly the split locus `L_{α,β} = span{1 ⊕ 0, 0 ⊕ 1, α° ⊕ β°}`. -/
theorem theorem_1_2_mem_splitLocus {n : ℕ} {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) (u v : Fin n → ℝ) :
    FiniteFree.SplitsIntoLines n (FiniteFree.curvePoly α β u v) ↔
      (u, v) ∈ FiniteFree.splitLocus α β := sorry

/-- **Paper Theorem 1.2, eq. (12)**: the split locus is three-dimensional. -/
theorem theorem_1_2_eq_12 {n : ℕ} {α : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α)
    (β : Fin n → ℝ) : Module.finrank ℝ (FiniteFree.splitLocus α β) = 3 := sorry

/-- **Paper Corollary 1.3**, the bound: when the output is simple, the Jacobian of the root map
does not increase the Euclidean norm of a direction whose first half is centered, in particular
of a separately centered one. -/
theorem corollary_1_3_contraction {n : ℕ} {α β u v : Fin n → ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β)))
    (hu : ∑ i, u i = 0) :
    ∑ i, FiniteFree.jacobian α β (u, v) i ^ 2 ≤ ∑ i, u i ^ 2 + ∑ i, v i ^ 2 := sorry

/-- **Paper Corollary 1.3**, the bound attained (paper eqs. (47)–(48)): when the output is
simple, the Jacobian of the root map preserves the Euclidean norm of the radial direction
`α° ⊕ β°`, which is separately centered. For `n ≥ 2` that direction is nonzero, the output being
simple; for `n ≤ 1` it is zero. -/
theorem corollary_1_3_radial {n : ℕ} {α β : Fin n → ℝ}
    (hout : FiniteFree.SimpleRooted
      (FiniteFree.conv n (FiniteFree.rootPoly α) (FiniteFree.rootPoly β))) :
    ∑ i, FiniteFree.jacobian α β (Fintype.balance α, Fintype.balance β) i ^ 2 =
      ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 := sorry

/-- **Paper Corollary 1.3, eq. (13)**, in norm-equality form: for simple inputs, a separately
centered direction keeps its Euclidean norm under the Jacobian of the root map exactly when it
is a multiple of the radial direction `α° ⊕ β°`. The equivalence holds in every degree. For
`n ≥ 2`, where the radial direction is nonzero, it says, together with
`corollary_1_3_contraction` and `corollary_1_3_radial`, that the restriction of the Jacobian to
the separately centered directions has operator norm one and that its singular value one is
simple, with the radial direction as its singular direction. For `n ≤ 1` the separately centered
space is zero: the restriction is the zero map, and both sides of the equivalence hold. -/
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

/-- **Paper Theorem 1.6** (Theorem 7.1): every real singular point of the finite free curve is
an ordinary multiple point with a totally real tangent cone. At a root `x₀` of multiplicity
`r ≥ 2` of the fiber over `[-c : 1]`, the local equation `G` of the curve at `(x₀, -c)` has no
homogeneous component below degree `r`, and its degree-`r` component, the tangent cone, is a
nonzero constant times a product of `r` pairwise distinct real linear forms `X - ζ_ℓ Y`. -/
theorem theorem_1_6_ordinary {n : ℕ} {α β u v : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : Function.Injective β) {c x₀ : ℝ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : FiniteFree.IsLocalEquation (FiniteFree.curvePoly α β u v) x₀ (-c) G)
    (hr : 2 ≤ Polynomial.rootMultiplicity x₀ (FiniteFree.curvePoly α β u v (-c) 1)) :
    (∀ d < Polynomial.rootMultiplicity x₀ (FiniteFree.curvePoly α β u v (-c) 1),
        MvPolynomial.homogeneousComponent d G = 0) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧
        ∃ ζ : Fin (Polynomial.rootMultiplicity x₀ (FiniteFree.curvePoly α β u v (-c) 1)) → ℝ,
          StrictMono ζ ∧
            MvPolynomial.homogeneousComponent
                (Polynomial.rootMultiplicity x₀ (FiniteFree.curvePoly α β u v (-c) 1)) G =
              MvPolynomial.C κ *
                ∏ ℓ, (MvPolynomial.X 0 - MvPolynomial.C (ζ ℓ) * MvPolynomial.X 1) := sorry

/-- **Paper Theorem 1.6** (Theorem 7.1), the converse: a point of the chart `t = 1` at which
the local equation of the finite free curve has neither a constant nor a linear part is a
repeated root of its own fiber. So the points that `theorem_1_6_ordinary` describes are all the
real singular points of the curve in that chart. -/
theorem theorem_1_6_ordinary_converse {n : ℕ} {α β u v : Fin n → ℝ} {y₀ x₀ : ℝ}
    {G : MvPolynomial (Fin 2) ℝ}
    (hG : FiniteFree.IsLocalEquation (FiniteFree.curvePoly α β u v) x₀ y₀ G)
    (h0 : MvPolynomial.homogeneousComponent 0 G = 0)
    (h1 : MvPolynomial.homogeneousComponent 1 G = 0) :
    2 ≤ Polynomial.rootMultiplicity x₀ (FiniteFree.curvePoly α β u v y₀ 1) := sorry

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
