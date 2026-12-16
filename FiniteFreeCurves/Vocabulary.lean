module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The vocabulary of the headline statements

Every definition that a headline statement of `comparator/Challenge.lean` mentions, directly or
through another definition, is made here and nowhere else: real- and simple-rootedness, the root
polynomial `P_α` and the sorted roots, the finite free convolution `⊞[n]` and its weight, ternary
forms, their splitting and their determinantal representations, the curve polynomial `h_w`, the
root map and its Jacobian, the defect and the off-diagonal energy, the split locus, the separately
centered space, the score, Fisher information and entropy power, the heat operator and the
Hermite polynomials, the local equation of a ternary family at a point of the chart `t = 1`, and
the collision locus with its coordinate subspaces. Each is developed in
the module of its subject (`Polynomial/RealRooted.lean`, `Convolution/Def.lean`,
`Curve/TernaryForm.lean`, `Score/Information.lean`, …), which imports this one; the book explains
each in the chapter of that subject.

**Why one module.** Comparator (`comparator/README.md`) accepts a challenge only if every
constant its statements mention is the *same* declaration in the challenge and in the library,
compared term by term: the body, the universe names, the instances that elaboration chose, and
the auxiliary theorems into which Lean abstracts the proofs nested in a definition (the
`Nat.AtLeastTwo 2` behind a numeral `2 : ℝ` becomes `FiniteFree.defect._proof_1`). Lean shares
such an auxiliary theorem between all the definitions of one module, so a definition elaborates
to the same term only in the same module context. The challenge must be a single file importing
only Mathlib (the rules of the Palomar registry), so it restates these definitions by copying this
module verbatim — the import lines, and everything from `@[expose] public section` to the end —
and `tools/check-formalization-yaml.py` checks that the copy is exact. Hence two rules for
editing this file: copy every change into `comparator/Challenge.lean`; and write no proof here that
creates a *private* auxiliary declaration (as `simp [← h]` does), since its name contains the name
of the module and cannot be the same in the challenge — `separatelyCentered` closes its scalar
case with `rw` for that reason.

**Imports.** The Mathlib modules the definitions need, and two that only the challenge's statements
need: `Mathlib.LinearAlgebra.Matrix.Hermitian` (`Matrix.IsHermitian`), and
`Mathlib.Analysis.CStarAlgebra.Classes`, whose instance `CommCStarAlgebra ℂ` is the route by which
the library, and so `comparator/Solution.lean`, finds the normed ring structure of `ℂ` in
`Matrix.IsHermitian` over `ℂ`; without it the challenge's statements elaborate to a different
instance term and Comparator rejects them. These are also the challenge's only imports, and they
must be the same, since the instances that elaboration finds depend on what is imported.
-/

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
