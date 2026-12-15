module

public import FiniteFreeCurves.Curve.Form
public import FiniteFreeCurves.Curve.Pencil
public import FiniteFreeCurves.Convolution.Moments
public import FiniteFreeCurves.Score.RootMap
public import HeltonVinnikov.HermitianStatement
public import HeltonVinnikov.Statement
public import ToMathlib.Algebra.BigOperators.Ring.Finset
public import ToMathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# Theorem 1.1: the matrix defect

Paper Section 3, equations (9), (10), (30)–(34) (book, ch. 11). The theorem says that for
root vectors `α`, `β` whose output `P_α ⊞[n] P_β` is simple and for any velocity
`w = u ⊕ v`, the curve polynomial `h_w` has a real symmetric determinantal representation
`h_w = det (xI - yA - tB)`, and that for *every* such representation

  `‖w‖² - ‖Jw‖² + 2n ū v̄ = ‖off_A(B)‖²_F`,

the left side being the `defect` and the right side the `offDiagEnergy` of `B` in an
increasingly ordered orthonormal eigenbasis of `A` (`Curve/Pencil.lean`). Both sides vanish
exactly when `h_w` splits into `n` real lines.

This is the one module of `FiniteFreeCurves/` that imports the Helton–Vinnikov subproject's
interface statements, and it is the interface restatement the subproject rule of the project
asks for. It imports **two** of them, and they are used differently:

* `FiniteFree.heltonVinnikov` (`HeltonVinnikov/Statement.lean`) gives a *real symmetric* pencil;
  its proof goes through Hanselka's Theorem 4.1 (2-divisibility of the class group of the
  complexified curve). It is used once, in `exists_symm_pencil`, which with its packaging
  `exists_represents_and_eigenbasis` is the paper's own eq. (9);
* `FiniteFree.heltonVinnikovHermitian` (`HeltonVinnikov/HermitianStatement.lean`) gives a
  *Hermitian* pencil over `ℂ`, by a shorter route that needs no Theorem 4.1. It is used once, in
  `exists_herm_pencil`, and everything the defect identity needs of a pencil — a real ordered
  spectrum, first-order perturbation of a simple eigenvalue, and a Frobenius norm invariant
  under conjugation — is available for it verbatim (`Curve/Pencil.lean`, stated over `RCLike`).

So `defect_nonneg` and `defect_eq_zero_iff`, and with them Corollary 3.2 (`Curve/Stam.lean`),
Corollary 1.3, the equality results of `Equality/` and the four `optimalDirection` theorems of
`Geometry/`, go through the Hermitian pencil.

The three steps of the proof are the paper's, each stated for a Hermitian pencil over `ℝ` or
`ℂ` and specialised to the real symmetric case afterwards:

* eq. (30), `re_diag_eq_jacobian`: the diagonal of `B` in the eigenbasis of `A` — real, because
  `Uᴴ B U` is Hermitian — is `Jw`. Both sides are the velocity at `t = 0` of the `i`-th ordered
  root of the fiber `h_w(·, 1, t)` — from the pencil by first-order perturbation of a simple
  eigenvalue (`hasDerivAt_sortedRoots_of_map_eq_charpoly`), from the root map by the chain rule
  along the line `t ↦ (α + tu, β + tv)` (`hasDerivAt_rootMap_line`, `Score/RootMap.lean`) — so
  they agree by uniqueness of the derivative. Note that the family whose roots are differentiated
  is the *real* family `h_w(·, 1, ·)`; only its complexification is a characteristic polynomial,
  which is what lets one statement serve both pencils;
* eq. (32), `sum_normSq_apply_eq_of_representsOver`: the squared Frobenius norm of `B` is
  `‖u‖² + ‖v‖² + 2n ū v̄`. Both `∑ᵢ γᵢ(t)²` and `∑ᵢⱼ ‖(A + tB)ᵢⱼ‖²` are quadratic in `t`, so it
  is enough to compare their second differences at `t = 0, ±1`: on the root side that is
  `sum_sq_rootMap_second_difference`, the additivity of the second moment (paper eq. (31),
  `Convolution/Moments.lean`); on the matrix side `(A+B)² + (A-B)² = 2A² + 2B²` and the trace
  is additive. Working with the second difference avoids having to see either side as a
  polynomial in `t`;
* eq. (33), `defect_eq_offDiagEnergy_of_representsOver`: subtract, using that the Frobenius norm
  is invariant under unitary conjugation (`Matrix.sum_normSq_apply_conj`) and splits into its
  diagonal and off-diagonal parts (`sum_sq_eq_diag_add_offDiagEnergy`).

The splitting criterion is eq. (34) in both directions. Forwards it is
`splitsIntoLines_of_offDiagEnergy_eq_zero` (`Curve/Pencil.lean`), which needs no convolution.
Backwards the paper matches the lines against the output roots and differentiates; here
`represents_diagonal_of_splitsIntoLines` (`Curve/TernaryForm.lean`) turns a splitting into a
*diagonal* representation with the lines' `y`-coefficients increasing, which are then the
output roots `Ω(α, β)` themselves, and the identity already proved applies to it with `U = 1`.
"Product of `n` real linear forms" is `SplitsIntoLines`, whose factors are normalised to be
monic in `x`; that this is the paper's statement and not a special case of it is
`splitsIntoLines_iff_isProductOfLinearForms` (`Curve/TernaryForm.lean`).

No hypothesis on `n` is needed anywhere: for `n ≤ 1` every fiber of `h_w` already splits into
lines and both sides of the identity are `0`.

The definition of `defect` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other
definition that a headline statement of `comparator/` mentions (that module says why); this file
develops it.
-/

open Polynomial Matrix Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β u v γ : Fin n → ℝ}

/-! ### The fibers of `h_w` over the line `y = 1` -/

/-- The ordered roots of the fiber `h_w(·, 1, t)` are the output roots of the moving inputs:
the chart `y = 1` of the curve is the graph of `t ↦ Ω(α + tu, β + tv)`. -/
theorem sortedRoots_curvePoly_one (α β u v : Fin n → ℝ) (t : ℝ) :
    sortedRoots n (curvePoly α β u v 1 t) = rootMap (α + t • u) (β + t • v) := by
  rw [curvePoly_one, rootMap]

/-- Paper eq. (31), in the only form Theorem 1.1 uses it: its `t²`-coefficient, extracted as the
second difference `f(1) + f(-1) - 2f(0)` of the quadratic `t ↦ ∑ᵢ Ω(α + tu, β + tv)ᵢ²`. -/
theorem sum_sq_rootMap_second_difference (α β u v : Fin n → ℝ) :
    ∑ i, rootMap (α + u) (β + v) i ^ 2 + ∑ i, rootMap (α - u) (β - v) i ^ 2 -
        2 * ∑ i, rootMap α β i ^ 2 =
      2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * n * (𝔼 i, u i) * (𝔼 i, v i)) := by
  have key : ∀ ρ σ : Fin n → ℝ, ∑ i, rootMap ρ σ i ^ 2 =
      ∑ i, ρ i ^ 2 + ∑ i, σ i ^ 2 + 2 * n * (𝔼 i, ρ i) * (𝔼 i, σ i) :=
    fun ρ σ ↦ sum_sq_sortedRoots_conv ρ σ (realRooted_rootPoly_conv ρ σ)
  have hpar : ∀ ρ ω : Fin n → ℝ, ∑ i, (ρ + ω) i ^ 2 + ∑ i, (ρ - ω) i ^ 2
      = 2 * ∑ i, ρ i ^ 2 + 2 * ∑ i, ω i ^ 2 := fun ρ ω ↦ by
    simpa only [Pi.add_apply, Pi.sub_apply] using Finset.sum_add_sq_add_sum_sub_sq univ ρ ω
  have hexpa : ∀ ρ ω : Fin n → ℝ, (𝔼 i, (ρ + ω) i) = (𝔼 i, ρ i) + 𝔼 i, ω i := fun ρ ω ↦
    Finset.expect_add_distrib _ _ _
  have hexps : ∀ ρ ω : Fin n → ℝ, (𝔼 i, (ρ - ω) i) = (𝔼 i, ρ i) - 𝔼 i, ω i := fun ρ ω ↦
    Finset.expect_sub_distrib _ _ _
  rw [key, key, key, hexpa, hexpa, hexps, hexps]
  linear_combination hpar α u + hpar β v

/-! ### The pencil of `h_w` -/

/-- Paper eq. (9): a real symmetric pencil representing `h_w` exists. This is the only use of
the real symmetric Helton–Vinnikov theorem in the library: `h_w` is a monic ternary form
(`isMonicTernaryForm_curvePoly`) and is hyperbolic in the `x`-direction by Walsh's theorem
(`realRooted_curvePoly`). The identity and the inequality go through the *Hermitian* pencil
instead (`exists_herm_pencil`). -/
theorem exists_symm_pencil (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧ Represents A B (curvePoly α β u v) :=
  heltonVinnikov (isMonicTernaryForm_curvePoly α β u v) (realRooted_curvePoly α β u v)

/-- Paper eq. (9) with a **Hermitian** pencil over `ℂ` (`FiniteFree.heltonVinnikovHermitian`).
Everything the defect identity needs of a pencil is available here, which is why
`defect_nonneg` and `defect_eq_zero_iff` use this pencil and not the real symmetric one. -/
theorem exists_herm_pencil (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      RepresentsOver ℂ A B (curvePoly α β u v) :=
  heltonVinnikovHermitian (isMonicTernaryForm_curvePoly α β u v) (realRooted_curvePoly α β u v)

/-! ### The identity, for a Hermitian pencil over `ℝ` or `ℂ` -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A B U : Matrix (Fin n) (Fin n) 𝕜}

/-- Paper eq. (9), second half, `spec(A_w) = {γ₁, …, γₙ}`: the characteristic polynomial of the
`y`-matrix of a representation of `h_w` is the output polynomial `P_α ⊞[n] P_β`. -/
theorem RepresentsOver.charpoly_curvePoly (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) :
    A.charpoly = (rootPoly α ⊞[n] rootPoly β).map (algebraMap ℝ 𝕜) := by
  rw [hrep.charpoly_left, curvePoly_one_zero]

/-- The increasingly ordered diagonal of a unitary diagonalisation of the `y`-matrix of a
representation of `h_w` *is* the output root vector `Ω(α, β)`. -/
theorem RepresentsOver.eq_rootMap_of_conjTranspose_mul
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) (hmono : Monotone γ) :
    γ = rootMap α β := by
  rw [← sortedRoots_eq_of_conjTranspose_mul hrep.charpoly_curvePoly.symm hU hdiag hmono, rootMap]

/-- An increasingly ordered orthonormal eigenbasis of `A`: the eigenvalues of `A` listed in
increasing order are the output roots `Ω(α, β)`, so the hypotheses `hU` and `hdiag` of the
identity below can be met for any Hermitian `A` in a representation of `h_w`. -/
theorem exists_conjTranspose_mul_eq_diagonal_rootMap (hA : A.IsHermitian)
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) :
    ∃ U : Matrix (Fin n) (Fin n) 𝕜, Uᴴ * U = 1 ∧
      Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : 𝕜) := by
  obtain ⟨U, γ, hU, hdiag, hmono⟩ := hA.exists_conjTranspose_mul_eq_one_and_diagonal_monotone
  exact ⟨U, hU, hrep.eq_rootMap_of_conjTranspose_mul hU hdiag hmono ▸ hdiag⟩

/-- Paper eq. (30), `diag_A(B) = Jw`, for a Hermitian pencil: the real part of the diagonal of
`B` in an increasingly ordered orthonormal eigenbasis of `A` is the velocity `Jw` of the output
roots. No hypothesis on `B` is needed here — the statement is about `RCLike.re`, and it is the
caller (`defect_eq_offDiagEnergy_of_representsOver`) that adds `B.IsHermitian` and with it the
fact that the diagonal is real, so that the real part is the diagonal. -/
theorem re_diag_eq_jacobian (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : 𝕜)) :
    (fun i ↦ RCLike.re ((Uᴴ * B * U) i i)) = jacobian α β (u, v) := by
  have hfiber : ∀ t : ℝ, (curvePoly α β u v 1 t).map (algebraMap ℝ 𝕜) = (A + t • B).charpoly :=
    fun t ↦ by rw [← hrep 1 t, one_smul]
  have hroot := hasDerivAt_rootMap_line hout u v
  funext i
  have hpencil := hasDerivAt_sortedRoots_of_map_eq_charpoly (B := B) hfiber hU hdiag
    (strictMono_rootMap hout) i
  simp only [sortedRoots_curvePoly_one] at hpencil
  exact hpencil.unique (hasDerivAt_pi.1 hroot i)

/-- Paper eq. (32): the squared Frobenius norm of the `t`-matrix of a representation of `h_w`
is `‖u‖² + ‖v‖² + 2n ū v̄`, the `t²`-coefficient of the additivity identity (31). -/
theorem sum_normSq_apply_eq_of_representsOver (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) :
    ∑ i, ∑ j, ‖B i j‖ ^ 2
      = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * n * (𝔼 i, u i) * (𝔼 i, v i) := by
  have hherm : ∀ t : ℝ, ((1 : ℝ) • A + t • B).IsHermitian := fun t ↦
    (hA.smul (IsSelfAdjoint.all (1 : ℝ))).add (hB.smul (IsSelfAdjoint.all t))
  have key : ∀ t : ℝ, ∑ i, rootMap (α + t • u) (β + t • v) i ^ 2
      = ∑ i, ∑ j, ‖((1 : ℝ) • A + t • B) i j‖ ^ 2 := fun t ↦ by
    rw [← sortedRoots_curvePoly_one]
    exact sum_sq_sortedRoots_eq_sum_normSq (hherm t) (hrep 1 t).symm
  have h1 : ∑ i, rootMap (α + u) (β + v) i ^ 2 = ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 := by
    simpa using key 1
  have hm1 : ∑ i, rootMap (α - u) (β - v) i ^ 2 = ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
    have hk := key (-1)
    simp only [neg_one_smul, one_smul, ← sub_eq_add_neg] at hk
    exact hk
  have h0 : ∑ i, rootMap α β i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by simpa using key 0
  have hpar : ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 + ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2
      = (∑ i, ∑ j, ‖A i j‖ ^ 2 + ∑ i, ∑ j, ‖A i j‖ ^ 2)
        + (∑ i, ∑ j, ‖B i j‖ ^ 2 + ∑ i, ∑ j, ‖B i j‖ ^ 2) := by
    refine (algebraMap ℝ 𝕜).injective ?_
    simp only [map_add]
    rw [(hA.add hB).sum_normSq_apply_eq_trace, (hA.sub hB).sum_normSq_apply_eq_trace,
      hA.sum_normSq_apply_eq_trace, hB.sum_normSq_apply_eq_trace]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add,
      trace_sub]
    ring
  have hsd := sum_sq_rootMap_second_difference α β u v
  rw [h1, hm1, h0] at hsd
  linarith

/-- **Paper Theorem 1.1, eq. (10), for a Hermitian pencil**: the matrix
defect identity, for every Hermitian representation `(A, B)` of `h_w` over `ℝ` or `ℂ` and every
increasingly ordered orthonormal eigenbasis `U` of `A`. Hermitianity of `A` is not a hypothesis:
`hU` and `hdiag` already force `A = U (diagonal γ) Uᴴ` with `γ` real. -/
theorem defect_eq_offDiagEnergy_of_representsOver
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (hB : B.IsHermitian)
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : 𝕜)) :
    defect α β u v = offDiagEnergy U B := by
  have hA : A.IsHermitian :=
    Matrix.isHermitian_of_conjTranspose_mul_mul_eq_diagonal hU hdiag fun i ↦ by
      simp [IsSelfAdjoint]
  have hBc : (Uᴴ * B * U).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hB
  have hfrob : ∑ i, ∑ j, ‖(Uᴴ * B * U) i j‖ ^ 2
      = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * n * (𝔼 i, u i) * (𝔼 i, v i) := by
    rw [Matrix.sum_normSq_apply_conj hU, sum_normSq_apply_eq_of_representsOver hA hB hrep]
  have hd : ∀ i, RCLike.re ((Uᴴ * B * U) i i) = jacobian α β (u, v) i :=
    congrFun (re_diag_eq_jacobian hout hrep hU hdiag)
  have hdiagsum : ∑ i, ‖(Uᴴ * B * U) i i‖ ^ 2 = ∑ i, jacobian α β (u, v) i ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      have him : RCLike.im ((Uᴴ * B * U) i i) = 0 := by
        refine RCLike.conj_eq_iff_im.1 ?_
        have hii := congrFun₂ hBc.eq i i
        rwa [Matrix.conjTranspose_apply, RCLike.star_def] at hii
      rw [← hd i, RCLike.norm_sq_eq_def, him]
      ring
  have hsplit := sum_sq_eq_diag_add_offDiagEnergy U B
  rw [defect, ← hdiagsum]
  linarith

end RCLike

/-- Both hypotheses the defect identity needs beyond `hout`, for an arbitrary `h_w`: some
Hermitian `B` in a representation of `h_w` over `ℂ` and some increasingly ordered orthonormal
eigenbasis `U` of its partner `A`. This is what `defect_nonneg` and `defect_eq_zero_iff`
consume. -/
theorem exists_representsOver_and_eigenbasis (α β u v : Fin n → ℝ) :
    ∃ A B U : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian ∧
      RepresentsOver ℂ A B (curvePoly α β u v) ∧ Uᴴ * U = 1 ∧
        Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : ℂ) := by
  obtain ⟨A, B, hA, hB, hrep⟩ := exists_herm_pencil α β u v
  obtain ⟨U, hU, hdiag⟩ := exists_conjTranspose_mul_eq_diagonal_rootMap hA hrep
  exact ⟨A, B, U, hB, hrep, hU, hdiag⟩

/-- Paper Theorem 1.1: the defect is nonnegative. On the separately centered space this is
"`J` is a contraction" (`Curve/Stam.lean`). The pencil it uses is Hermitian, not real
symmetric. -/
theorem defect_nonneg (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    0 ≤ defect α β u v := by
  obtain ⟨A, B, U, hB, hrep, hU, hdiag⟩ := exists_representsOver_and_eigenbasis α β u v
  rw [defect_eq_offDiagEnergy_of_representsOver hout hB hrep hU hdiag]
  exact offDiagEnergy_nonneg U B

/-! ### The real symmetric statements of the paper

Paper Theorem 1.1 is about real symmetric pencils, and these are its statements: the case
`𝕜 = ℝ` of the four above, where the conjugate transpose is the transpose, `Matrix.IsHermitian`
is `Matrix.IsSymm` and the norm of a real number is its absolute value. They are what
`exists_symm_pencil` feeds; the rest of the library uses the Hermitian statements above, which
cover both the inequality and its equality case. -/

variable {A B U : Matrix (Fin n) (Fin n) ℝ}

/-- Paper eq. (9), second half, `spec(A_w) = {γ₁, …, γₙ}`. -/
theorem Represents.charpoly_curvePoly (hrep : Represents A B (curvePoly α β u v)) :
    A.charpoly = rootPoly α ⊞[n] rootPoly β := by
  rw [hrep.charpoly_left, curvePoly_one_zero]

/-- The increasingly ordered diagonal of an orthogonal diagonalisation of the `y`-matrix of a
representation of `h_w` *is* the output root vector `Ω(α, β)`. -/
theorem Represents.eq_rootMap_of_transpose_mul (hrep : Represents A B (curvePoly α β u v))
    (hU : Uᵀ * U = 1) (hdiag : Uᵀ * A * U = diagonal γ) (hmono : Monotone γ) :
    γ = rootMap α β := by
  rw [← sortedRoots_charpoly_eq hU hdiag hmono, hrep.charpoly_curvePoly, rootMap]

/-- An increasingly ordered orthonormal eigenbasis of a real symmetric `A`. -/
theorem exists_transpose_mul_eq_diagonal_rootMap (hA : A.IsSymm)
    (hrep : Represents A B (curvePoly α β u v)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal (rootMap α β) := by
  obtain ⟨U, γ, hU, hdiag, hmono⟩ := hA.exists_transpose_mul_eq_one_and_diagonal_monotone
  exact ⟨U, hU, hrep.eq_rootMap_of_transpose_mul hU hdiag hmono ▸ hdiag⟩

/-- The real symmetric packaging of the two, the paper's own form of eq. (9). With
`exists_symm_pencil` it is one of the two declarations of the file that go through the real
symmetric Helton–Vinnikov theorem. -/
theorem exists_represents_and_eigenbasis (α β u v : Fin n → ℝ) :
    ∃ A B U : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ Represents A B (curvePoly α β u v) ∧
      Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal (rootMap α β) := by
  obtain ⟨A, B, hA, hB, hrep⟩ := exists_symm_pencil α β u v
  obtain ⟨U, hU, hdiag⟩ := exists_transpose_mul_eq_diagonal_rootMap hA hrep
  exact ⟨A, B, U, hB, hrep, hU, hdiag⟩

/-- The transpose of an orthogonal `U` is its conjugate transpose. -/
private theorem conjTranspose_mul_eq_one_of_transpose (hU : Uᵀ * U = 1) : Uᴴ * U = 1 := by
  rwa [conjTranspose_eq_transpose_of_trivial]

/-- An orthogonal diagonalisation read as a unitary one. -/
private theorem conjTranspose_mul_mul_eq_diagonal_of_transpose
    (hdiag : Uᵀ * A * U = diagonal (rootMap α β)) :
    Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : ℝ) := by
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hdiag

/-- Paper eq. (30), `diag_A(B) = Jw`: the diagonal of `B` in an increasingly ordered
orthonormal eigenbasis of `A` is the velocity `Jw` of the output roots. -/
theorem diag_eq_jacobian (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hrep : Represents A B (curvePoly α β u v)) (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal (rootMap α β)) :
    (Uᵀ * B * U).diag = jacobian α β (u, v) := by
  have key := re_diag_eq_jacobian (𝕜 := ℝ) (B := B) hout hrep.representsOver
    (conjTranspose_mul_eq_one_of_transpose hU)
    (conjTranspose_mul_mul_eq_diagonal_of_transpose hdiag)
  rw [conjTranspose_eq_transpose_of_trivial] at key
  funext i
  rw [Matrix.diag_apply, ← congrFun key i, RCLike.re_to_real]

/-- Paper eq. (32): the squared Frobenius norm of the `t`-matrix of a representation of `h_w`
is `‖u‖² + ‖v‖² + 2n ū v̄`. -/
theorem trace_mul_self_eq_of_represents (hA : A.IsSymm) (hB : B.IsSymm)
    (hrep : Represents A B (curvePoly α β u v)) :
    (B * B).trace = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * n * (𝔼 i, u i) * (𝔼 i, v i) := by
  rw [hB.trace_mul_self, ← sum_normSq_apply_eq_of_representsOver (𝕜 := ℝ)
    (isHermitian_iff_isSymm.2 hA) (isHermitian_iff_isSymm.2 hB) hrep.representsOver]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Paper Theorem 1.1, eq. (10): the matrix defect identity, for every
real symmetric representation `(A, B)` of `h_w` and every increasingly ordered orthonormal
eigenbasis `U` of `A`. Symmetry of `A` is not a hypothesis: `hU` and `hdiag` already force
`A = U (diagonal γ) Uᵀ`. -/
theorem defect_eq_offDiagEnergy (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hB : B.IsSymm) (hrep : Represents A B (curvePoly α β u v)) (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal (rootMap α β)) :
    defect α β u v = offDiagEnergy U B :=
  defect_eq_offDiagEnergy_of_representsOver hout (isHermitian_iff_isSymm.2 hB)
    hrep.representsOver (conjTranspose_mul_eq_one_of_transpose hU)
    (conjTranspose_mul_mul_eq_diagonal_of_transpose hdiag)

/-! ### The splitting criterion -/

/-- Paper Theorem 1.1, eq. (34) backwards: if `h_w` is a product of `n` real linear forms
(equivalently, by `splitsIntoLines_iff_isProductOfLinearForms`, of `n` real linear forms monic
in `x`) then the defect vanishes. The lines give a *diagonal* representation of `h_w` whose
`y`-diagonal, taken increasing, is `Ω(α, β)`, so the identity applies to it with `U = 1` and
the off-diagonal energy of a diagonal matrix is `0`. -/
theorem defect_eq_zero_of_splitsIntoLines (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hs : SplitsIntoLines n (curvePoly α β u v)) : defect α β u v = 0 := by
  obtain ⟨γ, z, hmono, hrep⟩ := represents_diagonal_of_splitsIntoLines hs
  have hγ : γ = rootMap α β :=
    hrep.eq_rootMap_of_transpose_mul (U := 1) (by simp) (by simp) hmono
  subst hγ
  rw [defect_eq_offDiagEnergy (U := 1) hout (isSymm_diagonal z) hrep (by simp) (by simp),
    offDiagEnergy_eq_zero_iff]
  intro i j hij
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, diagonal_apply_ne _ hij]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A B U : Matrix (Fin n) (Fin n) 𝕜}

/-- Paper Theorem 1.1, equality case, for a Hermitian pencil: the off-diagonal
energy vanishes exactly when `h_w` is a product of `n` real linear forms. -/
theorem offDiagEnergy_eq_zero_iff_splitsIntoLines_of_representsOver
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (hB : B.IsHermitian)
    (hrep : RepresentsOver 𝕜 A B (curvePoly α β u v)) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ ((rootMap α β i : ℝ) : 𝕜)) :
    offDiagEnergy U B = 0 ↔ SplitsIntoLines n (curvePoly α β u v) := by
  refine ⟨splitsIntoLines_of_offDiagEnergy_eq_zero hB hrep hU hdiag, fun hs ↦ ?_⟩
  rw [← defect_eq_offDiagEnergy_of_representsOver hout hB hrep hU hdiag]
  exact defect_eq_zero_of_splitsIntoLines hout hs

end RCLike

/-- Paper Theorem 1.1, equality case: the off-diagonal energy vanishes exactly
when `h_w` is a product of `n` real linear forms. -/
theorem offDiagEnergy_eq_zero_iff_splitsIntoLines
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (hB : B.IsSymm)
    (hrep : Represents A B (curvePoly α β u v)) (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal (rootMap α β)) :
    offDiagEnergy U B = 0 ↔ SplitsIntoLines n (curvePoly α β u v) :=
  offDiagEnergy_eq_zero_iff_splitsIntoLines_of_representsOver hout
    (isHermitian_iff_isSymm.2 hB) hrep.representsOver
    (conjTranspose_mul_eq_one_of_transpose hU)
    (conjTranspose_mul_mul_eq_diagonal_of_transpose hdiag)

/-- Paper Theorem 1.1, equality case, in the form the split classification and the equality
results use: the defect vanishes exactly when `h_w` is a product of `n` real linear forms. No
matrix occurs in the statement. -/
theorem defect_eq_zero_iff (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    defect α β u v = 0 ↔ SplitsIntoLines n (curvePoly α β u v) := by
  obtain ⟨A, B, U, hB, hrep, hU, hdiag⟩ := exists_representsOver_and_eigenbasis α β u v
  rw [defect_eq_offDiagEnergy_of_representsOver hout hB hrep hU hdiag]
  exact offDiagEnergy_eq_zero_iff_splitsIntoLines_of_representsOver hout hB hrep hU hdiag

/-! ### Example 3.1: the quadratic pencil

Paper Example 3.1, in degree two: for `α = (-a, a)`, `β = (-b, b)`, `u = (-r, r)`,
`v = (-s, s)` the curve is the conic `x² = (ay + rt)² + (by + st)²`, represented by the explicit
pencil of eq. (36). The two statements are the project's substitute for a test suite: they
check that the definitions compute what the paper says in the one case where the paper writes
the answer down. They are named theorems rather than anonymous `example`s because the paper
numbers them and because the second is proved from the first.
-/

/-- Paper Example 3.1, eq. (35): in degree two, for the centered inputs `α = (-a, a)`,
`β = (-b, b)` and the centered velocities `u = (-r, r)`, `v = (-s, s)`, the curve is the conic
`x² = (ay + rt)² + (by + st)²`. -/
theorem curvePoly_quadratic (a b r s y t : ℝ) :
    curvePoly ![-a, a] ![-b, b] ![-r, r] ![-s, s] y t =
      X ^ 2 - C ((a * y + r * t) ^ 2 + (b * y + s * t) ^ 2) := by
  have hvec : ∀ c d : ℝ, y • ![-c, c] + t • ![-d, d] =
      ![-(c * y + d * t), c * y + d * t] := fun c d ↦ by
    funext i; fin_cases i <;> simp <;> ring
  have hroot : ∀ p : ℝ, rootPoly ![-p, p] = X ^ 2 - C (p ^ 2) := fun p ↦ by
    rw [rootPoly, Fin.prod_univ_two, show (p : ℝ) ^ 2 = p * p from pow_two p, C_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
      sub_neg_eq_add]
    ring
  have k0 : ∀ w : ℝ, ((X : ℝ[X]) ^ 2 - C w).coeff 0 = -w := fun w ↦ by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have k1 : ∀ w : ℝ, ((X : ℝ[X]) ^ 2 - C w).coeff 1 = 0 := fun w ↦ by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have k2 : ∀ w : ℝ, ((X : ℝ[X]) ^ 2 - C w).coeff 2 = 1 := fun w ↦ by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have k3 : ∀ (w : ℝ) (k : ℕ), ((X : ℝ[X]) ^ 2 - C w).coeff (k + 3) = 0 := fun w k ↦ by
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by lia : ¬(k + 3 = 2)),
      ite_eq_right (by lia : ¬(k + 3 = 0)), sub_zero]
  have e0 : ∀ P Q : ℝ[X], (P ⊞[2] Q).coeff 0 =
      P.coeff 2 * Q.coeff 0 + 1 / 2 * (P.coeff 1 * Q.coeff 1) + P.coeff 0 * Q.coeff 2 := by
    intro P Q
    have h := coeff_conv_add_two (K := ℝ) (n := 0) P Q
    norm_num at h
    exact h
  have e1 : ∀ P Q : ℝ[X], (P ⊞[2] Q).coeff 1 =
      P.coeff 2 * Q.coeff 1 + P.coeff 1 * Q.coeff 2 := by
    intro P Q
    have h := coeff_conv_succ (K := ℝ) (n := 1) P Q
    norm_num at h
    exact h
  rw [curvePoly, hvec, hvec, hroot, hroot]
  ext m
  match m with
  | 0 => rw [e0]; simp only [k0, k1, k2]; ring
  | 1 => rw [e1]; simp only [k1, k2]; ring
  | 2 => rw [coeff_conv_self]; simp only [k2]; ring
  | (k + 3) => rw [coeff_conv_of_lt _ _ (by lia)]; simp only [k3]

/-- Paper Example 3.1, eq. (36): the explicit symmetric pencil of the quadratic curve, with
`c = √(a² + b²)`, `d = ar + bs` and `e = (as - br)/c`. The identity behind it is
`d²/c² + e² = r² + s²`. -/
theorem represents_quadratic (a b r s : ℝ) (hab : 0 < a ^ 2 + b ^ 2) :
    Represents
      !![-Real.sqrt (a ^ 2 + b ^ 2), 0; 0, Real.sqrt (a ^ 2 + b ^ 2)]
      !![-((a * r + b * s) / Real.sqrt (a ^ 2 + b ^ 2)),
            (a * s - b * r) / Real.sqrt (a ^ 2 + b ^ 2);
         (a * s - b * r) / Real.sqrt (a ^ 2 + b ^ 2),
            (a * r + b * s) / Real.sqrt (a ^ 2 + b ^ 2)]
      (curvePoly ![-a, a] ![-b, b] ![-r, r] ![-s, s]) := by
  set c := Real.sqrt (a ^ 2 + b ^ 2) with hcdef
  have hc0 : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hab)
  have hc2 : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  intro y t
  have hM : y • (!![-c, 0; 0, c] : Matrix (Fin 2) (Fin 2) ℝ) +
      t • !![-((a * r + b * s) / c), (a * s - b * r) / c;
             (a * s - b * r) / c, (a * r + b * s) / c] =
      !![-(c * y + (a * r + b * s) / c * t), (a * s - b * r) / c * t;
         (a * s - b * r) / c * t, c * y + (a * r + b * s) / c * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hsq : (c * y + (a * r + b * s) / c * t) ^ 2 + ((a * s - b * r) / c * t) ^ 2 =
      (a * y + r * t) ^ 2 + (b * y + s * t) ^ 2 := by
    field_simp
    linear_combination (c ^ 2 * y ^ 2 - (r ^ 2 + s ^ 2) * t ^ 2) * hc2
  have htr : -(c * y + (a * r + b * s) / c * t) + (c * y + (a * r + b * s) / c * t) = 0 := by
    ring
  have hdet : -(c * y + (a * r + b * s) / c * t) * (c * y + (a * r + b * s) / c * t) -
      (a * s - b * r) / c * t * ((a * s - b * r) / c * t) =
      -((a * y + r * t) ^ 2 + (b * y + s * t) ^ 2) := by
    linear_combination -hsq
  rw [curvePoly_quadratic, hM, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of, htr, hdet, map_zero, zero_mul, sub_zero, map_neg, ← sub_eq_add_neg]

end FiniteFree
