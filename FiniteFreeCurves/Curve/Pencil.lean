module

public import FiniteFreeCurves.Curve.TernaryForm
public import FiniteFreeCurves.Polynomial.SmoothRoots
public import ToMathlib.Analysis.Matrix.Charpoly
public import ToMathlib.Analysis.Matrix.Normed
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import ToMathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Linear

@[expose] public section

/-!
# Determinantal pencils: fibers, eigenvalue velocity, trace identities

The linear algebra behind the proof of Theorem 1.1 (book, ch. 10). A *symmetric pencil* is
`xI - yA - tB` with `A`, `B` real symmetric; its characteristic polynomial at `(y, t)` is
Mathlib's `(y • A + t • B).charpoly`, monic of degree `n` in `x`, and "`h = det (xI - yA - tB)`"
is the predicate `Represents A B h`, which is defined one layer down in `Curve/TernaryForm.lean`
(the layer the Helton–Vinnikov subproject shares with the curve chapters) together with the four
lemmas that only unfold it. Nothing here involves the convolution.

**Everything but the first statement is proved for a *Hermitian* pencil over `ℝ` or `ℂ`**, i.e.
over an `RCLike` field `𝕜`, with the conjugate transpose in place of the transpose and
`Matrix.IsHermitian` in place of `Matrix.IsSymm`. The real symmetric statements the paper makes
are the case `𝕜 = ℝ` and are kept under their own names; the case `𝕜 = ℂ` is what lets the defect
identity of `Curve/Defect.lean` run on the *Hermitian* determinantal representation
(`FiniteFree.heltonVinnikovHermitian`), which avoids the class-group divisibility (Hanselka's
Theorem 4.1) that the real symmetric one needs. Nothing in the proofs distinguishes the two cases:
the pencil `A + t B` has a *real* parameter throughout, the eigenvalues of a Hermitian matrix are
real, and the family whose roots are sorted is the real family `h y ·`, whose complexification is
the characteristic polynomial.

* Symmetric pencils: a symmetric pencil is a hyperbolic family, by the spectral theorem
  (`Matrix.IsHermitian.splits_charpoly`).
* First-order perturbation of a simple eigenvalue: if `Uᴴ A U = diagonal γ` with `Uᴴ U = 1` and `γ`
  strictly increasing, the `i`-th ordered root of `det (xI - A - tB)` has velocity
  `re ((Uᴴ B U) i i)` at `t = 0`. The paper says "work in an orthonormal eigenbasis of `A`;
  first-order perturbation of a simple eigenvalue". Here the roots are `sortedRoots`, their
  smoothness is the smooth-roots theorem (`hasDerivAt_sortedRoots`, applied with analytic
  coefficients, since they are polynomial in `t` by `Matrix.contDiff_coeff_charpoly_add_smul`), and
  the derivative is `-∂ₜ/∂ₓ`: the denominator is `P_γ'(γᵢ) = ∏_{k ≠ i} (γᵢ - γₖ)`
  (`eval_derivative_rootPoly`), the numerator is the linear term of
  `det (diagonal (γᵢ - γ) - t Uᴴ B U)` (`Matrix.coeff_one_det_diagonal_add_X_smul`), in which only
  the `i`-th diagonal entry of `Uᴴ B U` survives. No symmetry of `A` or `B` is used.
* Trace identities: for Hermitian `M`, the sum of the squared eigenvalues is `tr (M²)`, which is the
  squared Frobenius norm `∑ ‖Mᵢⱼ‖²`; the latter is invariant under unitary conjugation and splits
  into diagonal and off-diagonal parts. The off-diagonal part in the eigenbasis `U` of `A` is
  `offDiagEnergy U B`, the right-hand side of Theorem 1.1. Every statement here that mentions no
  project vocabulary is in `ToMathlib/` instead —
  `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`, `Matrix.trace_transpose_mul_self`,
  `Matrix.IsSymm.trace_mul_self`, `Matrix.trace_conjTranspose_mul_self`,
  `Matrix.IsHermitian.trace_mul_self`, `Matrix.IsHermitian.sum_normSq_apply_eq_trace` and
  `Matrix.sum_normSq_apply_conj`, imported here so that the curve chapters get them together with
  `offDiagEnergy`; this file keeps only what is phrased in `sortedRoots` and `offDiagEnergy`. Two of
  that group are not used by the curve chapters and are kept only as `ToMathlib/` material:
  `Matrix.sum_sq_apply_conj`, the real form of the invariance, and its star form
  `Matrix.sum_star_mul_apply_conj`, since the norm form in `ToMathlib/Analysis/Matrix/Normed.lean`
  is what the Hermitian proof wants.

The existence of a unitary `U` diagonalising a Hermitian `A` with *monotone* eigenvalues is
`Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone` (`ToMathlib/`), so
`hU` and `hdiag` below can be supplied for any Hermitian `A`. The `hγ : StrictMono γ` of the
velocity theorem is strictly more: that lemma only gives `Monotone γ`, and `γ` is injective
exactly when `A` has distinct eigenvalues, i.e. when `A.charpoly` is simple-rooted. That is
where the hypothesis comes from in Theorem 1.1, whose output `P_α ⊞[n] P_β` is assumed simple.

The definition of `offDiagEnergy` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other
definition that a headline statement of `comparator/` mentions (that module says why); this file
develops it.
-/

open Polynomial Matrix Finset
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ} {h : ℝ → ℝ → ℝ[X]}

/-! ### Symmetric pencils -/

/-- A symmetric pencil is a hyperbolic family (its fibers are the characteristic polynomials of
the real symmetric matrices `y A + t B`, which split over `ℝ`). -/
theorem hyperbolicFamily_of_represents {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) (hrep : Represents A B h) : HyperbolicFamily h :=
  ⟨hrep.monic, fun y t ↦ by
    rw [← hrep]
    exact (isHermitian_iff_isSymm.2 ((hA.smul y).add (hB.smul t))).splits_charpoly⟩

/-! ### The Hermitian pencil `A + t B` and its ordered eigenvalues -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A B U : Matrix (Fin n) (Fin n) 𝕜} {γ : Fin n → ℝ}

/-- A matrix diagonalised by a unitary `U` with real diagonal `γ` has characteristic polynomial
the image of `P_γ`. -/
theorem charpoly_eq_map_rootPoly_of_conjTranspose_mul (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) :
    A.charpoly = (rootPoly γ).map (algebraMap ℝ 𝕜) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hA : A = U * diagonal (fun i ↦ (γ i : 𝕜)) * Uᴴ := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc,
      hU', Matrix.mul_one]
  rw [hA, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal,
    map_rootPoly, rootPoly]

/-- The ordered roots of a real polynomial whose complexification is the characteristic
polynomial of a matrix diagonalised by a unitary `U` with monotone real diagonal `γ` are `γ`. -/
theorem sortedRoots_eq_of_conjTranspose_mul {P : ℝ[X]} (hP : P.map (algebraMap ℝ 𝕜) = A.charpoly)
    (hU : Uᴴ * U = 1) (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) (hγ : Monotone γ) :
    sortedRoots n P = γ := by
  have hPr : P = rootPoly γ :=
    Polynomial.map_injective (algebraMap ℝ 𝕜) (algebraMap ℝ 𝕜).injective
      (by rw [hP, charpoly_eq_map_rootPoly_of_conjTranspose_mul hU hdiag])
  rw [hPr, sortedRoots_rootPoly hγ]

/-- `det (X I - A - t B)`, evaluated at `x`, in the eigenbasis `U` of `A`:
`det (diagonal (x - γ) - t Uᴴ B U)`. -/
theorem eval_charpoly_add_smul (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) (B : Matrix (Fin n) (Fin n) 𝕜) (x t : 𝕜) :
    (A + t • B).charpoly.eval x = det (diagonal (fun k ↦ x - (γ k : 𝕜)) - t • (Uᴴ * B * U)) := by
  rw [eval_charpoly]
  have hconj : ∀ M : Matrix (Fin n) (Fin n) 𝕜, det M = det (Uᴴ * M * U) := fun M ↦ by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]
  rw [hconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hdiag,
    Matrix.mul_smul, Matrix.smul_mul, scalar_apply, ← smul_eq_mul_diagonal, Matrix.smul_mul, hU,
    smul_one_eq_diagonal, sub_add_eq_sub_sub, diagonal_sub]

/-- **First-order perturbation of a simple eigenvalue, Hermitian form** (book, ch. 10): the
velocity at `t = 0` of the `i`-th ordered root of a *real* family `P` whose complexification is
the pencil `A + t B` is `re ((Uᴴ B U) i i)`, for any unitary `U` diagonalising `A` with
strictly increasing real diagonal `γ`. No Hermitian hypothesis on `A` or `B` is needed: `hU` and
`hdiag` already make `A` Hermitian, and `B` enters only through the linear term of a
determinant. -/
theorem hasDerivAt_sortedRoots_of_map_eq_charpoly {P : ℝ → ℝ[X]}
    (hP : ∀ t : ℝ, (P t).map (algebraMap ℝ 𝕜) = (A + t • B).charpoly) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) (hγ : StrictMono γ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ sortedRoots n (P t) i) (RCLike.re ((Uᴴ * B * U) i i)) 0 := by
  have hinj : Function.Injective (algebraMap ℝ 𝕜) := (algebraMap ℝ 𝕜).injective
  have hsmul : ∀ t : ℝ, A + t • B = A + (t : 𝕜) • B := fun t ↦ by
    rw [show ((t : 𝕜)) • B = t • B from algebraMap_smul 𝕜 t B]
  have hP0 : P 0 = rootPoly γ := Polynomial.map_injective _ hinj (by
    rw [hP 0, zero_smul, add_zero, charpoly_eq_map_rootPoly_of_conjTranspose_mul hU hdiag])
  have hsr : sortedRoots n (P 0) = γ := by rw [hP0, sortedRoots_rootPoly hγ.monotone]
  have hdegP : ∀ t : ℝ, (P t).natDegree = n := fun t ↦ by
    have hd := Polynomial.natDegree_map_eq_of_injective hinj (P t)
    rw [hP t, charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
    exact hd.symm
  have hcoeff : ∀ m, ContDiffAt ℝ ω (fun t : ℝ ↦ (P t).coeff m) 0 := by
    intro m
    have heq : (fun t : ℝ ↦ (P t).coeff m)
        = fun t : ℝ ↦ RCLike.re ((A + t • B).charpoly.coeff m) := by
      funext t
      rw [← hP t, Polynomial.coeff_map]
      exact (RCLike.ofReal_re _).symm
    have h1 : ContDiff ℝ ω (fun s : 𝕜 ↦ (A + s • B).charpoly.coeff m) :=
      (Matrix.contDiff_coeff_charpoly_add_smul A B m ω).restrict_scalars ℝ
    have h2 : ContDiff ℝ ω (fun t : ℝ ↦ (A + t • B).charpoly.coeff m) := by
      have hc : (fun t : ℝ ↦ (A + t • B).charpoly.coeff m)
          = (fun s : 𝕜 ↦ (A + s • B).charpoly.coeff m) ∘ (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) := by
        funext t
        rw [Function.comp_apply, RCLike.ofRealCLM_apply]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M.charpoly.coeff m) (hsmul t)
      rw [hc]
      exact h1.comp (ContinuousLinearMap.contDiff (RCLike.ofRealCLM (K := 𝕜)))
    rw [heq]
    exact (RCLike.reCLM.contDiff.comp h2).contDiffAt
  have key := hasDerivAt_sortedRoots (P := P) (t₀ := 0) (k := ω) (by simp) hcoeff hdegP
    (hP0 ▸ (simpleRooted_rootPoly_iff γ).2 hγ.injective)
  refine (hasDerivAt_pi.1 key i).congr_deriv ?_
  -- the denominator `P_γ'(γᵢ) = ∏_{k ≠ i} (γᵢ - γₖ)` and the numerator `-re ((Uᴴ B U) i i) · D`
  set D : ℝ := ∏ k ∈ univ.erase i, (γ i - γ k) with hD
  have hDne : D ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk ↦ sub_ne_zero.2 (hγ.injective.ne (ne_of_mem_erase hk).symm)
  have hden : (derivative (P 0)).eval (sortedRoots n (P 0) i) = D := by
    rw [hsr, hP0, eval_derivative_rootPoly]
  set q : 𝕜[X] := det (diagonal (fun k ↦ C ((γ i : 𝕜) - (γ k : 𝕜)))
    + (X : 𝕜[X]) • (-(Uᴴ * B * U)).map C) with hq
  have hqval : ∀ t : ℝ, algebraMap ℝ 𝕜 ((P t).eval (γ i)) = q.eval ((t : 𝕜)) := by
    intro t
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hP t, hsmul t,
      eval_charpoly_add_smul hU hdiag, hq, ← coe_evalRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply, sub_eq_add_neg, ← smul_neg]
    congr 1
    ext k l
    simp only [Matrix.add_apply, diagonal_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Matrix.map_apply, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
    split_ifs
    · rw [eval_C, mul_comm]
    · rw [eval_zero, mul_comm]
  have hnum : deriv (fun t : ℝ ↦ (P t).eval (sortedRoots n (P 0) i)) 0
      = -RCLike.re ((Uᴴ * B * U) i i) * D := by
    rw [hsr]
    have hinner : HasDerivAt (fun t : ℝ ↦ ((t : 𝕜))) 1 0 := by
      simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := (0 : ℝ))
    have houter : HasDerivAt (fun s : 𝕜 ↦ q.eval s) ((derivative q).eval (((0 : ℝ) : 𝕜)))
        (((0 : ℝ) : 𝕜)) := q.hasDerivAt _
    have hcomp : HasDerivAt (fun t : ℝ ↦ algebraMap ℝ 𝕜 ((P t).eval (γ i)))
        ((derivative q).eval 0) 0 := by
      have hs := houter.scomp (0 : ℝ) hinner
      rw [one_smul] at hs
      simpa only [Function.comp_def, RCLike.ofReal_zero, hqval] using hs
    have hre : HasDerivAt (fun t : ℝ ↦ (P t).eval (γ i))
        (RCLike.re ((derivative q).eval 0)) 0 := by
      have hc := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      simpa only [Function.comp_def, RCLike.reCLM_apply, RCLike.ofReal_re] using hc
    rw [hre.deriv]
    have hDk : (∏ k ∈ univ.erase i, ((γ i : 𝕜) - (γ k : 𝕜))) = algebraMap ℝ 𝕜 D := by
      rw [hD, map_prod]
      exact prod_congr rfl fun k _ ↦ (map_sub (algebraMap ℝ 𝕜) _ _).symm
    have hq1 : (derivative q).eval 0 = -((Uᴴ * B * U) i i) * algebraMap ℝ 𝕜 D := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, hq,
        coeff_one_det_diagonal_add_X_smul, sum_eq_single i]
      · rw [Matrix.neg_apply, ← hDk]; ring
      · intro j _ hji
        rw [prod_eq_zero (mem_erase.2 ⟨hji.symm, mem_univ i⟩) (sub_self _), mul_zero]
      · simp
    have hre2 : RCLike.re (((Uᴴ * B * U) i i) * algebraMap ℝ 𝕜 D)
        = RCLike.re ((Uᴴ * B * U) i i) * D :=
      calc RCLike.re (((Uᴴ * B * U) i i) * algebraMap ℝ 𝕜 D)
          = RCLike.re ((algebraMap ℝ 𝕜 D) * ((Uᴴ * B * U) i i)) := by rw [mul_comm]
        _ = D * RCLike.re ((Uᴴ * B * U) i i) := RCLike.re_ofReal_mul D _
        _ = RCLike.re ((Uᴴ * B * U) i i) * D := mul_comm _ _
    rw [hq1, neg_mul, map_neg, hre2]
    ring
  rw [hden, hnum]
  field_simp

/-- For a Hermitian matrix whose characteristic polynomial is the complexification of a real
`P`, the sum of the squares of the ordered roots of `P` is the squared Frobenius norm of the
matrix. -/
theorem sum_sq_sortedRoots_eq_sum_normSq {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian)
    {P : ℝ[X]} (hP : P.map (algebraMap ℝ 𝕜) = M.charpoly) :
    ∑ i, sortedRoots n P i ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hcast : ∀ (m : ℕ) (f : Fin m → ℝ), algebraMap ℝ 𝕜 (∑ i, f i) = ∑ i, algebraMap ℝ 𝕜 (f i) :=
    fun m f ↦ map_sum (algebraMap ℝ 𝕜) f univ
  have hPr : P = rootPoly hM.eigenvalues :=
    Polynomial.map_injective _ (algebraMap ℝ 𝕜).injective
      (by rw [hP, hM.charpoly_eq, map_rootPoly, rootPoly])
  have hsum : ∑ i, sortedRoots n P i ^ 2 = ∑ i, hM.eigenvalues i ^ 2 := by
    rw [hPr, sortedRoots_rootPoly_comp_sort]
    exact Equiv.sum_comp (Tuple.sort hM.eigenvalues) fun i ↦ hM.eigenvalues i ^ 2
  refine (algebraMap ℝ 𝕜).injective ?_
  rw [hsum, hcast, hcast]
  have h1 : ∑ i, algebraMap ℝ 𝕜 (hM.eigenvalues i ^ 2) = (M * M).trace := by
    rw [← pow_two, hM.trace_pow_eq_sum_eigenvalues_pow 2]
    exact sum_congr rfl fun i _ ↦ map_pow (algebraMap ℝ 𝕜) _ 2
  have h2 : ∑ i, algebraMap ℝ 𝕜 (∑ j, ‖M i j‖ ^ 2) = (M * M).trace := by
    rw [← hcast, hM.sum_normSq_apply_eq_trace]
  rw [h1, h2]

/-! ### Trace and Frobenius identities -/

/-- The squared Frobenius norm of `Uᴴ B U` is the sum of its diagonal squares and its
off-diagonal energy. -/
theorem sum_sq_eq_diag_add_offDiagEnergy (U B : Matrix (Fin n) (Fin n) 𝕜) :
    ∑ i, ∑ j, ‖(Uᴴ * B * U) i j‖ ^ 2
      = ∑ i, ‖(Uᴴ * B * U) i i‖ ^ 2 + offDiagEnergy U B := by
  rw [offDiagEnergy, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (add_sum_erase _ _ (mem_univ i)).symm

/-- The off-diagonal energy is nonnegative. -/
theorem offDiagEnergy_nonneg (U B : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ offDiagEnergy U B :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The off-diagonal energy vanishes iff `Uᴴ B U` is diagonal. -/
theorem offDiagEnergy_eq_zero_iff (U B : Matrix (Fin n) (Fin n) 𝕜) :
    offDiagEnergy U B = 0 ↔ ∀ i j, i ≠ j → (Uᴴ * B * U) i j = 0 := by
  constructor
  · intro H i j hij
    have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).1 H i
      (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 j
      (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  · intro H
    exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ by
      rw [H i j (ne_of_mem_erase hj).symm, norm_zero, zero_pow two_ne_zero]

/-- Paper eq. (34): a Hermitian pencil whose off-diagonal energy in an eigenbasis of `A`
vanishes is simultaneously diagonalised, so the form it represents is the product of the `n`
real linear forms `x - yγᵢ - tzᵢ`, with `z` the (real) diagonal of `Uᴴ B U`. -/
theorem splitsIntoLines_of_offDiagEnergy_eq_zero (hB : B.IsHermitian)
    (hrep : RepresentsOver 𝕜 A B h) (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal fun i ↦ (γ i : 𝕜)) (h0 : offDiagEnergy U B = 0) :
    SplitsIntoLines n h := by
  have hBc : (Uᴴ * B * U).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hB
  set z : Fin n → ℝ := fun i ↦ RCLike.re ((Uᴴ * B * U) i i) with hz
  have hzd : Uᴴ * B * U = diagonal fun i ↦ (z i : 𝕜) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, hz]
      exact (RCLike.conj_eq_iff_re.1 (congrFun₂ hBc.eq i i)).symm
    · rw [(offDiagEnergy_eq_zero_iff U B).1 h0 i j hij, diagonal_apply_ne _ hij]
  refine ⟨γ, z, fun y t ↦ ?_⟩
  have hd : Uᴴ * (y • A + t • B) * U = diagonal fun i ↦ (((y • γ + t • z) i : ℝ) : 𝕜) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hdiag, hzd,
      ← diagonal_smul, diagonal_add]
    refine congrArg diagonal (funext fun i ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_add, RCLike.ofReal_mul,
      RCLike.real_smul_eq_coe_mul]
  exact Polynomial.map_injective _ (algebraMap ℝ 𝕜).injective
    (by rw [← hrep y t, charpoly_eq_map_rootPoly_of_conjTranspose_mul hU hd])

end RCLike

/-! ### The real symmetric case -/

variable {A B U : Matrix (Fin n) (Fin n) ℝ} {γ : Fin n → ℝ}

/-- A matrix diagonalised by an orthogonal `U` has characteristic polynomial `P_γ`. -/
theorem charpoly_eq_rootPoly_of_transpose_mul (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal γ) : A.charpoly = rootPoly γ := by
  rw [charpoly_eq_map_rootPoly_of_conjTranspose_mul (𝕜 := ℝ) (γ := γ)
      (by rwa [conjTranspose_eq_transpose_of_trivial])
      (by rwa [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_def]),
    Algebra.algebraMap_self, Polynomial.map_id]

/-- The ordered eigenvalues of a matrix diagonalised by an orthogonal `U` with monotone
diagonal `γ` are `γ`. -/
theorem sortedRoots_charpoly_eq (hU : Uᵀ * U = 1) (hdiag : Uᵀ * A * U = diagonal γ)
    (hγ : Monotone γ) : sortedRoots n A.charpoly = γ := by
  rw [charpoly_eq_rootPoly_of_transpose_mul hU hdiag, sortedRoots_rootPoly hγ]

/-- First-order perturbation of a simple eigenvalue (book, ch. 10): the velocity at `t = 0`
of the `i`-th ordered eigenvalue of `A + t B` is `(Uᵀ B U) i i`, for any orthogonal `U`
diagonalising `A` with strictly increasing diagonal `γ`. This is
`hasDerivAt_sortedRoots_of_map_eq_charpoly` at `𝕜 = ℝ`, where the real family is the pencil's
own characteristic polynomial. -/
theorem hasDerivAt_sortedRoots_charpoly_add_smul (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal γ) (hγ : StrictMono γ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ sortedRoots n (A + t • B).charpoly i) ((Uᵀ * B * U) i i) 0 := by
  have hUH : Uᴴ * U = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hdH : Uᴴ * A * U = diagonal fun i ↦ ((γ i : ℝ) : ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hdiag
  have key := hasDerivAt_sortedRoots_of_map_eq_charpoly (𝕜 := ℝ) (B := B)
    (P := fun t ↦ (A + t • B).charpoly)
    (fun t ↦ by rw [Algebra.algebraMap_self, Polynomial.map_id]) hUH hdH hγ i
  rwa [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] at key

/-- For symmetric `M`, the sum of the squared eigenvalues (the ordered roots of the
characteristic polynomial) is `tr (M²)`. -/
theorem sum_sq_sortedRoots_charpoly {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∑ i, sortedRoots n M.charpoly i ^ 2 = (M * M).trace := by
  rw [sum_sq_sortedRoots_eq_sum_normSq (isHermitian_iff_isSymm.2 hM)
      (by rw [Algebra.algebraMap_self, Polynomial.map_id]),
    hM.trace_mul_self]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

end FiniteFree
