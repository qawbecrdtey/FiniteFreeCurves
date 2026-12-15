module

public import FiniteFreeCurves.Score.Transport

@[expose] public section

/-!
# Hermite root vectors

The equality cases of Section 4 of the paper all have the same answer: the inputs are
*translated and positively scaled Hermite polynomials*. This file is the vocabulary in which
that answer is stated and manipulated (book, ch. 13):

  `IsHermiteRoots α τ ↔ ∃ m, P_α = taylor m H_{n,τ}`,

that is, `α` is the root vector of `H_{n,τ}` up to a translation. The heat parameter `τ` is part
of the predicate because the equality statements relate the parameters of the two inputs; for
`τ > 0` it is determined by `α`, being `Var(α)/(n-1)` (`IsHermiteRoots.variance_eq`).

Three descriptions are proved equivalent, or nearly so, and each is used somewhere:

* the definition, an identity of polynomials, is what the convolution and the heat flow act on
  (`isHermiteRoots_rootMap`, `isHermiteRoots_heatFlow`, `IsHermiteRoots.of_heatFlow` — the last
  is the *cancellation* of a heat step, possible because `heatOp n σ` is invertible with inverse
  `heatOp n (-σ)`, and it is what lets the equality case of entropy concavity read its
  conclusion off the flow at a single positive time);
* the explicit form `αᵢ = √τ · hᵢ(e i) + m`, with `h` the root vector of `H_{n,1}`
  (`isHermiteRoots_iff_exists`), reduces every statistic of `α` to the case `τ = 1` through the
  scaling, translation and permutation laws of `Score/Information.lean`: this is how the entropy
  and the entropy power of a Hermite root vector are computed;
* the *radial score* `s(α) = α°/(2τ)` (`IsHermiteRoots.score_eq_smul`, paper eq. (27)) and its
  converse (`isHermiteRoots_of_score_eq_smul`, paper eq. (52)) are the bridge to the geometry of
  `Curve/`: Corollary 1.3 produces a radial score, and the Hermite differential equation
  is what turns a radial score back into a heat polynomial.

The converse is the one proof with content, and it is `eq_heatPoly_of_forall_eval`. With `α`
centered and `P = P_α`, the radial condition says `P''(αᵢ) = 2c αᵢ P'(αᵢ)` at each root, so
`τ P'' - X P' + n P` with `τ = (2c)⁻¹` vanishes at all `n` distinct roots of `P`; its two
leading terms cancel, so it has degree `< n` and is therefore zero
(`Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`). That is the Hermite equation, whose
monic solution of degree `n` is `H_{n,τ}` (`eq_heatPoly_of_ode`, `Score/Hermite.lean`).

**Hypotheses.** `IsHermiteRoots α τ` says nothing useful for `τ < 0`, where `H_{n,τ}` has no
real roots and the predicate is simply false in degree `n ≥ 2`. Rather than assume positivity,
the statements below assume that `α` is simple — which is what the paper assumes anyway — and
derive `0 < τ` from it (`IsHermiteRoots.pos`). The statements that do carry `0 ≤ τ` or `0 < τ`
are the ones mentioning the root vector of `H_{n,τ}` itself, which is meaningless otherwise.

The definition of `IsHermiteRoots` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other
definition that a headline statement of `comparator/` mentions (that module says why); this file
develops it.
-/

open Polynomial Finset Real
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ} {τ σ : ℝ}

/-! ### The explicit form -/

/-- `P` of `√τ` times the root vector of `H_{n,1}` is `H_{n,τ}`: the shape
`isHermiteRoots_iff_exists` compares against. -/
theorem rootPoly_sqrt_smul_sortedRoots_heatPoly (hτ : 0 ≤ τ) :
    rootPoly (Real.sqrt τ • sortedRoots n (heatPoly n 1)) = heatPoly n τ := by
  rw [← sortedRoots_heatPoly_eq_smul hτ, rootPoly_sortedRoots_heatPoly hτ]

/-- The root vector of `H_{n,τ}` is a Hermite root vector, with shift `0`. -/
theorem isHermiteRoots_sortedRoots_heatPoly (hτ : 0 ≤ τ) :
    IsHermiteRoots (sortedRoots n (heatPoly n τ)) τ :=
  ⟨0, by rw [rootPoly_sortedRoots_heatPoly hτ, taylor_zero]⟩

/-- Paper eq. (49) unfolded: for `τ ≥ 0` a Hermite root vector is exactly a translate of a
permutation of `√τ` times the root vector of `H_{n,1}`. Every statistic of `α` is read off this
form through the scaling, translation and permutation laws of `Score/Information.lean`. -/
theorem isHermiteRoots_iff_exists (hτ : 0 ≤ τ) :
    IsHermiteRoots α τ ↔ ∃ (m : ℝ) (e : Equiv.Perm (Fin n)),
      α = (((Real.sqrt τ • sortedRoots n (heatPoly n 1)) ∘ e) · + m) := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← rootPoly_sqrt_smul_sortedRoots_heatPoly hτ, taylor_rootPoly] at hm
    obtain ⟨e, he⟩ := exists_comp_perm_of_rootPoly_eq hm
    refine ⟨-m, e, ?_⟩
    funext i
    rw [he]
    simp [sub_eq_add_neg]
  · rintro ⟨m, e, rfl⟩
    refine ⟨-m, ?_⟩
    rw [← rootPoly_sqrt_smul_sortedRoots_heatPoly hτ,
      ← rootPoly_comp_perm (Real.sqrt τ • sortedRoots n (heatPoly n 1)) e, taylor_rootPoly]
    congr 1
    funext i
    ring

/-- The root vector of `H_{n,1}` has pairwise distinct coordinates. -/
theorem injective_sortedRoots_heatPoly_one (n : ℕ) :
    Function.Injective (sortedRoots n (heatPoly n 1)) :=
  injective_sortedRoots_heatPoly one_pos

/-- A Hermite root vector with a positive parameter has pairwise distinct coordinates. -/
theorem IsHermiteRoots.injective (h : IsHermiteRoots α τ) (hτ : 0 < τ) :
    Function.Injective α := by
  obtain ⟨m, e, hα⟩ := (isHermiteRoots_iff_exists hτ.le).1 h
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  intro i j hij
  rw [hα] at hij
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, add_left_inj,
    mul_right_inj' hs] at hij
  exact e.injective (injective_sortedRoots_heatPoly_one n hij)

/-! ### The radial score -/

/-- Paper eq. (27) for an arbitrary Hermite root vector: the score is radial,
`s(α) = α°/(2τ)`. At a root `αᵢ + m` of `H = H_{n,τ}` the Hermite equation reads
`τ H'' = (αᵢ + m) H'`, and `H'` does not vanish there because `α` is simple; the resulting
identity `2τ s(α)ᵢ = αᵢ + m` sums to `0` over `i`, which identifies the shift `m` with `-ᾱ`. -/
theorem IsHermiteRoots.score_eq_smul (h : IsHermiteRoots α τ) (hα : Function.Injective α) :
    score α = (2 * τ)⁻¹ • Fintype.balance α := by
  obtain ⟨m, hm⟩ := h
  have hroot : ∀ i, (heatPoly n τ).eval (α i + m) = 0 := fun i ↦ by
    have h0 : (rootPoly α).eval (α i) = 0 := eval_rootPoly_self α i
    rwa [hm, taylor_eval] at h0
  have hderiv : ∀ i, (derivative (heatPoly n τ)).eval (α i + m) ≠ 0 := fun i ↦ by
    have h0 := eval_derivative_rootPoly_ne_zero hα i
    rwa [hm, derivative_taylor, taylor_eval] at h0
  have hode : ∀ i, τ * (derivative (derivative (heatPoly n τ))).eval (α i + m)
      = (α i + m) * (derivative (heatPoly n τ)).eval (α i + m) := fun i ↦ by
    have h0 := congrArg (fun p : ℝ[X] ↦ p.eval (α i + m)) (heatPoly_ode n τ)
    simp only [eval_add, eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul, eval_zero,
      hroot i, mul_zero, add_zero] at h0
    linarith
  have hsc : ∀ i, 2 * τ * score α i = α i + m := fun i ↦ by
    have hd := hderiv i
    have hs := score_eq_derivative_ratio hα i
    rw [hm, derivative_taylor, derivative_taylor, taylor_eval, taylor_eval] at hs
    rw [hs]
    field_simp
    linarith [hode i]
  have hsum : ∑ i, (α i + m) = 0 := by
    rw [← sum_congr rfl fun i (_ : i ∈ univ) ↦ hsc i, ← mul_sum, sum_score, mul_zero]
  funext i
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rcases eq_or_ne τ 0 with rfl | hτ
  · have hconst : ∀ j, α j = -m := fun j ↦ by
      have h0 := hsc j
      simp only [mul_zero, zero_mul] at h0
      linarith
    have hz : score α i = 0 := by
      rw [score_apply]
      exact sum_eq_zero fun j _ ↦ by rw [hconst i, hconst j, sub_self, inv_zero]
    simp [hz]
  · have hmean : (𝔼 j, α j) = -m := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      field_simp
      linarith
    rw [Pi.smul_apply, smul_eq_mul, Fintype.balance_apply, hmean, sub_neg_eq_add, ← hsc i]
    field_simp

/-- Paper eq. (52) at the level of polynomials: a monic polynomial with `n` distinct real roots
at which `P'' = 2c X P'` is the Hermite polynomial of parameter `(2c)⁻¹`. The combination
`(2c)⁻¹ P'' - X P' + n P` has degree `< n`, because the leading terms of `X P'` and `n P`
cancel, and it vanishes at the `n` roots, so it is zero — and that is the Hermite equation. -/
theorem eq_heatPoly_of_forall_eval (hn : 1 ≤ n) {ρ : Fin n → ℝ} (hρ : Function.Injective ρ)
    {c : ℝ} (hc : c ≠ 0)
    (h : ∀ i, (derivative (derivative (rootPoly ρ))).eval (ρ i)
      = 2 * c * ρ i * (derivative (rootPoly ρ)).eval (ρ i)) :
    rootPoly ρ = heatPoly n (2 * c)⁻¹ := by
  have h2c : (2 : ℝ) * c ≠ 0 := by simpa using hc
  have hdeg : (rootPoly ρ).natDegree = n := natDegree_rootPoly ρ
  refine eq_heatPoly_of_ode (rootPoly_monic ρ) hdeg ?_
  have hcoeff : ∀ m, n ≤ m →
      ((2 * c)⁻¹ • derivative (derivative (rootPoly ρ)) - X * derivative (rootPoly ρ)
        + (n : ℝ) • rootPoly ρ).coeff m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    have h1 : (derivative (derivative (rootPoly ρ))).coeff (k + 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_derivative, natDegree_derivative, hdeg]
      lia
    rw [coeff_add, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      h1, coeff_X_mul, coeff_derivative, smul_eq_mul, smul_eq_mul, mul_zero, zero_sub]
    rcases eq_or_lt_of_le hm with heq | hlt
    · have hc1 : (rootPoly ρ).coeff (k + 1) = 1 := by
        rw [← heq]
        exact coeff_rootPoly_self ρ
      have hnk : (n : ℝ) = (k : ℝ) + 1 := by rw [heq]; push_cast; ring
      rw [hc1, hnk]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hlt)]
      ring
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hρ (fun i ↦ ?_) ?_
  · have hP0 : (rootPoly ρ).eval (ρ i) = 0 := by
      rw [eval_rootPoly]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    simp only [eval_add, eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul, hP0, mul_zero,
      add_zero, h i]
    field_simp
    ring
  · rw [Fintype.card_fin]
    by_contra hcon
    have hQ0 := leadingCoeff_eq_zero.1 (hcoeff _ (not_lt.1 hcon))
    rw [hQ0, natDegree_zero] at hcon
    exact hcon hn

/-- Paper eq. (52): a radial score forces Hermite roots. Centering `α` changes neither side of
the radial condition, and `eq_heatPoly_of_forall_eval` applies to the centered vector. -/
theorem isHermiteRoots_of_score_eq_smul (hα : Function.Injective α) {c : ℝ} (hc : c ≠ 0)
    (h : score α = c • Fintype.balance α) : IsHermiteRoots α (2 * c)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [rootPoly, heatPoly_zero_left]⟩
  have hshift : Fintype.balance α = (α · + -(𝔼 i, α i)) := by
    funext i
    rw [Fintype.balance_apply]
    ring
  have hβinj : Function.Injective (Fintype.balance α) := by
    rw [hshift]
    exact fun i j hij ↦ hα (by simpa using hij)
  have hscβ : score (Fintype.balance α) = c • Fintype.balance α := by
    conv_lhs => rw [hshift]
    rw [score_add_const, h]
  have hβ : rootPoly (Fintype.balance α) = heatPoly n (2 * c)⁻¹ := by
    refine eq_heatPoly_of_forall_eval hn hβinj hc fun i ↦ ?_
    have hd : (derivative (rootPoly (Fintype.balance α))).eval (Fintype.balance α i) ≠ 0 :=
      eval_derivative_rootPoly_ne_zero hβinj i
    have hs := score_eq_derivative_ratio hβinj i
    have hcb : score (Fintype.balance α) i = c * Fintype.balance α i := by
      rw [congrFun hscβ i]
      rfl
    rw [hcb, eq_div_iff (by simpa using hd)] at hs
    linear_combination -hs
  refine ⟨-(𝔼 i, α i), ?_⟩
  have hbal : (α · - 𝔼 i, α i) = Fintype.balance α := by
    funext i
    rw [Fintype.balance_apply]
  have h1 : taylor (𝔼 i, α i) (rootPoly α) = heatPoly n (2 * c)⁻¹ := by
    rw [taylor_rootPoly, hbal, hβ]
  rw [← h1, taylor_taylor]
  simp

/-! ### The statistics of a Hermite root vector -/

/-- The centered squared norm of a Hermite root vector: `‖α°‖² = τ n (n-1)`. It is the radial
pairing `⟨α°, s(α)⟩ = C(n,2)` of paper eq. (51) read through the radial score. -/
theorem IsHermiteRoots.sum_sq_balance_eq (h : IsHermiteRoots α τ) (hα : Function.Injective α)
    (hτ : τ ≠ 0) : ∑ i, Fintype.balance α i ^ 2 = τ * n * ((n : ℝ) - 1) := by
  have h2 : (2 : ℝ) * τ ≠ 0 := by simpa using hτ
  have h1 := inner_balance_score hα
  rw [h.score_eq_smul hα] at h1
  have h3 : (2 * τ)⁻¹ * ∑ i, Fintype.balance α i ^ 2 = (n.choose 2 : ℝ) := by
    rw [← h1, mul_sum]
    exact sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  rw [Nat.cast_choose_two] at h3
  field_simp at h3
  linear_combination h3

/-- A Hermite root vector has positive parameter: its centered squared norm is positive and
equals `τ n (n-1)`. -/
theorem IsHermiteRoots.pos (h : IsHermiteRoots α τ) (hα : Function.Injective α) (hn : 2 ≤ n) :
    0 < τ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 < ∑ i, Fintype.balance α i ^ 2 := sum_sq_balance_pos hα hn
  rcases eq_or_ne τ 0 with rfl | hτ
  · have h1 := inner_balance_score hα
    rw [h.score_eq_smul hα] at h1
    simp only [mul_zero, inv_zero, Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero,
      sum_const_zero] at h1
    have h2 : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    linarith
  · have h1 := h.sum_sq_balance_eq hα hτ
    have hq : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    by_contra hcon
    push Not at hcon
    rw [mul_assoc] at h1
    linarith [mul_nonneg (neg_nonneg.2 hcon) hq.le]

/-- The variance of a Hermite root vector is `(n-1) τ`, as for the root vector of `H_{n,τ}`
itself (`variance_sortedRoots_heatPoly`). -/
theorem IsHermiteRoots.variance_eq (h : IsHermiteRoots α τ) (hα : Function.Injective α)
    (hτ : τ ≠ 0) (hn : 1 ≤ n) : variance α = ((n : ℝ) - 1) * τ := by
  have h1 := h.sum_sq_balance_eq hα hτ
  rw [sum_sq_balance] at h1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  field_simp at h1
  linear_combination h1

/-- The squared score norm of a Hermite root vector: `‖s(α)‖² = n(n-1)/(4τ)`. -/
theorem IsHermiteRoots.sum_sq_score_eq (h : IsHermiteRoots α τ) (hα : Function.Injective α) :
    ∑ i, score α i ^ 2 = (n : ℝ) * ((n : ℝ) - 1) / (4 * τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [h.score_eq_smul hα]
  · have h1 := h.sum_sq_balance_eq hα hτ
    rw [h.score_eq_smul hα]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, h1]
    field_simp
    ring

/-- `fisherInfo_sortedRoots_heatPoly` for an arbitrary Hermite root vector: `Φₙ = 1/((n-1)τ)`. -/
theorem IsHermiteRoots.fisherInfo_eq (h : IsHermiteRoots α τ) (hα : Function.Injective α)
    (hτ : 0 < τ) (hn : 2 ≤ n) : fisherInfo α = 1 / (((n : ℝ) - 1) * τ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [fisherInfo, h.sum_sq_score_eq hα]
  field_simp

/-- The entropy of a Hermite root vector is that of the root vector of `H_{n,1}` shifted by
`½ log τ`: paper eq. (54) applied to the dilation `√τ`. -/
theorem IsHermiteRoots.entropy_eq (h : IsHermiteRoots α τ) (hτ : 0 < τ) (hn : 2 ≤ n) :
    entropy α = entropy (sortedRoots n (heatPoly n 1)) + Real.log τ / 2 := by
  obtain ⟨m, e, hα⟩ := (isHermiteRoots_iff_exists hτ.le).1 h
  rw [hα, entropy_add_const, entropy_comp_perm,
    entropy_smul (Real.sqrt_ne_zero'.2 hτ) (injective_sortedRoots_heatPoly_one n) hn,
    Real.log_sqrt hτ.le]

/-- The entropy power of a Hermite root vector is `τ` times that of the root vector of
`H_{n,1}`: paper eq. (54) again, and the reason the parameters can be read off the entropy
powers in the equality case of the entropy-power inequality. -/
theorem IsHermiteRoots.entropyPower_eq (h : IsHermiteRoots α τ) (hτ : 0 ≤ τ) (hn : 2 ≤ n) :
    entropyPower α = τ * entropyPower (sortedRoots n (heatPoly n 1)) := by
  obtain ⟨m, e, hα⟩ := (isHermiteRoots_iff_exists hτ).1 h
  rw [hα, entropyPower_add_const, entropyPower_comp_perm, entropyPower_smul hn,
    Real.sq_sqrt hτ]

/-! ### Dilation, convolution, heat flow -/

/-- Dilating a Hermite root vector by `c ≥ 0` multiplies its parameter by `c²`. -/
theorem IsHermiteRoots.smul (h : IsHermiteRoots α τ) (hτ : 0 ≤ τ) {c : ℝ} (hc : 0 ≤ c) :
    IsHermiteRoots (c • α) (c ^ 2 * τ) := by
  obtain ⟨m, e, hα⟩ := (isHermiteRoots_iff_exists hτ).1 h
  refine (isHermiteRoots_iff_exists (by positivity)).2 ⟨c * m, e, ?_⟩
  funext i
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp only [hα, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  ring

/-- Dilation by a positive `c`, as an equivalence: `c α` is Hermite of parameter `τ` exactly
when `α` is Hermite of parameter `τ/c²`. This is how the weighted Fisher inequality strips the
weights `√λ` and `√(1-λ)` off its inputs (`Equality/WeightedFisher.lean`). -/
theorem isHermiteRoots_smul_iff {c : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (α : Fin n → ℝ) :
    IsHermiteRoots (c • α) τ ↔ IsHermiteRoots α (τ / c ^ 2) := by
  constructor
  · intro h
    have h1 := h.smul hτ (inv_nonneg.2 hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, inv_pow, inv_mul_eq_div] at h1
  · intro h
    have h1 := h.smul (by positivity) hc.le
    rwa [mul_div_cancel₀ _ (by positivity : (c : ℝ) ^ 2 ≠ 0)] at h1

/-- Paper eq. (26) in root-vector form: the convolution of two Hermite root vectors is a
Hermite root vector, with the parameters added. -/
theorem isHermiteRoots_rootMap (hα : IsHermiteRoots α τ) (hβ : IsHermiteRoots β σ) :
    IsHermiteRoots (rootMap α β) (τ + σ) := by
  obtain ⟨m₁, h₁⟩ := hα
  obtain ⟨m₂, h₂⟩ := hβ
  refine ⟨m₁ + m₂, ?_⟩
  rw [rootPoly_rootMap, h₁, h₂,
    taylor_conv_taylor _ _ (natDegree_heatPoly n τ).le (natDegree_heatPoly n σ).le,
    heatPoly_conv_heatPoly]

/-- The heat flow carries a Hermite root vector to a Hermite root vector, adding the elapsed
time to the parameter. -/
theorem isHermiteRoots_heatFlow (h : IsHermiteRoots α τ) (hσ : 0 ≤ σ) :
    IsHermiteRoots (heatFlow α σ) (τ + σ) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hop : heatOp n σ (heatPoly n τ) = heatPoly n (τ + σ) := by
    simp only [heatPoly]
    rw [heatOp_heatOp (by rw [natDegree_X_pow]; lia), add_comm σ τ]
  rw [rootPoly_heatFlow (realRooted_heatOp_rootPoly α hσ), hm, heatOp_taylor, hop]

/-- A heat step can be cancelled: if the flowed vector is Hermite with parameter `τ`, the
original one is Hermite with parameter `τ - σ`. The heat operator is invertible, with inverse
`heatOp n (-σ)`; this is what makes the equality case of entropy concavity readable at a single
positive time, with no limit `σ ↓ 0`. -/
theorem IsHermiteRoots.of_heatFlow {r : Fin n → ℝ} (h : IsHermiteRoots (heatFlow r σ) τ)
    (hσ : 0 ≤ σ) : IsHermiteRoots r (τ - σ) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [rootPoly_heatFlow (realRooted_heatOp_rootPoly r hσ)] at hm
  have h2 := congrArg (heatOp n (-σ)) hm
  rw [heatOp_heatOp (by rw [natDegree_rootPoly]; lia), neg_add_cancel, heatOp_zero,
    LinearMap.id_apply, heatOp_taylor] at h2
  have hop : heatOp n (-σ) (heatPoly n τ) = heatPoly n (τ - σ) := by
    simp only [heatPoly]
    rw [heatOp_heatOp (by rw [natDegree_X_pow]; lia), show -σ + τ = τ - σ by ring]
  rw [h2, hop]

end FiniteFree
