module

public import FiniteFreeCurves.Polynomial.RootVector
public import FiniteFreeCurves.Polynomial.Statistics
public import ToMathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# The score vector

For a root vector `α : Fin n → ℝ` the paper's equation (1) defines the score

  `s(α)ᵢ = ∑_{j ≠ i} 1 / (αᵢ - αⱼ)`,

the total force on the `i`-th of `n` unit charges on a line repelling each other with the
logarithmic potential (book, ch. 7). Here it is `FiniteFree.score α`.

The definition is total: Lean's `0⁻¹ = 0` makes `score α` a vector for every `α`, but it is the
paper's score only when the coordinates of `α` are pairwise distinct, and every statement that
uses the values of the score carries the hypothesis `Function.Injective α`. The exceptions are the
identities that hold because both sides are the same sum: the coordinates of the score add up
to zero (`sum_score`, the reason score vectors lie in the separately centered space of the
root map), and the score is invariant under translation, homogeneous of degree `-1` under
dilation (`score_smul`, with no hypothesis on the scale factor, since both sides vanish at `0`),
and covariant under permutations of the coordinates.

The two facts about the score that the paper uses again and again are proved here:

* the score can be read off the polynomial `P_α` alone (book, ch. 7): at a simple root,
  `s(α)ᵢ = P_α''(αᵢ) / (2 P_α'(αᵢ))` (`score_eq_derivative_ratio`). This is how the Hermite
  differential equation turns into the radial score identity (paper eq. (27)), how a radial
  score turns into a differential equation (paper eq. (52)), and how the velocity of a root
  under the heat flow is computed (paper Appendix A);
* the radial pairing, paper eq. (51): `⟨α, s(α)⟩ = ⟨α°, s(α)⟩ = n(n-1)/2` (`inner_score_self`,
  `inner_balance_score`), the reason the score of a simple root vector is never zero
  (`score_ne_zero`) and the Fisher information positive.

Both are sum manipulations over the off-diagonal pairs `(i, j)`, `j ≠ i`, written throughout
as `∑ i, ∑ j ∈ univ.erase i`; the swap `(i, j) ↦ (j, i)` is `Finset.sum_comm'`.

The definition of `score` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other definition
that a headline statement of `comparator/` mentions (that module says why); this file develops it.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ}

/-- The defining sum of the score. -/
theorem score_apply (α : Fin n → ℝ) (i : Fin n) :
    score α i = ∑ j ∈ univ.erase i, (α i - α j)⁻¹ :=
  rfl

/-! ### Identities that need no hypothesis -/

/-- The coordinates of the score add up to zero: the summand is antisymmetric in `(i, j)`. -/
theorem sum_score (α : Fin n → ℝ) : ∑ i, score α i = 0 := by
  have h : ∑ i, score α i = -∑ i, score α i := by
    calc ∑ i, score α i = ∑ i, ∑ j ∈ univ.erase i, (α i - α j)⁻¹ := rfl
      _ = ∑ j, ∑ i ∈ univ.erase j, (α i - α j)⁻¹ := Finset.sum_comm' (by simp [eq_comm])
      _ = ∑ j, ∑ i ∈ univ.erase j, -(α j - α i)⁻¹ :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [neg_inv, neg_sub]
      _ = -∑ i, score α i := by simp [score, sum_neg_distrib]
  linarith

/-- The score is invariant under translation. -/
theorem score_add_const (a : ℝ) (α : Fin n → ℝ) : score (α · + a) = score α := by
  funext i
  simp only [score_apply, add_sub_add_right_eq_sub]

/-- The score is homogeneous of degree `-1`. No hypothesis on `c`: at `c = 0` both sides are
`0`. -/
theorem score_smul (c : ℝ) (α : Fin n → ℝ) : score (c • α) = c⁻¹ • score α := by
  funext i
  simp only [score, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_inv, mul_sum]

/-- The score is covariant under permutations of the coordinates. -/
theorem score_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    score (α ∘ σ) = score α ∘ σ := by
  funext i
  simp only [Function.comp, score_apply]
  exact Equiv.sum_comp_erase σ i fun j ↦ (α (σ i) - α j)⁻¹

/-! ### The score from the polynomial -/

/-- At a simple root `αᵢ`, `P_α'(αᵢ) = ∏_{j ≠ i} (αᵢ - αⱼ)` does not vanish. -/
theorem eval_derivative_rootPoly_ne_zero {α : Fin n → ℝ} (hα : Function.Injective α)
    (i : Fin n) : (derivative (rootPoly α)).eval (α i) ≠ 0 := by
  rw [eval_derivative_rootPoly]
  exact prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 (hα.ne (ne_of_mem_erase hj).symm)

/-- The score is `P'' / (2 P')` at the roots (book, ch. 7). -/
theorem score_eq_derivative_ratio {α : Fin n → ℝ} (hα : Function.Injective α) (i : Fin n) :
    score α i = (derivative (derivative (rootPoly α))).eval (α i) /
      (2 * (derivative (rootPoly α)).eval (α i)) := by
  -- split off the factor `X - αᵢ`: `P_α = (X - αᵢ) Q` with `Q = ∏_{j ≠ i} (X - αⱼ)`
  set Q : ℝ[X] := ∏ j ∈ univ.erase i, (X - C (α j)) with hQ
  have hPQ : rootPoly α = (X - C (α i)) * Q := (mul_prod_erase _ _ (mem_univ i)).symm
  have hQa : Q.eval (α i) = ∏ j ∈ univ.erase i, (α i - α j) := by simp [hQ, eval_prod]
  have hQa0 : Q.eval (α i) ≠ 0 := by
    rw [hQa, ← eval_derivative_rootPoly α i]
    exact eval_derivative_rootPoly_ne_zero hα i
  -- `P'(αᵢ) = Q(αᵢ)` and `P''(αᵢ) = 2 Q'(αᵢ)`
  have hP' : (derivative (rootPoly α)).eval (α i) = Q.eval (α i) := by
    rw [hPQ, derivative_mul]
    simp
  have hP'' : (derivative (derivative (rootPoly α))).eval (α i) =
      2 * (derivative Q).eval (α i) := by
    rw [hPQ, derivative_mul, derivative_add, derivative_mul, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one, zero_mul,
      one_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, add_zero]
    ring
  -- `Q'(αᵢ) / Q(αᵢ)` is the logarithmic derivative `∑_{j ≠ i} (αᵢ - αⱼ)⁻¹`
  have hQ' : (derivative Q).eval (α i) = score α i * Q.eval (α i) := by
    rw [hQ, derivative_prod_finset, eval_finsetSum, score_apply, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [eval_mul, eval_prod, hQa, ← mul_prod_erase _ (fun k ↦ α i - α k) hj]
    have : α i - α j ≠ 0 := sub_ne_zero.2 (hα.ne (ne_of_mem_erase hj).symm)
    simp [this]
  rw [hP'', hP', hQ']
  field_simp

/-! ### The radial pairing -/

/-- Paper eq. (51): `⟨α, s(α)⟩ = n (n - 1) / 2`, by pairing `(i, j)` with `(j, i)`. -/
theorem inner_score_self {α : Fin n → ℝ} (hα : Function.Injective α) :
    ∑ i, α i * score α i = (n.choose 2 : ℝ) := by
  have key : ∀ i j, j ≠ i → α i * (α i - α j)⁻¹ + α j * (α j - α i)⁻¹ = 1 := by
    intro i j hij
    have : α i - α j ≠ 0 := sub_ne_zero.2 (hα.ne hij.symm)
    have : α j - α i ≠ 0 := sub_ne_zero.2 (hα.ne hij)
    field_simp
    ring
  have h2 : 2 * ∑ i, α i * score α i = ∑ i : Fin n, ∑ j ∈ univ.erase i, (1 : ℝ) := by
    calc 2 * ∑ i, α i * score α i
        = ∑ i, ∑ j ∈ univ.erase i, α i * (α i - α j)⁻¹ +
            ∑ i, ∑ j ∈ univ.erase i, α i * (α i - α j)⁻¹ := by
          rw [two_mul]
          simp only [score_apply, mul_sum]
      _ = ∑ i, ∑ j ∈ univ.erase i, α i * (α i - α j)⁻¹ +
            ∑ i, ∑ j ∈ univ.erase i, α j * (α j - α i)⁻¹ := by
          congr 1
          exact Finset.sum_comm' (by simp [eq_comm])
      _ = ∑ i, ∑ j ∈ univ.erase i, (α i * (α i - α j)⁻¹ + α j * (α j - α i)⁻¹) := by
          simp [sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j ∈ univ.erase i, (1 : ℝ) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ key i j (ne_of_mem_erase hj)
  have h3 : ∑ i : Fin n, ∑ j ∈ univ.erase i, (1 : ℝ) = n * ((n - 1 : ℕ) : ℝ) := by
    simp [card_erase_of_mem]
  rcases n with _ | m
  · simp
  · rw [Nat.cast_choose_two]
    push_cast at h3 ⊢
    linarith

/-- Paper eq. (51), centered form: `⟨α°, s(α)⟩ = ⟨α, s(α)⟩`, since `∑ s(α)ᵢ = 0`. -/
theorem inner_balance_score {α : Fin n → ℝ} (hα : Function.Injective α) :
    ∑ i, Fintype.balance α i * score α i = (n.choose 2 : ℝ) := by
  simp [Fintype.balance_apply, sub_mul, sum_sub_distrib, ← mul_sum, sum_score,
    inner_score_self hα]

/-- The score of a simple root vector with at least two coordinates is nonzero. -/
theorem score_ne_zero {α : Fin n → ℝ} (hα : Function.Injective α) (hn : 2 ≤ n) :
    score α ≠ 0 := by
  intro h
  have h0 : (n.choose 2 : ℝ) = 0 := by simpa [h] using (inner_score_self hα).symm
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  norm_cast at h0
  lia

/-- The squared norm `‖s(α)‖² = ∑ᵢ s(α)ᵢ²` of the score of a simple root vector with at least
two coordinates is positive. It is the quantity the Fisher information and the Stam inequality
are built from (`Score/Information.lean`, `Curve/Stam.lean`). -/
theorem sum_sq_score_pos {α : Fin n → ℝ} (hα : Function.Injective α) (hn : 2 ≤ n) :
    0 < ∑ i, score α i ^ 2 :=
  Fintype.sum_sq_pos_of_ne_zero (score_ne_zero hα hn)

end FiniteFree
