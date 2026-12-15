module

public import FiniteFreeCurves.Score.Def

@[expose] public section

/-!
# Fisher information, entropy, and entropy power

For a root vector `α : Fin n → ℝ` with pairwise distinct coordinates the paper's equations
(1)–(2) define (book, ch. 7)

  `Φₙ(P_α) = 4 / (n (n-1)²) · ‖s(α)‖²`,
  `χₙ(P_α) = (n (n-1))⁻¹ · ∑_{i ≠ j} log |αᵢ - αⱼ|`,
  `𝒩ₙ(P_α) = exp (2 χₙ(P_α))`,

the finite free Fisher information, entropy, and entropy power, and extend them to repeated
roots by `Φₙ = +∞`, `χₙ = -∞`, so that `1/Φₙ = 0` and `𝒩ₙ = 0` there. The normalizations make
the unit-variance Hermite polynomial have Fisher information `1` (`Score/HermiteRoots.lean`).

There is no `+∞` in `ℝ`, and `Real.log 0 = 0`, so the extension to repeated roots is made as
follows:

* `fisherInfo α` and `entropy α` are defined by the formulas above for every `α` and are
  meaningful only for injective `α`; their theorems carry that hypothesis;
* the two quantities the paper actually extends are the *reciprocal* Fisher information and the
  entropy power. The entropy power has a closed formula that is correct at the boundary with
  no case split: with `gapDisc α = ∏_{i ≠ j} |αᵢ - αⱼ|` the product of the root gaps, which is
  the discriminant `∏_{i<j} (αᵢ - αⱼ)²` of `P_α` and vanishes exactly at repeated roots,

    `entropyPower α = gapDisc α ^ (2 / (n (n-1)))`,

  because `exp (2χₙ) = exp ((2 / (n(n-1))) · log gapDisc)`, and Mathlib's real power `x ^ c`
  is `0` at `x = 0` for `c ≠ 0` (`entropyPower_eq_exp`, `entropyPower_eq_zero_iff`);
* the reciprocal Fisher information has no such formula and is defined by a case split,
  `invFisher α = if Function.Injective α then (fisherInfo α)⁻¹ else 0`.

The entropy is written with the sum over ordered pairs `i ≠ j` and the normalization
`(n(n-1))⁻¹`, rather than the paper's sum over `i < j` with `2/(n(n-1))`, so that the same
off-diagonal double sums `∑ i, ∑ j ∈ univ.erase i` as in the score appear and no order on the
index set is used; the two are equal since the summand is symmetric.

The second half of the file is the behaviour of the four quantities under the affine changes
`α ↦ c α` and `α ↦ α + a 1` (paper eq. (54) and the remark before Corollary 4.2):
`Φₙ` has degree `-2`, `χₙ` shifts by `log c`, `𝒩ₙ` has degree `2`, and all three are invariant
under translation and under permutations of the coordinates. The hypotheses are the minimal
ones: nothing on `c` where the formula makes both sides agree at `c = 0`, and `2 ≤ n` only
where the exponent `2 / (n(n-1))` has to be nonzero.

The definitions of `fisherInfo`, `invFisher`, `gapDisc` and `entropyPower` are made in
`FiniteFreeCurves/Vocabulary.lean`, with every other definition that a headline statement of
`comparator/` mentions (that module says why); this file develops them.
-/

open Polynomial Finset Real

namespace FiniteFree

variable {n : ℕ}

/-! ### Definitions -/

/-- Finite free entropy `χₙ(P_α) = (n(n-1))⁻¹ ∑_{i ≠ j} log |αᵢ - αⱼ|` (paper eq. (2)). -/
noncomputable def entropy (α : Fin n → ℝ) : ℝ :=
  (n * ((n : ℝ) - 1))⁻¹ * ∑ i, ∑ j ∈ univ.erase i, log |α i - α j|

/-! ### The gap product and the entropy -/

/-- The gap product is nonnegative. -/
theorem gapDisc_nonneg (α : Fin n → ℝ) : 0 ≤ gapDisc α :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _

/-- The gap product vanishes exactly at repeated roots. -/
theorem gapDisc_eq_zero_iff (α : Fin n → ℝ) : gapDisc α = 0 ↔ ¬ Function.Injective α := by
  rw [gapDisc, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩ hinj
    obtain ⟨j, hj, hij⟩ := prod_eq_zero_iff.1 hi
    exact ne_of_mem_erase hj (hinj (sub_eq_zero.1 (abs_eq_zero.1 hij)).symm)
  · intro hinj
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact ⟨i, mem_univ i, prod_eq_zero (mem_erase.2 ⟨hne.symm, mem_univ j⟩) (by simp [hij])⟩

/-- The gap product of a simple root vector is positive. -/
theorem gapDisc_pos {α : Fin n → ℝ} (hα : Function.Injective α) : 0 < gapDisc α :=
  lt_of_le_of_ne (gapDisc_nonneg α) fun h ↦ (gapDisc_eq_zero_iff α).1 h.symm hα

/-- The entropy is the logarithm of the discriminant (the paper's remark in the proof of
Corollary 6.4): `χₙ(P_α) = log (gapDisc α) / (n(n-1))`. -/
theorem entropy_eq_log_gapDisc {α : Fin n → ℝ} (hα : Function.Injective α) :
    entropy α = log (gapDisc α) / (n * ((n : ℝ) - 1)) := by
  have hne : ∀ i, ∀ j ∈ univ.erase i, |α i - α j| ≠ 0 := fun i j hj ↦
    abs_ne_zero.2 (sub_ne_zero.2 (hα.ne (ne_of_mem_erase hj).symm))
  rw [entropy, gapDisc, log_prod (fun i _ ↦ prod_ne_zero_iff.2 (hne i)), inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun i _ ↦ (log_prod (hne i)).symm

/-- In degree `n ≤ 1` the entropy vanishes: there is no pair of roots, so the sum is empty.
This is the analogue of `fisherInfo_of_le_one`, and it is why the entropy concavity inequality
needs no hypothesis on `n` (`Equality/EntropyConcavity.lean`): below degree two all three of
its terms are `0`. -/
theorem entropy_of_le_one (hn : n ≤ 1) (α : Fin n → ℝ) : entropy α = 0 := by
  match n, hn, α with
  | 0, _, α => simp [entropy]
  | 1, _, α => simp [entropy]

/-- The entropy is continuous at a simple root vector: away from a collision every summand
`log |αᵢ - αⱼ|` is. This is the only analytic property of the entropy that the entropy
concavity argument needs, and it is used at the two degenerate ends of the heat flow
(`Equality/EntropyConcavity.lean`). -/
theorem continuousAt_entropy {α : Fin n → ℝ} (hα : Function.Injective α) :
    ContinuousAt (entropy : (Fin n → ℝ) → ℝ) α := by
  refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j hj ↦ ?_)
  have hne : |α i - α j| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (hα.ne (ne_of_mem_erase hj).symm))
  exact (((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt).abs).log hne

/-- The entropy power is `exp (2 χₙ)` at simple root vectors. No hypothesis on `n`: for
`n ≤ 1` both sides are `1`. -/
theorem entropyPower_eq_exp {α : Fin n → ℝ} (hα : Function.Injective α) :
    entropyPower α = exp (2 * entropy α) := by
  rw [entropyPower, rpow_def_of_pos (gapDisc_pos hα), entropy_eq_log_gapDisc hα]
  congr 1
  ring

/-- The entropy power is nonnegative. -/
theorem entropyPower_nonneg (α : Fin n → ℝ) : 0 ≤ entropyPower α :=
  rpow_nonneg (gapDisc_nonneg α) _

/-- For `n ≥ 2`, the entropy power vanishes exactly at repeated roots. -/
theorem entropyPower_eq_zero_iff {α : Fin n → ℝ} (hn : 2 ≤ n) :
    entropyPower α = 0 ↔ ¬ Function.Injective α := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (2 : ℝ) / (n * ((n : ℝ) - 1)) ≠ 0 :=
    div_ne_zero two_ne_zero (mul_pos (by linarith) (by linarith)).ne'
  rw [entropyPower, rpow_eq_zero_iff_of_nonneg (gapDisc_nonneg α), gapDisc_eq_zero_iff,
    and_iff_left h]

/-- The entropy power of a simple root vector of degree at least two is positive: the companion
of `gapDisc_pos` and `fisherInfo_pos`. -/
theorem entropyPower_pos {α : Fin n → ℝ} (hn : 2 ≤ n) (hα : Function.Injective α) :
    0 < entropyPower α :=
  lt_of_le_of_ne (entropyPower_nonneg α) fun h ↦ (entropyPower_eq_zero_iff hn).1 h.symm hα

/-! ### The Fisher information and its reciprocal -/

/-- The Fisher information is nonnegative. -/
theorem fisherInfo_nonneg (α : Fin n → ℝ) : 0 ≤ fisherInfo α :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The normalising constant `4 / (n (n-1)²)` of the Fisher information is positive as soon as
`2 ≤ n`; below that it is `4/0 = 0`. -/
theorem fisherInfo_const_pos (hn : 2 ≤ n) : (0 : ℝ) < 4 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos four_pos (mul_pos (by linarith) (pow_pos (by linarith) 2))

/-- A linear combination of Fisher informations is the normalising constant times the same
combination of squared score norms. With `fisherInfo_const_pos` it turns any relation between
Fisher informations into the same relation between squared score norms, and back
(`Equality/WeightedFisher.lean`), so that the constant is named in one place only; the
reciprocal analogue is `invFisher_of_injective_eq_mul_inv`. -/
theorem mul_fisherInfo_add_mul_fisherInfo (a b : ℝ) (α β : Fin n → ℝ) :
    a * fisherInfo α + b * fisherInfo β = 4 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) *
      (a * ∑ i, score α i ^ 2 + b * ∑ i, score β i ^ 2) := by
  rw [fisherInfo, fisherInfo]
  ring

/-- The Fisher information of a simple root vector with at least two coordinates is positive,
because its score is nonzero (`score_ne_zero`). -/
theorem fisherInfo_pos {α : Fin n → ℝ} (hα : Function.Injective α) (hn : 2 ≤ n) :
    0 < fisherInfo α :=
  mul_pos (fisherInfo_const_pos hn) (sum_sq_score_pos hα hn)

/-- In degree `n ≤ 1` the Fisher information vanishes: there is no pair of roots, so the score
is `0`, and the normalising constant `4 / (n (n-1)²)` is `4 / 0 = 0` as well. This is the
degenerate end of `fisherInfo_pos`, and it is why the Stam inequality needs no hypothesis on
`n`: for `n ≤ 1` all three of its terms are `0`. -/
theorem fisherInfo_of_le_one (hn : n ≤ 1) (α : Fin n → ℝ) : fisherInfo α = 0 := by
  match n, hn, α with
  | 0, _, α => simp [fisherInfo]
  | 1, _, α => simp [fisherInfo]

/-- The reciprocal Fisher information at a simple root vector. -/
theorem invFisher_of_injective {α : Fin n → ℝ} (hα : Function.Injective α) :
    invFisher α = (fisherInfo α)⁻¹ := by
  rw [invFisher, ite_eq_left hα]

/-- The reciprocal Fisher information vanishes at repeated roots. -/
theorem invFisher_of_not_injective {α : Fin n → ℝ} (hα : ¬ Function.Injective α) :
    invFisher α = 0 := by
  rw [invFisher, ite_eq_right hα]

/-- In degree `n ≤ 1` the reciprocal Fisher information vanishes, by `fisherInfo_of_le_one`
and `0⁻¹ = 0`. -/
theorem invFisher_of_le_one (hn : n ≤ 1) (α : Fin n → ℝ) : invFisher α = 0 := by
  by_cases hα : Function.Injective α
  · rw [invFisher_of_injective hα, fisherInfo_of_le_one hn, inv_zero]
  · exact invFisher_of_not_injective hα

/-- At a simple root vector the reciprocal Fisher information is the fixed multiple
`n(n-1)²/4` of `‖s(α)‖⁻²` (positive as soon as `2 ≤ n`, and `0` below, where both sides
vanish). Comparing reciprocal Fisher informations is therefore comparing
reciprocal squared score norms, which is how the Stam inequality is assembled
(`Curve/Stam.lean`). -/
theorem invFisher_of_injective_eq_mul_inv {α : Fin n → ℝ} (hα : Function.Injective α) :
    invFisher α = (n : ℝ) * ((n : ℝ) - 1) ^ 2 / 4 * (∑ i, score α i ^ 2)⁻¹ := by
  rw [invFisher_of_injective hα, fisherInfo, mul_inv, inv_div]

/-- The reciprocal Fisher information is nonnegative. -/
theorem invFisher_nonneg (α : Fin n → ℝ) : 0 ≤ invFisher α := by
  rw [invFisher]
  split_ifs
  · exact inv_nonneg.2 (fisherInfo_nonneg α)
  · exact le_rfl

/-! ### Scaling and translation (paper eq. (54)) -/

/-- The Fisher information has degree `-2`. No hypothesis on `c`. -/
theorem fisherInfo_smul (c : ℝ) (α : Fin n → ℝ) : fisherInfo (c • α) = c⁻¹ ^ 2 * fisherInfo α := by
  simp only [fisherInfo, score_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  ring

/-- The Fisher information is invariant under translation. -/
theorem fisherInfo_add_const (a : ℝ) (α : Fin n → ℝ) : fisherInfo (α · + a) = fisherInfo α := by
  rw [fisherInfo, fisherInfo, score_add_const]

/-- The Fisher information does not depend on the order of the coordinates. -/
theorem fisherInfo_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    fisherInfo (α ∘ σ) = fisherInfo α := by
  rw [fisherInfo, fisherInfo, score_comp_perm]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ score α i ^ 2

/-- The gap product has degree `n (n-1)`, the number of ordered pairs `i ≠ j`. -/
theorem gapDisc_smul (c : ℝ) (α : Fin n → ℝ) :
    gapDisc (c • α) = |c| ^ (n * (n - 1)) * gapDisc α := by
  simp only [gapDisc, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, prod_mul_distrib,
    prod_const, card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm (n - 1) n]

/-- The gap product is invariant under translation. -/
theorem gapDisc_add_const (a : ℝ) (α : Fin n → ℝ) : gapDisc (α · + a) = gapDisc α := by
  simp only [gapDisc, add_sub_add_right_eq_sub]

/-- The gap product does not depend on the order of the coordinates. -/
theorem gapDisc_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    gapDisc (α ∘ σ) = gapDisc α := by
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  exact Equiv.prod_comp_erase σ i fun j ↦ |α (σ i) - α j|

/-- The entropy shifts by `log c` under dilation by `c ≠ 0` (`log` is even, so the sign of
`c` does not matter). -/
theorem entropy_smul {c : ℝ} (hc : c ≠ 0) {α : Fin n → ℝ} (hα : Function.Injective α)
    (hn : 2 ≤ n) : entropy (c • α) = entropy α + log c := by
  have hlog : ∀ i, ∀ j ∈ univ.erase i, log |c * (α i - α j)| = log |c| + log |α i - α j| :=
    fun i j hj ↦ by
      rw [abs_mul, log_mul (abs_ne_zero.2 hc)
        (abs_ne_zero.2 (sub_ne_zero.2 (hα.ne (ne_of_mem_erase hj).symm)))]
  simp only [entropy, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  rw [sum_congr rfl fun i _ ↦ sum_congr rfl (hlog i)]
  simp only [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, log_abs]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia), Nat.cast_one]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≠ 0 := by positivity
  have h3 : (n : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < n - 1).ne'
  rw [h1]
  field_simp
  ring

/-- The entropy is invariant under translation. -/
theorem entropy_add_const (a : ℝ) (α : Fin n → ℝ) : entropy (α · + a) = entropy α := by
  simp only [entropy, add_sub_add_right_eq_sub]

/-- The entropy does not depend on the order of the coordinates. -/
theorem entropy_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    entropy (α ∘ σ) = entropy α := by
  rw [entropy, entropy]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  exact Equiv.sum_comp_erase σ i fun j ↦ log |α (σ i) - α j|

/-- The entropy power has degree `2`. No hypothesis on `c`: at `c = 0` both sides vanish, since
`0 • α` has repeated coordinates when `n ≥ 2`. -/
theorem entropyPower_smul (hn : 2 ≤ n) (c : ℝ) (α : Fin n → ℝ) :
    entropyPower (c • α) = c ^ 2 * entropyPower α := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by lia), Nat.cast_one]
  have h2 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [entropyPower, entropyPower, gapDisc_smul,
    mul_rpow (pow_nonneg (abs_nonneg c) _) (gapDisc_nonneg α), ← rpow_natCast,
    ← rpow_mul (abs_nonneg c), h1, mul_div_cancel₀ _ h2, rpow_two, sq_abs]

/-- The entropy power is invariant under translation. -/
theorem entropyPower_add_const (a : ℝ) (α : Fin n → ℝ) :
    entropyPower (α · + a) = entropyPower α := by
  rw [entropyPower, entropyPower, gapDisc_add_const]

/-- The entropy power does not depend on the order of the coordinates. -/
theorem entropyPower_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    entropyPower (α ∘ σ) = entropyPower α := by
  rw [entropyPower, entropyPower, gapDisc_comp_perm]

end FiniteFree
