module

public import FiniteFreeCurves.Convolution.Derivative
public import ToMathlib.Algebra.Polynomial.Coeff

import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# The differential symbol, associativity, and the frozen operator

To a polynomial `p` of degree `≤ n` the paper's Appendix A attaches the *differential symbol*
(paper eq. (108); book, ch. 4)

  `𝒟_p(z) = ∑ₖ p.coeff (n - k) / (n)ₖ · zᵏ`,  `(n)ₖ = n (n-1) ⋯ (n-k+1)`,

so that `p = 𝒟_p(∂) Xⁿ`, because `∂ᵏ Xⁿ = (n)ₖ Xⁿ⁻ᵏ`. Its point is that it turns the
convolution into multiplication truncated at degree `n`:

  `𝒟_{p ⊞[n] q} ≡ 𝒟_p 𝒟_q  (mod z^{n+1})`   (`coeff_symbol_conv`),

a one-line check on the weights, since `(n)ₖ / ((n)ᵢ (n)ⱼ)` is exactly the weight of the
coefficient formula when `i + j = k`. Multiplication of polynomials is associative, and
`p ↦ 𝒟_p` is injective on polynomials of degree `≤ n` (`eq_of_symbol_eq`), so `⊞[n]` is
associative (`conv_assoc`) without any triple sum.

The second half of the file packages the differential-operator form of paper eq. (64), proved
in `Convolution/Def.lean` as `conv_eq_sum_iterate_derivative`, as an element of
`Module.End K K[X]`: the *frozen operator* `frozen n q = 𝒟_q(∂) = ∑ₖ q.coeff (n-k)/(n)ₖ · ∂ᵏ`,
with `frozen n q p = p ⊞[n] q` for `p` of degree `≤ n` (`frozen_apply`). Being a polynomial in
`∂`, it commutes with `∂` (`derivative_frozen`), and on polynomials of degree `≤ n - 1` it is
the convolution of degree `n - 1` with the normalized derivative `q' / n` (`frozen_succ_apply`,
paper eq. (65), from `conv_succ` in `Convolution/Derivative.lean`).

Everything is over an arbitrary field of characteristic zero, like the convolution itself.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The symbol -/

/-- The differential symbol `𝒟_p(z) = ∑ₖ p.coeff (n-k) / (n)ₖ · zᵏ` (paper eq. (108)). -/
noncomputable def symbol (n : ℕ) (p : K[X]) : K[X] :=
  ∑ k ∈ range (n + 1), (p.coeff (n - k) / (n.descFactorial k : K)) • X ^ k

omit [CharZero K] in
/-- The coefficients of the symbol below degree `n`. -/
theorem coeff_symbol_of_le (p : K[X]) {k : ℕ} (hk : k ≤ n) :
    (symbol n p).coeff k = p.coeff (n - k) / (n.descFactorial k : K) := by
  simp [symbol, sum_ite_eq, hk]

omit [CharZero K] in
/-- The symbol has no coefficients above degree `n`. -/
theorem coeff_symbol_eq_zero_of_lt (p : K[X]) {k : ℕ} (hk : n < k) : (symbol n p).coeff k = 0 := by
  simp [symbol, sum_ite_eq, show ¬ k ≤ n by lia]

/-- Two polynomials of degree `≤ n` with the same symbol are equal: `p ↦ 𝒟_p` is injective on
polynomials of degree `≤ n`. -/
theorem eq_of_symbol_eq {p q : K[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : symbol n p = symbol n q) : p = q := by
  ext m
  rcases le_or_gt m n with hm | hm
  · have hk := congrArg (fun s : K[X] ↦ s.coeff (n - m)) h
    simp only [coeff_symbol_of_le _ (n.sub_le m), Nat.sub_sub_self hm] at hk
    refine (div_left_inj₀ ?_).mp hk
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by lia))
  · rw [coeff_eq_zero_of_natDegree_lt (by lia), coeff_eq_zero_of_natDegree_lt (by lia)]

/-- Paper Appendix A: `𝒟_{p ⊞[n] q} ≡ 𝒟_p 𝒟_q (mod z^{n+1})`. -/
theorem coeff_symbol_conv (p q : K[X]) {k : ℕ} (hk : k ≤ n) :
    (symbol n (p ⊞[n] q)).coeff k = (symbol n p * symbol n q).coeff k := by
  rw [coeff_symbol_of_le _ hk, coeff_conv _ _ hk, coeff_mul, sum_div]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rw [coeff_symbol_of_le _ (by lia), coeff_symbol_of_le _ (by lia), convWeight, ← hij]
  have h1 : ((n - ij.1).factorial : K) * n.descFactorial ij.1 = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show ij.1 ≤ n by lia)
  have h2 : ((n - ij.2).factorial : K) * n.descFactorial ij.2 = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show ij.2 ≤ n by lia)
  have h3 : ((n - (ij.1 + ij.2)).factorial : K) * n.descFactorial (ij.1 + ij.2) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show ij.1 + ij.2 ≤ n by lia)
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hd1 : (n.descFactorial ij.1 : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by lia))
  have hd2 : (n.descFactorial ij.2 : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by lia))
  have hd3 : (n.descFactorial (ij.1 + ij.2) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by lia))
  have hf1 : ((n - ij.1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n - ij.2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((n - (ij.1 + ij.2)).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linear_combination (p.coeff (n - ij.1) * q.coeff (n - ij.2)) *
    ((n.descFactorial ij.2 : K) * (n - ij.2).factorial * h1 + (n.factorial : K) * h2 -
      (n.factorial : K) * h3)

/-- Associativity of `⊞[n]` (paper Appendix A), transported through the symbol from the
associativity of polynomial multiplication. -/
theorem conv_assoc (p q r : K[X]) : (p ⊞[n] q) ⊞[n] r = p ⊞[n] (q ⊞[n] r) := by
  refine eq_of_symbol_eq (natDegree_conv_le _ _) (natDegree_conv_le _ _) ?_
  ext k
  obtain hk | hk := le_or_gt k n
  · rw [coeff_symbol_conv _ _ hk, coeff_symbol_conv _ _ hk,
      coeff_mul_eq_of_coeff_eq (fun i hi ↦ coeff_symbol_conv p q (hi.trans hk)) fun _ _ ↦ rfl,
      coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_symbol_conv q r (hj.trans hk),
      mul_assoc]
  · rw [coeff_symbol_eq_zero_of_lt _ hk, coeff_symbol_eq_zero_of_lt _ hk]

/-! ### The frozen operator -/

/-- The frozen operator `T_q = 𝒟_q(∂) = ∑ₖ q.coeff (n-k)/(n)ₖ · ∂ᵏ` (paper eq. (64)), as a
linear endomorphism of `K[X]`. -/
noncomputable def frozen (n : ℕ) (q : K[X]) : K[X] →ₗ[K] K[X] :=
  ∑ k ∈ range (n + 1), (q.coeff (n - k) / (n.descFactorial k : K)) • (derivative ^ k)

omit [CharZero K] in
/-- `T_q` is the symbol of `q` evaluated at `∂`. -/
theorem frozen_eq_sum_coeff_symbol (n : ℕ) (q : K[X]) :
    frozen n q = ∑ k ∈ range (n + 1), (symbol n q).coeff k • (derivative ^ k) :=
  sum_congr rfl fun k hk ↦ by
    rw [coeff_symbol_of_le _ (by rw [mem_range] at hk; lia)]

/-- Paper eq. (64): `T_q p = p ⊞[n] q` for `p` of degree `≤ n`. -/
theorem frozen_apply {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    frozen n q p = p ⊞[n] q := by
  rw [conv_eq_sum_iterate_derivative hp, frozen, LinearMap.sum_apply]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [LinearMap.smul_apply, pow_apply_eq_iterate]
  congr 1
  have h1 : ((n - k).factorial : K) * n.descFactorial k = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show k ≤ n by lia)
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hd : (n.descFactorial k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by lia))
  field_simp
  linear_combination (-q.coeff (n - k)) * h1

/-- `p = 𝒟_p(∂) Xⁿ` for `p` of degree `≤ n`. -/
theorem frozen_X_pow {p : K[X]} (hp : p.natDegree ≤ n) : frozen n p (X ^ n) = p := by
  rw [frozen_apply (natDegree_X_pow_le n), X_pow_conv hp]

omit [CharZero K] in
/-- A constant-coefficient differential operator commutes with `∂`. -/
theorem derivative_frozen (q p : K[X]) :
    derivative (frozen n q p) = frozen n q (derivative p) := by
  simp only [frozen, LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_eq_iterate, map_sum,
    derivative_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [derivative_iterate_derivative]

/-- Paper eq. (65): on polynomials of degree `≤ n`, the frozen operator of degree `n + 1` is
the convolution of degree `n` with the normalized derivative `q' / (n + 1)`. -/
theorem frozen_succ_apply {u : K[X]} (hu : u.natDegree ≤ n) (q : K[X]) :
    frozen (n + 1) q u = u ⊞[n] normDeriv (n + 1) q := by
  rw [frozen_apply (hu.trans n.le_succ), conv_succ hu]

end FiniteFree
