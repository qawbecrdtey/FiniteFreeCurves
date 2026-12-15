module

public import FiniteFreeCurves.Convolution.Def
public import ToMathlib.Algebra.Polynomial.Derivative
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# The derivative formula for `⊞[n]`

Differentiation commutes with the finite free convolution (book, ch. 4), up to
the change of degree,

  `∂p ⊞[n] ∂q = (n + 1) · ∂(p ⊞[n+1] q)`

for `p` of degree `≤ n + 1` (no hypothesis on `q` is needed). In the paper's normalization,
with `p̂ = ∂p / (n+1)` and `q̂ = ∂q / (n+1)` the monic derivatives, this reads
`∂(p ⊞[n+1] q) / (n+1) = p̂ ⊞[n] q̂`.

The proof is the differential-operator form `conv_eq_sum_iterate_derivative` on both sides:
`∂p ⊞[n] ∂q = ∑ₖ (n-k)!/n! · (∂q).coeff (n-k) · ∂ᵏ⁺¹p`, and `(∂q).coeff (n-k)` is
`(n+1-k) · q.coeff (n+1-k)`, which is exactly the factor turning `(n-k)!/n!` into
`(n+1) · (n+1-k)!/(n+1)!`.

This is what the Fujie subproject uses to reduce a root of multiplicity `r ≥ 3` of `p ⊞[n] q`
to a root of multiplicity `r - 1` of a convolution in degree `n - 1`.

The second half of the file is the normalized derivative `normDeriv n p = p' / n` and the two
identities that lower the degree of a convolution. Both are stated in degree `n + 1` rather
than with an `n - 1`, so that no truncated subtraction and no hypothesis `1 ≤ n` appears:

* paper eq. (65), `conv_succ`: for `p` of degree `≤ n`, `p ⊞[n+1] q = p ⊞[n] (q' / (n+1))`.
  `Convolution/Symbol.lean` repackages it as `frozen_succ_apply`, the same statement for the
  frozen operator, which is why the operator itself is not defined here;
* `X_mul_conv`: `(X p) ⊞[n+1] q = X (p ⊞[n+1] q) + p ⊞[n] (q - X q'/(n+1))`, from Leibniz's
  rule `∂ᵏ⁺¹(X p) = X ∂ᵏ⁺¹p + (k+1) ∂ᵏp` (`Polynomial.iterate_derivative_X_mul_succ`,
  `ToMathlib/Algebra/Polynomial/Derivative.lean`). This is the identity behind the permutation
  formula of `Convolution/Permutation.lean`.

`normDeriv_conv` is the derivative formula above written in the paper's normalization.

The last section iterates paper eq. (65) all the way down. `normIterDeriv m r p = (r!/m!) ∂^{m-r} p`
sends a monic polynomial of degree `m` to a monic polynomial of degree `r`, and

  `p ⊞[n] q = (m! k!)/(n! r!) • (normIterDeriv m r p ⊞[r] normIterDeriv k r q)`,  `r = m + k - n`

(`conv_eq_smul_normIterDeriv_conv`) for `p`, `q` of degrees at most `m`, `k`. Both sides carry the
same information: the convolution of two monic polynomials whose degrees add up to `n + r` is
determined by a monic polynomial of degree `r`. This is what paper eq. (70) computes, and it is
the algebraic half of the tangent convolution (`Tangent/Convolution.lean`); it is proved by
applying `conv_succ` from degree `n` down to degree `m`, then, after `conv_comm`, from degree `m`
down to degree `r` (`conv_eq_smul_conv_iterate_derivative`).
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The derivative formula: `∂p ⊞[n] ∂q = (n + 1) · ∂(p ⊞[n+1] q)` for `p` of degree
`≤ n + 1`. -/
theorem derivative_conv {p : K[X]} (hp : p.natDegree ≤ n + 1) (q : K[X]) :
    derivative p ⊞[n] derivative q = ((n : K) + 1) • derivative (p ⊞[n + 1] q) := by
  have hp' : (derivative p).natDegree ≤ n := (natDegree_derivative_le p).trans (by lia)
  rw [conv_eq_sum_iterate_derivative hp', conv_eq_sum_iterate_derivative hp, derivative_sum,
    Finset.sum_range_succ _ (n + 1), smul_add]
  have hlast : derivative ((((n + 1 - (n + 1)).factorial : K) / (n + 1).factorial *
      q.coeff (n + 1 - (n + 1))) • derivative^[n + 1] p) = 0 := by
    rw [derivative_smul, ← Function.iterate_succ_apply' derivative,
      iterate_derivative_eq_zero (by lia), smul_zero]
  rw [hlast, smul_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [derivative_smul, ← Function.iterate_succ_apply' derivative, smul_smul]
  congr 1
  rw [show n + 1 - k = n - k + 1 by lia, coeff_derivative, Nat.factorial_succ (n - k),
    Nat.factorial_succ n]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h2 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h4 : ((n - k : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (n - k).succ_ne_zero
  push_cast
  field_simp

/-- Differentiating `p ⊞[n] q` in the left argument only: `∂(p ⊞[n] q) = ∂p ⊞[n] q` for `p` of
degree `≤ n`. (The operator `T_q` of `conv_eq_sum_iterate_derivative` has constant
coefficients.) -/
theorem derivative_conv_left {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    derivative (p ⊞[n] q) = derivative p ⊞[n] q := by
  have hp' : (derivative p).natDegree ≤ n := (natDegree_derivative_le p).trans (by lia)
  rw [conv_eq_sum_iterate_derivative hp, conv_eq_sum_iterate_derivative hp', derivative_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derivative_smul, derivative_iterate_derivative]

/-! ### The normalized derivative and lowering the degree: paper eq. (65) -/

/-- The normalized derivative `p ↦ p' / n`; monic of degree `n - 1` when `p` is monic of
degree `n`. -/
noncomputable def normDeriv (n : ℕ) (p : K[X]) : K[X] := (n : K)⁻¹ • derivative p

omit [CharZero K] in
/-- The coefficients of the normalized derivative. -/
theorem coeff_normDeriv (n : ℕ) (p : K[X]) (m : ℕ) :
    (normDeriv n p).coeff m = (n : K)⁻¹ * (p.coeff (m + 1) * (m + 1)) := by
  rw [normDeriv, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative, smul_eq_mul]

omit [CharZero K] in
/-- The normalized derivative lowers the degree by one, like the derivative. -/
theorem natDegree_normDeriv_le (m : ℕ) (p : K[X]) :
    (normDeriv m p).natDegree ≤ p.natDegree - 1 :=
  (natDegree_smul_le _ _).trans (natDegree_derivative_le p)

/-- The top coefficient of the normalized derivative of a monic polynomial of degree `n + 1`. -/
theorem coeff_normDeriv_self {q : K[X]} (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (normDeriv (n + 1) q).coeff n = 1 := by
  rw [coeff_normDeriv, ← hqn, hq.coeff_natDegree, hqn]
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- The normalized derivative of a monic polynomial of degree `n + 1` is monic. -/
theorem monic_normDeriv {q : K[X]} (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (normDeriv (n + 1) q).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n ((natDegree_normDeriv_le _ q).trans (by simp [hqn]))
    (coeff_normDeriv_self hq hqn)

/-- The normalized derivative of a monic polynomial of degree `n + 1` has degree `n`. -/
theorem natDegree_normDeriv {q : K[X]} (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (normDeriv (n + 1) q).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_normDeriv_le _ q).trans (by simp [hqn]))
    (by rw [coeff_normDeriv_self hq hqn]; exact one_ne_zero)

/-- Paper eq. (65): on a polynomial of degree `≤ n`, convolution of degree `n + 1` with `q` is
convolution of degree `n` with the normalized derivative `q' / (n + 1)`. -/
theorem conv_succ {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    p ⊞[n + 1] q = p ⊞[n] normDeriv (n + 1) q := by
  rw [conv_eq_sum_iterate_derivative (hp.trans n.le_succ), conv_eq_sum_iterate_derivative hp,
    sum_range_succ _ (n + 1), iterate_derivative_eq_zero (by lia), smul_zero, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  congr 1
  simp_rw [coeff_normDeriv, show n + 1 - k = n - k + 1 by lia, Nat.factorial_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h4 : ((n - k : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (n - k).succ_ne_zero
  push_cast
  field_simp

/-- The coefficients of `q - X · q' / (n + 1)`, the polynomial that appears when a factor `X`
is moved across `⊞[n + 1]`. -/
theorem coeff_sub_X_mul_normDeriv (q : K[X]) {m : ℕ} (hm : m ≤ n + 1) :
    (q - X * normDeriv (n + 1) q).coeff m = ((n + 1 - m : ℕ) : K) / (n + 1) * q.coeff m := by
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rcases m with _ | m
  · rw [coeff_sub, coeff_X_mul_zero, sub_zero, Nat.sub_zero]
    push_cast
    field_simp
  · rw [coeff_sub, coeff_X_mul, coeff_normDeriv, Nat.cast_sub hm]
    push_cast
    field_simp

/-- Moving a factor `X` across `⊞[n + 1]`: for `p` of degree `≤ n`,
`(X p) ⊞[n+1] q = X (p ⊞[n+1] q) + p ⊞[n] (q - X q'/(n+1))`. This is the identity behind the
permutation formula (`Convolution/Permutation.lean`). -/
theorem X_mul_conv {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    (X * p) ⊞[n + 1] q = X * (p ⊞[n + 1] q) + p ⊞[n] (q - X * normDeriv (n + 1) q) := by
  have hXp : (X * p).natDegree ≤ n + 1 :=
    natDegree_mul_le.trans (by have := natDegree_X_le (R := K); lia)
  rw [conv_eq_sum_iterate_derivative hXp, conv_eq_sum_iterate_derivative (hp.trans n.le_succ),
    conv_eq_sum_iterate_derivative hp, sum_range_succ', sum_range_succ' _ (n + 1),
    mul_add, mul_sum, Function.iterate_zero_apply, Function.iterate_zero_apply,
    mul_smul_comm, add_right_comm, ← sum_add_distrib]
  simp only [Nat.succ_eq_add_one]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [iterate_derivative_X_mul_succ, smul_add, mul_smul_comm, ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  congr 2
  rw [coeff_sub_X_mul_normDeriv q (by lia), show n + 1 - (k + 1) = n - k by lia,
    show n + 1 - (n - k) = k + 1 by lia, n.factorial_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-! ### Lowering the degree all the way down: the normalized iterated derivative -/

/-- The normalized iterated derivative `(r! / m!) • ∂^{m-r} p`, which sends a monic polynomial
of degree `m` to a monic polynomial of degree `r` (`monic_normIterDeriv`). It is what the paper
writes `(r!/m!) U^{(m-r)}` in eq. (70); `normDeriv m` is `normIterDeriv m (m - 1)`. -/
noncomputable def normIterDeriv (m r : ℕ) (p : K[X]) : K[X] :=
  ((r.factorial : K) / m.factorial) • derivative^[m - r] p

omit [CharZero K] in
/-- The normalized iterated derivative lowers the degree by `m - r`. -/
theorem natDegree_normIterDeriv_le (m r : ℕ) (p : K[X]) :
    (normIterDeriv m r p).natDegree ≤ p.natDegree - (m - r) :=
  (natDegree_smul_le _ _).trans (natDegree_iterate_derivative p _)

/-- The coefficient of `X^r` in the normalized iterated derivative of a monic polynomial of
degree `m` is `1`: the `m - r` differentiations turn the leading `1` into `m!/r!`, which is
exactly what the normalization divides out. -/
theorem coeff_normIterDeriv_self {m r : ℕ} {p : K[X]} (hp : p.Monic) (hpm : p.natDegree = m)
    (hr : r ≤ m) : (normIterDeriv m r p).coeff r = 1 := by
  have hrm : r + (m - r) = m := by lia
  have hc : p.coeff m = 1 := by rw [← hpm]; exact hp.coeff_natDegree
  have hfac : (r.factorial * m.descFactorial (m - r) : ℕ) = m.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le m r)
    rwa [Nat.sub_sub_self hr] at h
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [normIterDeriv, AddMonoidAlgebra.coeff_smul_apply, coeff_iterate_derivative, hrm, hc,
    smul_eq_mul, nsmul_eq_mul, mul_one, div_mul_eq_mul_div, ← Nat.cast_mul, hfac, div_self hm0]

/-- The normalized iterated derivative of a monic polynomial of degree `m` is monic of
degree `r`, for `r ≤ m`. -/
theorem monic_normIterDeriv {m r : ℕ} {p : K[X]} (hp : p.Monic) (hpm : p.natDegree = m)
    (hr : r ≤ m) : (normIterDeriv m r p).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one r
    ((natDegree_normIterDeriv_le m r p).trans (by rw [hpm]; lia))
    (coeff_normIterDeriv_self hp hpm hr)

/-- The degree of the normalized iterated derivative of a monic polynomial of degree `m`. -/
theorem natDegree_normIterDeriv {m r : ℕ} {p : K[X]} (hp : p.Monic) (hpm : p.natDegree = m)
    (hr : r ≤ m) : (normIterDeriv m r p).natDegree = r :=
  natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_normIterDeriv_le m r p).trans (by rw [hpm]; lia))
    (by rw [coeff_normIterDeriv_self hp hpm hr]; exact one_ne_zero)

/-- The normalization does not move any root multiplicity: `normIterDeriv m r p` and
`∂^{m-r} p` have the same ones. -/
theorem rootMultiplicity_normIterDeriv (m r : ℕ) (p : K[X]) (x : K) :
    (normIterDeriv m r p).rootMultiplicity x = (derivative^[m - r] p).rootMultiplicity x :=
  rootMultiplicity_smul
    (div_ne_zero (Nat.cast_ne_zero.2 r.factorial_ne_zero)
      (Nat.cast_ne_zero.2 m.factorial_ne_zero)) _ _

/-- Paper eq. (65), iterated: on a polynomial of degree `≤ m`, convolution of degree `n` with
`q` is convolution of degree `m` with `(m!/n!) ∂^{n-m} q`. The factor is the product of the
`n - m` normalizations `1/n, 1/(n-1), …, 1/(m+1)` of `conv_succ`. -/
theorem conv_eq_smul_conv_iterate_derivative {p : K[X]} {m : ℕ} (hp : p.natDegree ≤ m)
    (hmn : m ≤ n) (q : K[X]) :
    p ⊞[n] q = ((m.factorial : K) / n.factorial) • (p ⊞[m] derivative^[n - m] q) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [Nat.add_sub_cancel_left]
  induction d generalizing q with
  | zero => simp [div_self (Nat.cast_ne_zero.2 m.factorial_ne_zero : (m.factorial : K) ≠ 0)]
  | succ d ih =>
    have h1 : p ⊞[m + d + 1] q = p ⊞[m + d] normDeriv (m + d + 1) q :=
      conv_succ (hp.trans (Nat.le_add_right m d)) q
    have h2 : derivative^[d] (normDeriv (m + d + 1) q) =
        (((m + d + 1 : ℕ) : K))⁻¹ • derivative^[d + 1] q := by
      rw [normDeriv, iterate_derivative_smul, ← Function.iterate_succ_apply]
    have h3 : ((m : K) + d + 1) ≠ 0 := by exact_mod_cast (m + d).succ_ne_zero
    have h4 : (((m + d).factorial : K)) ≠ 0 := Nat.cast_ne_zero.2 (m + d).factorial_ne_zero
    rw [show m + (d + 1) = m + d + 1 from rfl, h1, ih, h2, conv_smul_right, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    field_simp

/-- Paper eq. (70) as an identity of convolutions: if `p` and `q` have degrees at most `m` and
`k`, with `m ≤ n`, `k ≤ n` and `n ≤ m + k`, then the degree-`n` convolution is a fixed multiple
of the degree-`r` convolution of the two normalized iterated derivatives, `r = m + k - n`,

  `p ⊞[n] q = (m! k!) / (n! r!) • (normIterDeriv m r p ⊞[r] normIterDeriv k r q)`.

Both sides lose the same information: the convolution of two monic polynomials whose degrees
add up to `n + r` is determined by, and determines, a monic polynomial of degree `r`. This is
the algebraic half of the tangent convolution (`Tangent/Convolution.lean`). -/
theorem conv_eq_smul_normIterDeriv_conv {p q : K[X]} {m k : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ k) (hmn : m ≤ n) (hkn : k ≤ n) (hn : n ≤ m + k) :
    p ⊞[n] q = ((m.factorial * k.factorial : K) / (n.factorial * (m + k - n).factorial)) •
      (normIterDeriv m (m + k - n) p ⊞[m + k - n] normIterDeriv k (m + k - n) q) := by
  set r := m + k - n with hrdef
  have hrm : r ≤ m := by lia
  have hkr : k - r = n - m := by lia
  have hw : (derivative^[n - m] q).natDegree ≤ r :=
    (natDegree_iterate_derivative q _).trans (by lia)
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hr0 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  rw [conv_eq_smul_conv_iterate_derivative hp hmn, conv_comm p,
    conv_eq_smul_conv_iterate_derivative hw hrm, normIterDeriv, normIterDeriv, hkr,
    conv_smul_left, conv_smul_right, conv_comm, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The derivative formula in the paper's normalization: the normalized derivative of
`p ⊞[n+1] q` is the convolution of degree `n` of the normalized derivatives. -/
theorem normDeriv_conv {p : K[X]} (hp : p.natDegree ≤ n + 1) (q : K[X]) :
    normDeriv (n + 1) (p ⊞[n + 1] q) = normDeriv (n + 1) p ⊞[n] normDeriv (n + 1) q := by
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [normDeriv, conv_smul_left, conv_smul_right, derivative_conv hp, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ h3, mul_one]

end FiniteFree
