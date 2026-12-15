module

public import FiniteFreeCurves.Vocabulary

@[expose] public section

/-!
# The finite free additive convolution `⊞[n]`

The finite free additive convolution of degree `n` is defined by the paper's coefficient formula
(paper eq. (19)–(20); book, ch. 4): writing `p.coeff (n - i)` for the coefficient of `Xⁿ⁻ⁱ`,

  `(p ⊞[n] q).coeff (n - k)
    = ∑_{i + j = k} (n-i)! (n-j)! / (n! (n-k)!) · p.coeff (n-i) · q.coeff (n-j)`.

The definition reads only the coefficients of degree `≤ n` of `p` and `q` and produces a
polynomial of degree `≤ n`; it makes sense for any two polynomials, and the statement
"`p ⊞[n] q` is monic of degree `n`" is a theorem with hypotheses (`conv_monic`).

The coefficient field is an arbitrary field `K`, not `ℝ`: the formula is field-independent, and
the proof of Walsh's theorem (the `Walsh/` subproject) needs the same convolution over `ℂ`,
transported by `map_conv`. The lemmas that divide by `n!` assume `[CharZero K]`.

Besides the algebra of the operation (bilinearity, commutativity, the unit `Xⁿ`), the file
proves the differential-operator form of paper eq. (64): for `p` of degree `≤ n`,

  `p ⊞[n] q = ∑ₖ (n-k)!/n! · q.coeff (n-k) • ∂ᵏ p`,

from which translation covariance (`Convolution/Covariance.lean`) and the polarization
identity behind Walsh's theorem follow.

Notation: `p ⊞[n] q` is `conv n p q`, scoped to `FiniteFree`.

The definitions of `convWeight` and `conv` are made in `FiniteFreeCurves/Vocabulary.lean`, with
every other definition that a headline statement of `comparator/` mentions (that module says why);
this file develops them.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

section Field

variable (K : Type*) [Field K]

variable {K}

@[inherit_doc] scoped notation:70 p:71 " ⊞[" n "] " q:71 => conv n p q

variable {n : ℕ}

/-! ### The weight -/

/-- The weight is symmetric in `(i, j)`. -/
theorem convWeight_comm (n i j : ℕ) : convWeight K n i j = convWeight K n j i := by
  rw [convWeight, convWeight, add_comm i j, mul_comm ((n - i).factorial : K)]

/-- The weight is `1` when `i = 0`. -/
theorem convWeight_zero_left [CharZero K] (n j : ℕ) : convWeight K n 0 j = 1 := by
  rw [convWeight, Nat.sub_zero, zero_add]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    (Nat.cast_ne_zero.2 (n - j).factorial_ne_zero))

/-- The weight is `1` when `j = 0`. -/
theorem convWeight_zero_right [CharZero K] (n i : ℕ) : convWeight K n i 0 = 1 := by
  rw [convWeight_comm, convWeight_zero_left]

/-- A ring homomorphism between fields maps the weight to the weight. -/
theorem map_convWeight {L : Type*} [Field L] (f : K →+* L) (n i j : ℕ) :
    f (convWeight K n i j) = convWeight L n i j := by
  simp [convWeight, map_div₀]

/-! ### Coefficients and degree -/

/-- The coefficient formula (paper eq. (20)), read off from the definition. -/
theorem coeff_conv (p q : K[X]) {k : ℕ} (hk : k ≤ n) :
    (p ⊞[n] q).coeff (n - k) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      convWeight K n ij.1 ij.2 * p.coeff (n - ij.1) * q.coeff (n - ij.2) := by
  simp only [conv, smul_eq_C_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    have : n - k ≠ n - b := fun h ↦ hbk (by rw [Finset.mem_range] at hb; lia)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 (by lia)) h

/-- `p ⊞[n] q` has no coefficients above degree `n`. -/
theorem coeff_conv_of_lt (p q : K[X]) {m : ℕ} (hm : n < m) : (p ⊞[n] q).coeff m = 0 := by
  simp only [conv, smul_eq_C_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ij _ ↦ ?_
  rw [ite_eq_right]
  lia

/-- `p ⊞[n] q` has degree at most `n`. -/
theorem natDegree_conv_le (p q : K[X]) : (p ⊞[n] q).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hm ↦ coeff_conv_of_lt p q hm

/-- The top coefficient of `p ⊞[n] q` is the product of the top coefficients. -/
theorem coeff_conv_self [CharZero K] (p q : K[X]) :
    (p ⊞[n] q).coeff n = p.coeff n * q.coeff n := by
  have h := coeff_conv (n := n) p q (k := 0) (Nat.zero_le n)
  simpa [Finset.Nat.antidiagonal_zero, convWeight_zero_left] using h

/-- `p ⊞[n] q` has degree exactly `n` when `p` and `q` both have a nonzero coefficient in
degree `n`. -/
theorem natDegree_conv [CharZero K] {p q : K[X]} (hp : p.coeff n ≠ 0) (hq : q.coeff n ≠ 0) :
    (p ⊞[n] q).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_conv_le p q)
    (by rw [coeff_conv_self]; exact mul_ne_zero hp hq)

/-- The convolution of two monic polynomials of degree `n` is monic of degree `n`. -/
theorem conv_monic [CharZero K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : (p ⊞[n] q).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (natDegree_conv_le p q)
    (by rw [coeff_conv_self, ← hpn, hp.coeff_natDegree, hpn, ← hqn, hq.coeff_natDegree, one_mul])

/-! ### Bilinearity, commutativity, the unit -/

/-- `⊞[n]` is additive in the left argument. -/
theorem conv_add_left (p r q : K[X]) : (p + r) ⊞[n] q = p ⊞[n] q + r ⊞[n] q := by
  simp only [conv, coeff_add, mul_add, add_mul, add_smul, Finset.sum_add_distrib]

/-- `⊞[n]` is additive in the right argument. -/
theorem conv_add_right (p q r : K[X]) : p ⊞[n] (q + r) = p ⊞[n] q + p ⊞[n] r := by
  simp only [conv, coeff_add, mul_add, add_smul, Finset.sum_add_distrib]

/-- `⊞[n]` is homogeneous in the left argument. -/
theorem conv_smul_left (c : K) (p q : K[X]) : (c • p) ⊞[n] q = c • (p ⊞[n] q) := by
  simp only [conv, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring_nf

/-- `⊞[n]` is homogeneous in the right argument. -/
theorem conv_smul_right (c : K) (p q : K[X]) : p ⊞[n] (c • q) = c • (p ⊞[n] q) := by
  simp only [conv, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring_nf

/-- `0` is absorbing on the left. -/
@[simp] theorem zero_conv (q : K[X]) : (0 : K[X]) ⊞[n] q = 0 := by
  simpa using conv_smul_left (n := n) (0 : K) 0 q

/-- `0` is absorbing on the right. -/
@[simp] theorem conv_zero (p : K[X]) : p ⊞[n] (0 : K[X]) = 0 := by
  simpa using conv_smul_right (n := n) (0 : K) p 0

/-- `⊞[n]` as a bilinear map. -/
noncomputable def convBilin (n : ℕ) : K[X] →ₗ[K] K[X] →ₗ[K] K[X] :=
  LinearMap.mk₂ K (conv n) conv_add_left conv_smul_left conv_add_right conv_smul_right

/-- `convBilin n` is `⊞[n]`. -/
@[simp] theorem convBilin_apply (p q : K[X]) : convBilin n p q = p ⊞[n] q := by
  simp [convBilin]

/-- `⊞[n]` is subtractive in the left argument. -/
theorem conv_sub_left (p r q : K[X]) : (p - r) ⊞[n] q = p ⊞[n] q - r ⊞[n] q := by
  rw [← convBilin_apply, map_sub, LinearMap.sub_apply, convBilin_apply, convBilin_apply]

/-- `⊞[n]` is subtractive in the right argument. -/
theorem conv_sub_right (p q r : K[X]) : p ⊞[n] (q - r) = p ⊞[n] q - p ⊞[n] r := by
  rw [← convBilin_apply, map_sub, convBilin_apply, convBilin_apply]

/-- `⊞[n]` distributes over finite sums in the left argument. -/
theorem sum_conv {ι : Type*} (s : Finset ι) (f : ι → K[X]) (q : K[X]) :
    (∑ i ∈ s, f i) ⊞[n] q = ∑ i ∈ s, f i ⊞[n] q := by
  rw [← convBilin_apply, map_sum, LinearMap.sum_apply]
  simp only [convBilin_apply]

/-- `⊞[n]` distributes over finite sums in the right argument. -/
theorem conv_sum {ι : Type*} (p : K[X]) (s : Finset ι) (f : ι → K[X]) :
    p ⊞[n] (∑ i ∈ s, f i) = ∑ i ∈ s, p ⊞[n] f i := by
  rw [← convBilin_apply, map_sum]
  simp only [convBilin_apply]

/-- `⊞[n]` is commutative. -/
theorem conv_comm (p q : K[X]) : p ⊞[n] q = q ⊞[n] p := by
  unfold conv
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Prod.fst_swap, Prod.snd_swap, convWeight_comm, mul_right_comm]

/-- `Xⁿ` is the unit of `⊞[n]` on polynomials of degree `≤ n`. -/
theorem X_pow_conv [CharZero K] {q : K[X]} (hq : q.natDegree ≤ n) : (X ^ n) ⊞[n] q = q := by
  ext m
  rcases le_or_gt m n with hm | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
    rw [coeff_conv _ _ hk, Finset.sum_eq_single (0, k)]
    · simp [convWeight_zero_left, coeff_X_pow]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      simp only at hij ⊢
      have hi : i ≠ 0 := by
        rintro rfl
        exact hne (by rw [show j = k by lia])
      rw [coeff_X_pow, ite_eq_right (by lia)]
      simp
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (by simp)) h
  · rw [coeff_conv_of_lt _ _ hm, coeff_eq_zero_of_natDegree_lt (by lia)]

/-- `Xⁿ` is the unit of `⊞[n]` on the right. -/
theorem conv_X_pow [CharZero K] {p : K[X]} (hp : p.natDegree ≤ n) : p ⊞[n] (X ^ n) = p := by
  rw [conv_comm, X_pow_conv hp]

/-! ### Transport along ring homomorphisms -/

/-- The coefficient formula commutes with ring homomorphisms between fields. This is how the
real convolution is transported to `ℂ` in the Walsh subproject. -/
theorem map_conv {L : Type*} [Field L] (f : K →+* L) (p q : K[X]) :
    (p ⊞[n] q).map f = p.map f ⊞[n] q.map f := by
  simp [conv, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_pow, map_convWeight]

/-! ### The differential-operator form -/

/-- Paper eq. (64): on polynomials of degree `≤ n`, convolution with `q` is the
constant-coefficient differential operator `T_q = ∑ₖ (n-k)!/n! · q.coeff (n-k) · ∂ᵏ`. -/
theorem conv_eq_sum_iterate_derivative [CharZero K] {p : K[X]} (hp : p.natDegree ≤ n)
    (q : K[X]) :
    p ⊞[n] q = ∑ k ∈ range (n + 1),
      (((n - k).factorial : K) / n.factorial * q.coeff (n - k)) • derivative^[k] p := by
  ext m
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_iterate_derivative,
    smul_eq_mul, nsmul_eq_mul]
  rcases le_or_gt m n with hm | hm
  · obtain ⟨k₀, hk₀, rfl⟩ : ∃ k₀, k₀ ≤ n ∧ m = n - k₀ := ⟨n - m, by lia, by lia⟩
    rw [coeff_conv _ _ hk₀, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk₀))
      fun k hk hk' ↦ ?_).symm.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.mem_range] at hk hk'
      rw [coeff_eq_zero_of_natDegree_lt (p := p) (n := n - k₀ + k) (by lia)]
      simp
    · rw [Finset.mem_range] at hk
      simp only [Prod.fst_swap, Prod.snd_swap]
      have h1 : n - (k₀ - k) = n - k₀ + k := by lia
      have h2 : n - (k₀ - k + k) = n - k₀ := by lia
      have h3 : ((n - k₀ + k).factorial : K) =
          (n - k₀).factorial * (n - k₀ + k).descFactorial k := by
        rw [← Nat.cast_mul, ← Nat.factorial_mul_descFactorial (Nat.le_add_left k (n - k₀)),
          Nat.add_sub_cancel]
      rw [convWeight, h2, h1, h3]
      have h4 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have h5 : ((n - k₀).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (n - k₀).factorial_ne_zero
      field_simp
  · rw [coeff_conv_of_lt _ _ hm]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    rw [coeff_eq_zero_of_natDegree_lt (p := p) (n := m + k) (by lia)]
    simp

end Field

end FiniteFree
