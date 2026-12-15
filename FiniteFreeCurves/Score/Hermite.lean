module

public import FiniteFreeCurves.Convolution.Symbol
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import ToMathlib.Algebra.Polynomial.Taylor
public import ToMathlib.RingTheory.Polynomial.Hermite.Basic
public import ToMathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-!
# The heat operator and the Hermite polynomials `H_{n,τ}`

The paper's equation (5) defines, for `τ > 0`, the Hermite polynomial

  `H_{n,τ} = exp(-(τ/2) ∂²) Xⁿ = τ^{n/2} Heₙ(x / √τ)`,

where `Heₙ` is the monic probabilists' Hermite polynomial. This file takes the *heat operator*
expression as the definition (book, ch. 8): `heatOp n σ` is the finite sum
`∑_{k ≤ n} (-σ/2)ᵏ/k! · ∂²ᵏ`, a linear endomorphism of `K[X]` over any field `K` of
characteristic zero, and `heatPoly n τ = heatOp n τ Xⁿ`. The reasons: no square root is
involved, so `H_{n,τ}` is a polynomial in `τ` and makes sense for every `τ` (only `τ ≥ 0`
gives real roots, `Score/HermiteRoots.lean`); the convolution `p ⊞[n] H_{n,σ}` is then literally
the heat operator applied to `p` (paper eq. (109), `conv_heatPoly`), which is the engine of score
transport; and the semigroup law `H_{n,τ} ⊞[n] H_{n,σ} = H_{n,τ+σ}` (paper eq. (26),
`heatPoly_conv_heatPoly`) follows.

The truncation index `n` is part of `heatOp`: the sum has to be finite, and `n + 1` terms are
enough for every polynomial of degree `≤ 2n + 1` (`heatOp_eq_of_le`), so on the polynomials of
degree `≤ n` that `⊞[n]` acts on, `heatOp n σ` *is* `exp(-(σ/2) ∂²)`.

Three identities of the operator carry the whole file:

* `derivative_heatOp`: it commutes with `∂` (it is a polynomial in `∂`), and likewise with every
  frozen operator `frozen m q` of `Convolution/Symbol.lean` (`heatOp_frozen`);
* `heatOp_X_mul`: the commutator with multiplication by `X`,
  `heatOp (X p) = X · heatOp p - σ · ∂ (heatOp p)`, from Leibniz's rule
  `∂ᵐ(X p) = X ∂ᵐp + m ∂ᵐ⁻¹p` and `2k · (-σ/2)ᵏ/k! = -σ · (-σ/2)ᵏ⁻¹/(k-1)!`;
* `coeff_heatOp_of_natDegree_le`: it does not change the coefficients in degrees `≥ natDegree p`,
  so it preserves the degree and the leading coefficient.

From the commutator come the recursion `H_{n+1,τ} = X H_{n,τ} - τ H_{n,τ}'` (`heatPoly_succ`),
the Appell property `H_{n+1,τ}' = (n+1) H_{n,τ}` (`derivative_heatPoly`) and the Hermite equation
`τ H'' - X H' + n H = 0` (`heatPoly_ode`). The equation determines `H_{n,τ}` among monic
polynomials of degree `n` (`eq_heatPoly_of_ode`): comparing coefficients of `Xᵐ` gives the
triangular recursion `(m+2)(m+1) τ p_{m+2} = (m - n) p_m`, which determines every coefficient
from the top one. This uniqueness is what identifies `H_{n,1}` with Mathlib's `hermite n`
(`heatPoly_one`, through the Hermite equation proved in
`ToMathlib/RingTheory/Polynomial/Hermite/Basic.lean`), and what proves the semigroup law:
`H_{n,τ} ⊞[n] H_{n,σ} = heatOp n σ H_{n,τ}` satisfies the Hermite equation with parameter
`τ + σ`, because the commutator turns `heatOp (X H')` into `X (heatOp H)' - σ (heatOp H)''`.
No Cauchy product of exponential series is needed; the exponential law of the operator itself
(`heatOp_heatOp`) is deduced from the semigroup law through `conv_heatPoly` and the
associativity of `⊞[n]`.

`conv_heatPoly` is the one place where the frozen operator is used: `p = frozen n p Xⁿ`, and
`heatOp n σ` commutes with `frozen n p`, so `heatOp n σ p = frozen n p H_{n,σ} = H_{n,σ} ⊞[n] p`.

The two coefficients `(H_{n+1,τ})_n = 0` and `(H_{n+2,τ})_n = -τ (n+2)(n+1)/2`
(`coeff_heatPoly_succ`, `coeff_heatPoly_add_two`) are what the mean and the variance of the
roots of `H_{n,τ}` are read off from (`Score/HermiteRoots.lean`).

The definitions of `heatOp` and `heatPoly` are made in `FiniteFreeCurves/Vocabulary.lean`, with
every other definition that a headline statement of `comparator/` mentions (that module says why);
this file develops them.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The heat operator -/

omit [CharZero K] in
/-- The heat operator as a finite sum of iterated derivatives. -/
theorem heatOp_apply (σ : K) (p : K[X]) :
    heatOp n σ p = ∑ k ∈ range (n + 1), ((-σ / 2) ^ k / k.factorial) • derivative^[2 * k] p := by
  simp [heatOp, LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_eq_iterate]

omit [CharZero K] in
/-- At `σ = 0` the heat operator is the identity. -/
theorem heatOp_zero (n : ℕ) : heatOp n (0 : K) = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ?_
  rw [heatOp_apply, sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

omit [CharZero K] in
/-- The heat operator commutes with `∂`. -/
theorem derivative_heatOp (σ : K) (p : K[X]) :
    derivative (heatOp n σ p) = heatOp n σ (derivative p) := by
  simp only [heatOp_apply, derivative_sum, derivative_smul, derivative_iterate_derivative]

omit [CharZero K] in
/-- The heat operator commutes with every iterated derivative. -/
theorem iterate_derivative_heatOp (σ : K) (k : ℕ) (p : K[X]) :
    derivative^[k] (heatOp n σ p) = heatOp n σ (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_heatOp, Function.iterate_succ_apply']

omit [CharZero K] in
/-- The heat operator commutes with every frozen operator `T_q = 𝒟_q(∂)`: both are
polynomials in `∂`. -/
theorem heatOp_frozen {m : ℕ} (σ : K) (q p : K[X]) :
    heatOp n σ (frozen m q p) = frozen m q (heatOp n σ p) := by
  simp only [frozen, LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_eq_iterate, map_sum,
    map_smul, iterate_derivative_heatOp]

omit [CharZero K] in
/-- The heat operator commutes with every Taylor shift: both are polynomials in `∂`. This is
what makes a *translated* heat polynomial again a translated heat polynomial after another
step of the flow (`Equality/Hermite.lean`). -/
theorem heatOp_taylor (σ m : K) (p : K[X]) :
    heatOp n σ (taylor m p) = taylor m (heatOp n σ p) := by
  simp only [heatOp_apply, map_sum, map_smul, iterate_derivative_taylor]

omit [CharZero K] in
/-- On polynomials of degree `≤ 2n + 1` the `(n + 1)`-th term of the sum vanishes. -/
theorem heatOp_succ_apply {p : K[X]} (hp : p.natDegree ≤ 2 * n + 1) (σ : K) :
    heatOp (n + 1) σ p = heatOp n σ p := by
  rw [heatOp_apply, heatOp_apply, sum_range_succ, iterate_derivative_eq_zero (by lia), smul_zero,
    add_zero]

omit [CharZero K] in
/-- The truncation index does not matter once it is large enough: on polynomials of degree
`≤ 2n + 1`, `heatOp m σ = heatOp n σ` for every `m ≥ n`. -/
theorem heatOp_eq_of_le {p : K[X]} (hp : p.natDegree ≤ 2 * n + 1) {m : ℕ} (hnm : n ≤ m) (σ : K) :
    heatOp m σ p = heatOp n σ p := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [heatOp_succ_apply (by lia), ih]

/-- The commutator with multiplication by `X`: `heatOp (X p) = X · heatOp p - σ · ∂(heatOp p)`
for `p` of degree `≤ 2n`. This is `[exp(-(σ/2)∂²), X] = -σ ∂ exp(-(σ/2)∂²)`. -/
theorem heatOp_X_mul {p : K[X]} (hp : p.natDegree ≤ 2 * n) (σ : K) :
    heatOp n σ (X * p) = X * heatOp n σ p - σ • derivative (heatOp n σ p) := by
  rw [derivative_heatOp, heatOp_apply, heatOp_apply, heatOp_apply, mul_sum, smul_sum,
    sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
  simp_rw [mul_comm X p, iterate_derivative_mul_X, mul_comm _ X, smul_add, mul_smul_comm,
    ← Function.iterate_succ_apply derivative]
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  rw [sum_range_succ', sum_range_succ,
    iterate_derivative_eq_zero (p := p) (x := 2 * n + 1) (by lia)]
  simp only [Nat.mul_zero, Nat.zero_sub, zero_smul, smul_zero, add_zero, neg_zero,
    Nat.succ_eq_add_one]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by lia, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  have h1 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h2 : ((k : K) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-! ### Degree and leading coefficient -/

omit [CharZero K] in
/-- The heat operator does not change the coefficients in degrees `≥ natDegree p`: every
term but the first lowers the degree by at least two. -/
theorem coeff_heatOp_of_natDegree_le {p : K[X]} {m : ℕ} (hm : p.natDegree ≤ m) (σ : K) :
    (heatOp n σ p).coeff m = p.coeff m := by
  rw [heatOp_apply, finsetSum_coeff, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_iterate_derivative,
      coeff_eq_zero_of_natDegree_lt (by lia)]
    simp
  · simp

omit [CharZero K] in
/-- The heat operator preserves the degree. No hypothesis: for `p = 0` both sides are `0`. -/
theorem natDegree_heatOp (σ : K) (p : K[X]) : (heatOp n σ p).natDegree = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ by
      rw [coeff_heatOp_of_natDegree_le hm.le, coeff_eq_zero_of_natDegree_lt hm]
  · rw [coeff_heatOp_of_natDegree_le le_rfl]
    exact leadingCoeff_ne_zero.2 hp

omit [CharZero K] in
/-- The heat operator preserves the leading coefficient. -/
theorem leadingCoeff_heatOp (σ : K) (p : K[X]) :
    (heatOp n σ p).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff, natDegree_heatOp, coeff_heatOp_of_natDegree_le le_rfl]
  rfl

omit [CharZero K] in
/-- The heat operator preserves monicity. -/
theorem heatOp_monic {p : K[X]} (hp : p.Monic) (σ : K) : (heatOp n σ p).Monic := by
  rw [Monic, leadingCoeff_heatOp]
  exact hp

/-! ### The Hermite polynomials `H_{n,τ}` -/

omit [CharZero K] in
/-- `H_{0,τ} = 1`. -/
theorem heatPoly_zero_left (τ : K) : heatPoly 0 τ = 1 := by
  simp [heatPoly, heatOp_apply]

omit [CharZero K] in
/-- `H_{n,0} = Xⁿ`. -/
theorem heatPoly_zero_right (n : ℕ) : heatPoly n (0 : K) = X ^ n := by
  simp [heatPoly, heatOp_zero]

omit [CharZero K] in
/-- `H_{n,τ}` is monic. -/
theorem heatPoly_monic (n : ℕ) (τ : K) : (heatPoly n τ).Monic :=
  heatOp_monic (monic_X_pow n) τ

omit [CharZero K] in
/-- `H_{n,τ}` has degree `n`. -/
theorem natDegree_heatPoly (n : ℕ) (τ : K) : (heatPoly n τ).natDegree = n := by
  rw [heatPoly, natDegree_heatOp, natDegree_X_pow]

/-- The recursion `H_{n+1,τ} = X H_{n,τ} - τ H_{n,τ}'`, the analogue of Mathlib's
`hermite_succ`. -/
theorem heatPoly_succ (n : ℕ) (τ : K) :
    heatPoly (n + 1) τ = X * heatPoly n τ - τ • derivative (heatPoly n τ) := by
  rw [heatPoly, heatOp_succ_apply (by rw [natDegree_X_pow]; lia), pow_succ, mul_comm,
    heatOp_X_mul (by rw [natDegree_X_pow]; lia), heatPoly]

omit [CharZero K] in
/-- The Appell property `H_{n+1,τ}' = (n + 1) H_{n,τ}`. -/
theorem derivative_heatPoly (n : ℕ) (τ : K) :
    derivative (heatPoly (n + 1) τ) = ((n : K) + 1) • heatPoly n τ := by
  rw [heatPoly, derivative_heatOp, derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul,
    map_smul, heatOp_succ_apply (by rw [natDegree_X_pow]; lia), heatPoly]
  norm_cast

omit [CharZero K] in
/-- The Appell property iterated: `H_{n,τ}⁽ᵐ⁾ = (n)ₘ H_{n-m,τ}`, with `(n)ₘ` the descending
factorial `n(n-1)⋯(n-m+1)`. No hypothesis on `m`: for `m > n` both sides vanish, since
`Nat.descFactorial` does. This is the identity behind paper eq. (111). -/
theorem iterate_derivative_heatPoly (m n : ℕ) (τ : K) :
    derivative^[m] (heatPoly n τ) = (n.descFactorial m : K) • heatPoly (n - m) τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, Nat.descFactorial_succ]
    rcases Nat.eq_zero_or_pos (n - m) with h0 | hpos
    · rw [h0]
      simp [heatPoly_zero_left]
    · obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 := ⟨n - m - 1, by lia⟩
      rw [hj, derivative_heatPoly, smul_smul, show n - (m + 1) = j by lia]
      congr 1
      push_cast
      ring

omit [CharZero K] in
/-- The Appell property in the form `H_{n,τ}' = n H_{n-1,τ}`, valid at `n = 0` too. -/
theorem derivative_heatPoly' (n : ℕ) (τ : K) :
    derivative (heatPoly n τ) = (n : K) • heatPoly (n - 1) τ := by
  simpa using iterate_derivative_heatPoly 1 n τ

/-- Paper eq. (26)–(27): the Hermite differential equation `τ H'' - X H' + n H = 0` for
`H = H_{n,τ}`. -/
theorem heatPoly_ode (n : ℕ) (τ : K) :
    τ • derivative (derivative (heatPoly n τ)) - X * derivative (heatPoly n τ) +
      (n : K) • heatPoly n τ = 0 := by
  cases n with
  | zero => simp [heatPoly_zero_left]
  | succ n =>
    rw [derivative_heatPoly, derivative_smul, heatPoly_succ]
    simp only [smul_eq_C_mul, smul_sub]
    push_cast
    ring

/-! ### Uniqueness: the Hermite equation determines `H_{n,τ}` -/

/-- A solution of the Hermite equation `τ p'' - X p' + n p = 0` of degree `< n` is zero:
comparing coefficients of `Xᵐ` gives `(m + 2)(m + 1) τ p_{m+2} = (m - n) p_m`, and `m - n ≠ 0`
below `n`, so the coefficients vanish from the top down. -/
theorem eq_zero_of_ode_of_degree_lt {q : K[X]} {τ : K} (hq : q.degree < n)
    (h : τ • derivative (derivative q) - X * derivative q + (n : K) • q = 0) : q = 0 := by
  -- the coefficient identity
  have hc : ∀ m : ℕ, τ * (q.coeff (m + 2) * (m + 2) * (m + 1)) - m * q.coeff m
      + n * q.coeff m = 0 := by
    intro m
    have := congrArg (fun r : K[X] ↦ r.coeff m) h
    simp only [coeff_add, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative,
      coeff_zero, smul_eq_mul] at this
    rcases m with _ | m
    · rw [coeff_X_mul_zero] at this
      push_cast at this ⊢
      linear_combination this
    · rw [coeff_X_mul, coeff_derivative] at this
      push_cast at this ⊢
      linear_combination this
  -- descending induction on the degree
  have key : ∀ j m : ℕ, n ≤ m + j → q.coeff m = 0 := by
    intro j
    induction j with
    | zero =>
      intro m hm
      exact coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast hm))
    | succ j ih =>
      intro m hm
      rcases le_or_gt n (m + j) with h1 | h1
      · exact ih m h1
      have h2 := hc m
      rw [ih (m + 2) (by lia)] at h2
      have h3 : n = m + j + 1 := by lia
      have h4 : ((j : K) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      subst h3
      push_cast at h2
      have : ((j : K) + 1) * q.coeff m = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left h4
  ext m
  exact key n m (by lia)

/-- Uniqueness: the monic degree-`n` solution of the Hermite equation `τ p'' - X p' + n p = 0`
is `H_{n,τ}`. No hypothesis on `τ`. -/
theorem eq_heatPoly_of_ode {p : K[X]} {τ : K} (hp : p.Monic) (hn : p.natDegree = n)
    (h : τ • derivative (derivative p) - X * derivative p + (n : K) • p = 0) :
    p = heatPoly n τ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_ode_of_degree_lt (n := n) (τ := τ) ?_ ?_
  · have := degree_sub_lt_left (p := p) (q := heatPoly n τ)
      (by rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree (heatPoly_monic n τ).ne_zero,
        hn, natDegree_heatPoly]) hp.ne_zero
      (by rw [hp.leadingCoeff, (heatPoly_monic n τ).leadingCoeff])
    rwa [degree_eq_natDegree hp.ne_zero, hn] at this
  · have h' := heatPoly_ode n τ
    simp only [derivative_sub, smul_sub, mul_sub]
    simp only [smul_eq_C_mul] at h h' ⊢
    linear_combination h - h'

/-- `H_{n,1}` is Mathlib's probabilists' Hermite polynomial `Heₙ`, transported to `K`. -/
theorem heatPoly_one (n : ℕ) : heatPoly n (1 : K) = (hermite n).map (Int.castRingHom K) := by
  symm
  refine eq_heatPoly_of_ode (Monic.map (Int.castRingHom K) (hermite_monic n))
    (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_hermite]) ?_
  have := congrArg (Polynomial.map (Int.castRingHom K)) (hermite_ode n)
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map,
    nsmul_eq_mul] using this

/-! ### Dilation: the paper's definition of `H_{n,τ}` -/

/-- Dilating a heat polynomial multiplies its parameter by `c²`:
`(H_{n,τ}).scaleRoots c = H_{n,c²τ}`. With `τ = 1` and `c = √τ` this is the paper's definition
`H_{n,τ} = τ^{n/2} Heₙ(x/√τ)` of eq. (5) (`heatPoly_eq_scaleRoots_sqrt`,
`Score/HermiteRoots.lean`); the parameter `c²` avoids the square root and makes the identity
hold for every `c`, at `c = 0` too, where both sides are `Xⁿ`. For `c ≠ 0` it is the uniqueness
of the Hermite equation, which dilation by `c` carries from parameter `τ` to `c²τ`. -/
theorem scaleRoots_heatPoly (n : ℕ) (τ c : K) :
    (heatPoly n τ).scaleRoots c = heatPoly n (c ^ 2 * τ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_pow two_ne_zero, zero_mul, heatPoly_zero_right]
    ext i
    rw [coeff_scaleRoots, natDegree_heatPoly, coeff_X_pow]
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [ite_eq_right hi.ne, zero_pow (by lia), mul_zero]
    · have := (heatPoly_monic (K := K) i τ).coeff_natDegree
      rw [natDegree_heatPoly] at this
      simp [this]
    · rw [ite_eq_right hi.ne', coeff_eq_zero_of_natDegree_lt (by rw [natDegree_heatPoly]; exact hi),
        zero_mul]
  refine eq_heatPoly_of_ode ((monic_scaleRoots_iff c).2 (heatPoly_monic n τ))
    (by rw [natDegree_scaleRoots, natDegree_heatPoly]) ?_
  rw [scaleRoots_eq_smul_comp _ hc, natDegree_heatPoly]
  set p := heatPoly n τ with hp
  have h := heatPoly_ode n τ
  rw [← hp] at h
  have hd : ∀ q : K[X], derivative (q.comp (C c⁻¹ * X)) =
      C c⁻¹ * (derivative q).comp (C c⁻¹ * X) := fun q ↦ by
    rw [derivative_comp]
    simp
  have key := congrArg (fun q : K[X] ↦ q.comp (C c⁻¹ * X)) h
  simp only [add_comp, sub_comp, mul_comp, X_comp, C_comp, zero_comp, smul_eq_C_mul] at key
  have hC : C c ^ 2 * C c⁻¹ * C c⁻¹ = 1 := by
    rw [← C_pow, ← C_mul, ← C_mul, ← C_1]
    congr 1
    field_simp
  simp only [derivative_smul, derivative_C_mul, hd]
  simp only [smul_eq_C_mul, C_pow, C_mul]
  linear_combination (C c ^ n) * key +
    (C c ^ n * C τ * (derivative (derivative p)).comp (C c⁻¹ * X)) * hC

/-! ### Two coefficients -/

omit [CharZero K] in
/-- The coefficients of `heatOp n σ p`: every term of the operator is read off through
`coeff_iterate_derivative`. -/
theorem coeff_heatOp (σ : K) (p : K[X]) (m : ℕ) :
    (heatOp n σ p).coeff m = ∑ k ∈ range (n + 1),
      (-σ / 2) ^ k / k.factorial * ((m + 2 * k).descFactorial (2 * k) * p.coeff (m + 2 * k)) := by
  simp [heatOp_apply, coeff_iterate_derivative, nsmul_eq_mul]

omit [CharZero K] in
/-- The coefficient of `Xⁿ` in `H_{n+1,τ}` is `0`: `H_{n,τ}` has only monomials `X^{n-2k}`. -/
theorem coeff_heatPoly_succ (n : ℕ) (τ : K) : (heatPoly (n + 1) τ).coeff n = 0 := by
  rw [heatPoly, coeff_heatOp]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [coeff_X_pow, ite_eq_right (by lia)]
  simp

/-- The coefficient of `Xⁿ` in `H_{n+2,τ}` is `-τ (n+2)(n+1)/2`, the first term of the heat
expansion. -/
theorem coeff_heatPoly_add_two (n : ℕ) (τ : K) :
    (heatPoly (n + 2) τ).coeff n = -τ * ((n : K) + 2) * (n + 1) / 2 := by
  rw [heatPoly, coeff_heatOp, sum_eq_single 1]
  · rw [coeff_X_pow, ite_eq_left (by lia)]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    rw [show n + 2 * 1 = n + 2 by lia, Nat.descFactorial_succ, Nat.descFactorial_one,
      show n + 2 - 1 = n + 1 by lia]
    push_cast
    ring
  · intro k _ hk
    rw [coeff_X_pow, ite_eq_right (by lia)]
    simp
  · intro h
    exact absurd (mem_range.2 (by lia)) h

/-- Paper eq. (5) as a functional equation: `H_{n,c²τ}(c x) = cⁿ H_{n,τ}(x)`, the evaluation
form of `scaleRoots_heatPoly`. -/
theorem eval_heatPoly_mul (n : ℕ) (τ c x : K) :
    (heatPoly n (c ^ 2 * τ)).eval (c * x) = c ^ n * (heatPoly n τ).eval x := by
  rw [← scaleRoots_heatPoly, scaleRoots_eval_mul, natDegree_heatPoly]

/-! ### Convolution with `H_{n,σ}`: the heat operator, and the semigroup law -/

/-- Paper eq. (109): convolution with `H_{n,σ}` is the heat operator, on polynomials of degree
`≤ n`. -/
theorem conv_heatPoly {p : K[X]} (hp : p.natDegree ≤ n) (σ : K) :
    p ⊞[n] heatPoly n σ = heatOp n σ p := by
  rw [conv_comm, ← frozen_apply (natDegree_heatPoly n σ).le, heatPoly, ← heatOp_frozen,
    frozen_X_pow hp]

/-- Paper eq. (26): the semigroup law `H_{n,τ} ⊞[n] H_{n,σ} = H_{n,τ+σ}`. The left side is
`heatOp n σ H_{n,τ}`, which satisfies the Hermite equation with parameter `τ + σ` because the
commutator `heatOp_X_mul` turns `heatOp (X H')` into `X (heatOp H)' - σ (heatOp H)''`; the
equation determines it. -/
theorem heatPoly_conv_heatPoly (n : ℕ) (τ σ : K) :
    heatPoly n τ ⊞[n] heatPoly n σ = heatPoly n (τ + σ) := by
  rw [conv_heatPoly (natDegree_heatPoly n τ).le]
  refine eq_heatPoly_of_ode (heatOp_monic (heatPoly_monic n τ) σ)
    (by rw [natDegree_heatOp, natDegree_heatPoly]) ?_
  have h := congrArg (heatOp n σ) (heatPoly_ode n τ)
  rw [map_add, map_sub, map_smul, map_smul, map_zero,
    heatOp_X_mul ((natDegree_derivative_le _).trans (by rw [natDegree_heatPoly]; lia)),
    ← derivative_heatOp, ← derivative_heatOp] at h
  rw [add_smul]
  simp only [smul_eq_C_mul] at h ⊢
  linear_combination h

/-- The exponential law `heatOp n σ ∘ heatOp n τ = heatOp n (σ + τ)`, on polynomials of degree
`≤ 2n + 1`, deduced from the semigroup law and the associativity of `⊞[n]`. -/
theorem heatOp_heatOp {p : K[X]} (hp : p.natDegree ≤ 2 * n + 1) (σ τ : K) :
    heatOp n σ (heatOp n τ p) = heatOp n (σ + τ) p := by
  have key : ∀ {m : ℕ} {q : K[X]}, q.natDegree ≤ m →
      heatOp m σ (heatOp m τ q) = heatOp m (σ + τ) q := by
    intro m q hq
    rw [← conv_heatPoly hq, ← conv_heatPoly (natDegree_conv_le _ _), conv_assoc,
      heatPoly_conv_heatPoly, add_comm, conv_heatPoly hq]
  rw [← heatOp_eq_of_le hp (by lia : n ≤ 2 * n + 1) τ,
    ← heatOp_eq_of_le (by rw [natDegree_heatOp]; exact hp) (by lia : n ≤ 2 * n + 1) σ, key hp,
    heatOp_eq_of_le hp (by lia : n ≤ 2 * n + 1)]

end FiniteFree
