module

public import FiniteFreeCurves.Convolution.Def
public import FiniteFreeCurves.Polynomial.Affine
public import ToMathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Covariance of `⊞[n]` under translation

The most basic form of translation covariance (book, ch. 4): convolution with the point mass
`(X - a)ⁿ` is translation by `a`,

  `(X - C a) ^ n ⊞[n] q = taylor (-a) q`,

for every `q` of degree `≤ n`. It follows from the differential-operator form
`conv_eq_sum_iterate_derivative`: the coefficients of `(X - a)ⁿ` turn the operator into
`∑ₖ (-a)ᵏ/k! · ∂ᵏ`, the Taylor expansion. This is the identity from which the covariance
statements for root vectors follow once associativity is available. (The Walsh subproject
does *not* use it: the corresponding diagonal restriction there is
`Walsh.pair_X_sub_C_pow`, proved directly from `Polynomial.coeff_X_add_C_pow`, and nothing
under `Walsh/` imports this module.)

The second half of the file is translation covariance proper:
`taylor a p ⊞[n] taylor b q = taylor (a + b) (p ⊞[n] q)`. It also follows from the
differential-operator form, because `taylor s` is linear and commutes with `derivative`
(`Polynomial.iterate_derivative_taylor`, `ToMathlib/Algebra/Polynomial/Taylor.lean`). The Fujie
subproject uses it to move an atom `a + b` of `p ⊞[n] q` to the origin, where multiplicities are
trailing degrees (`Convolution/Multiplicity.lean`).

The third part is dilation covariance, in its two normalizations. `scaleRoots`
commutes with `⊞[n]` on polynomials of degree exactly `n`, with no hypothesis on the scale
factor, straight from the coefficient formula (`scaleRoots_conv`); for root vectors,
`P_{cα} ⊞[n] P_{cβ}` is the dilation of `P_α ⊞[n] P_β` (`rootPoly_smul_conv`). Substituting
`cX` for the *variable* instead — which is not the same thing, and is what survives when the
roots run off to infinity — costs a factor `cⁿ`: `p(cX) ⊞[n] q(cX) = cⁿ (p ⊞[n] q)(cX)`
(`comp_C_mul_X_conv`), the identity behind the rescaled polynomial of a collision
(`Tangent/Convolution.lean`).

The file closes with the two facts about `P_α ⊞[n] P_β` that every consumer needs before it can
speak of its roots: it is monic (`monic_rootPoly_conv`) and it has degree `n`
(`natDegree_rootPoly_conv`). The additivity of mean and variance is in
`Convolution/Moments.lean`: it is a statement about real root vectors and needs
the statistics of `Polynomial/Statistics.lean`, while everything here is an identity of
polynomials over an arbitrary field of characteristic zero.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

open Nat in
/-- Convolution with the point mass `(X - a)ⁿ` is translation by `a`. -/
theorem pow_X_sub_C_conv (a : K) {q : K[X]} (hq : q.natDegree ≤ n) :
    (X - C a) ^ n ⊞[n] q = taylor (-a) q := by
  rw [conv_comm, conv_eq_sum_iterate_derivative hq]
  ext m
  rw [finsetSum_coeff, taylor_coeff,
    eval_eq_sum_range' (n := n + 1) ((q.natDegree_hasseDeriv_le m).trans_lt (by lia))]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have h4 : (n ! : K) ≠ 0 := cast_ne_zero.mpr n.factorial_ne_zero
  have h5 : (m ! : K) ≠ 0 := cast_ne_zero.mpr m.factorial_ne_zero
  have h7 : ((n - k)! : K) ≠ 0 := cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h1 : ((m + k)! : K) = (m ! : K) * (m + k).descFactorial k := by
    rw [← cast_mul, ← factorial_mul_descFactorial (k.le_add_left m), Nat.add_sub_cancel]
  have hd : ((m + k).descFactorial k : K) = (m + k)! / m ! := by
    rw [eq_div_iff h5, h1]
    ring
  have hc1 : ((k + m).choose m : K) = (m + k)! / (k ! * m !) := by
    rw [k.add_comm, Nat.cast_choose K (m.le_add_right k), m.add_sub_cancel_left k]
    congr 1
    exact mul_comm _ _
  have hc2 : (n.choose k : K) = n ! / (k ! * (n - k)!) :=
    Nat.cast_choose K (by lia)
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_iterate_derivative, hasseDeriv_coeff, sub_eq_add_neg,
    ← C_neg, coeff_X_add_C_pow, Nat.sub_sub_self (by lia), choose_symm (by lia), smul_eq_mul,
    nsmul_eq_mul, hd, hc1, hc2, add_comm k m]
  field_simp

/-- Convolution with the point mass at the origin is the identity, in root-vector form:
`P_0 = Xⁿ` is the unit of `⊞[n]` on polynomials of degree `≤ n`. -/
theorem rootPoly_zero_conv {q : K[X]} (hq : q.natDegree ≤ n) :
    rootPoly (0 : Fin n → K) ⊞[n] q = q := by
  rw [show (0 : Fin n → K) = fun _ ↦ (0 : K) from rfl, rootPoly_const,
    pow_X_sub_C_conv 0 hq, neg_zero, taylor_zero]

/-- Convolving a root vector with a point mass translates it: `P_ρ ⊞[n] P_{b 1} = P_{ρ + b}`.
This is `pow_X_sub_C_conv` read on root vectors, and `rootPoly_zero_conv` is its case `b = 0`. -/
theorem conv_rootPoly_const (ρ : Fin n → K) (b : K) :
    rootPoly ρ ⊞[n] rootPoly (fun _ : Fin n ↦ b) = rootPoly (fun i ↦ ρ i + b) := by
  rw [rootPoly_const, conv_comm, pow_X_sub_C_conv b (natDegree_rootPoly ρ).le, taylor_rootPoly]
  exact congrArg rootPoly (funext fun i ↦ by ring)

/-- Evaluated form: `((X - a)ⁿ ⊞[n] q)(x) = q(x - a)`. -/
theorem eval_pow_X_sub_C_conv (a : K) {q : K[X]} (hq : q.natDegree ≤ n) (x : K) :
    ((X - C a) ^ n ⊞[n] q).eval x = q.eval (x - a) := by
  rw [pow_X_sub_C_conv a hq, taylor_eval, sub_eq_add_neg]

/-! ### Translation covariance -/

/-- Translation covariance in the left argument: `taylor s p ⊞[n] q = taylor s (p ⊞[n] q)` for
`p` of degree `≤ n`. -/
theorem taylor_conv (s : K) {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    taylor s p ⊞[n] q = taylor s (p ⊞[n] q) := by
  rw [conv_eq_sum_iterate_derivative hp, conv_eq_sum_iterate_derivative (by rwa [natDegree_taylor]),
    map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, iterate_derivative_taylor]

/-- Translation covariance in the right argument. -/
theorem conv_taylor (s : K) (p : K[X]) {q : K[X]} (hq : q.natDegree ≤ n) :
    p ⊞[n] taylor s q = taylor s (p ⊞[n] q) := by
  rw [conv_comm, taylor_conv s hq, conv_comm]

/-- Translation covariance: translating the inputs by `a` and `b` translates `p ⊞[n] q` by
`a + b`. -/
theorem taylor_conv_taylor (a b : K) {p q : K[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    taylor a p ⊞[n] taylor b q = taylor (a + b) (p ⊞[n] q) := by
  rw [taylor_conv a hp, conv_taylor b _ hq, taylor_taylor]

/-! ### Dilation covariance -/

/-- Dilation covariance: `scaleRoots` commutes with `⊞[n]` on polynomials of degree exactly
`n`. No hypothesis on `c`: at `c = 0` both sides are the product of the leading coefficients
times `Xⁿ`. -/
theorem scaleRoots_conv {p q : K[X]} (hp : p.natDegree = n) (hq : q.natDegree = n) (c : K) :
    p.scaleRoots c ⊞[n] q.scaleRoots c = (p ⊞[n] q).scaleRoots c := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hpq : (p ⊞[n] q).natDegree = n :=
    natDegree_conv (by rw [← hp]; exact leadingCoeff_ne_zero.2 hp0)
      (by rw [← hq]; exact leadingCoeff_ne_zero.2 hq0)
  ext m
  rcases le_or_gt m n with hm | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
    rw [coeff_scaleRoots, hpq, coeff_conv _ _ hk, coeff_conv _ _ hk, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [mem_antidiagonal] at hij
    rw [coeff_scaleRoots, coeff_scaleRoots, hp, hq, Nat.sub_sub_self (by lia),
      Nat.sub_sub_self (by lia), Nat.sub_sub_self hk, ← hij, pow_add]
    ring
  · rw [coeff_conv_of_lt _ _ hm, coeff_scaleRoots, coeff_conv_of_lt _ _ hm, zero_mul]

/-- Dilation covariance for root vectors: `P_{cα} ⊞[n] P_{cβ}` is the dilation by `c` of
`P_α ⊞[n] P_β`. No hypothesis on `c`. -/
theorem rootPoly_smul_conv (c : K) (α β : Fin n → K) :
    rootPoly (c • α) ⊞[n] rootPoly (c • β) = (rootPoly α ⊞[n] rootPoly β).scaleRoots c := by
  rw [← scaleRoots_rootPoly, ← scaleRoots_rootPoly,
    scaleRoots_conv (natDegree_rootPoly α) (natDegree_rootPoly β)]

omit [CharZero K] in
/-- Dilation of the *variable* rather than of the roots: substituting `cX` in both inputs
multiplies the substitution in the output by `cⁿ`,

  `p(cX) ⊞[n] q(cX) = cⁿ · (p ⊞[n] q)(cX)`.

Straight from the coefficient formula, with no hypothesis on `p`, `q` or `c`: the weight of
`(i, j)` pairs `p.coeff (n-i)` with `q.coeff (n-j)` in degree `n - i - j`, and
`(n-i) + (n-j) = n + (n-i-j)`. This is the normalization in which the *rescaled* polynomial of
a collision is computed (`Tangent/Convolution.lean`), where the roots of the two inputs run off
to infinity as `c → 0` and `scaleRoots_conv` says nothing. -/
theorem comp_C_mul_X_conv (c : K) (p q : K[X]) :
    p.comp (C c * X) ⊞[n] q.comp (C c * X) = c ^ n • (p ⊞[n] q).comp (C c * X) := by
  ext m
  rcases le_or_gt m n with hm | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
    rw [coeff_conv _ _ hk, AddMonoidAlgebra.coeff_smul_apply, comp_C_mul_X_coeff, coeff_conv _ _ hk,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    have hexp : (n - ij.1) + (n - ij.2) = n + (n - k) := by lia
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
    calc convWeight K n ij.1 ij.2 * (p.coeff (n - ij.1) * c ^ (n - ij.1)) *
          (q.coeff (n - ij.2) * c ^ (n - ij.2))
        = convWeight K n ij.1 ij.2 * p.coeff (n - ij.1) * q.coeff (n - ij.2) *
            (c ^ ((n - ij.1) + (n - ij.2))) := by rw [pow_add]; ring
      _ = c ^ n * (convWeight K n ij.1 ij.2 * p.coeff (n - ij.1) * q.coeff (n - ij.2) *
            c ^ (n - k)) := by rw [hexp, pow_add]; ring
  · rw [coeff_conv_of_lt _ _ hm, AddMonoidAlgebra.coeff_smul_apply, comp_C_mul_X_coeff,
      coeff_conv_of_lt _ _ hm, smul_eq_mul, zero_mul, mul_zero]

/-! ### Monicity and degree of `P_α ⊞[n] P_β` -/

/-- `P_α ⊞[n] P_β` is monic. -/
theorem monic_rootPoly_conv (α β : Fin n → K) : (rootPoly α ⊞[n] rootPoly β).Monic :=
  conv_monic (rootPoly_monic α) (rootPoly_monic β) (natDegree_rootPoly α) (natDegree_rootPoly β)

/-- `P_α ⊞[n] P_β` has degree `n`. -/
theorem natDegree_rootPoly_conv (α β : Fin n → K) : (rootPoly α ⊞[n] rootPoly β).natDegree = n :=
  natDegree_conv (by rw [coeff_rootPoly_self]; exact one_ne_zero)
    (by rw [coeff_rootPoly_self]; exact one_ne_zero)

end FiniteFree
