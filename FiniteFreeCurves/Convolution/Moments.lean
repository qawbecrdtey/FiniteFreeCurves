module

public import FiniteFreeCurves.Convolution.Covariance
public import FiniteFreeCurves.Polynomial.Statistics

@[expose] public section

/-!
# Additivity of the first two moments under `⊞[n]`, and of the third for centered inputs

Paper eq. (31) at `t = 0` (book, ch. 4): the first two moments of the roots add under the
convolution. For root vectors `α β : Fin n → ℝ` and the sorted root vector `γ` of
`P_α ⊞[n] P_β`,

  `∑γ = ∑α + ∑β`,  `∑γ² = ∑α² + ∑β² + 2n ᾱ β̄`,  `Var γ = Var α + Var β`,

and, for *centered* inputs, `∑γ³ = ∑α³ + ∑β³` (`sum_cube_sortedRoots_conv`) — the additivity of
the third free cumulant, which the paper uses only in degree three, inside its proof of the
stability conjecture (`Outlook/Stability.lean`). The fourth central moment does not add.

The proof is a coefficient computation. The three top coefficients of `p ⊞[n] q` are read off
the coefficient formula (`coeff_conv_succ`, `coeff_conv_add_two`, `coeff_conv_add_three`; the
only weights involved that are not `1` are `convWeight n 1 1 = (n-1)/n` and
`convWeight n 1 2 = (n-2)/n`, computed here as `convWeight_one_one` and `convWeight_one_two`),
and these identities are unconditional statements about polynomials over any field of
characteristic zero. Vieta's formulas for `P_α` (`coeff_rootPoly_succ`,
`two_mul_coeff_rootPoly`, `six_mul_coeff_rootPoly`, `Polynomial/RootVector.lean`) then turn them
into statements about the root vectors, applied to `α`, to `β`, and to `γ`, for which
`P_γ = P_α ⊞[n] P_β` (`rootPoly_sortedRoots`). Centering the inputs makes the coefficient of
`Xⁿ⁻¹` vanish, which is why the third identity is stated for centered inputs: uncentered it
would carry two correction terms.

This is the one module of `Convolution/` that imports `Polynomial/Statistics.lean`: everything
else there is an identity of polynomials over an arbitrary field of characteristic zero.

Only the statements about the roots need `P_α ⊞[n] P_β` to be real-rooted, so only they carry
the hypothesis `hr`. It is discharged by Walsh's theorem in every application, but it is kept as
a hypothesis so that this file does not depend on the Walsh subproject;
`Convolution/RealRooted.lean` does not re-export these statements without it, so a consumer
discharges it at the point of use by passing `realRooted_rootPoly_conv`.

The small degrees, where the coefficient of `Xⁿ⁻²` or of `Xⁿ⁻³` does not exist, are handled
inside `sum_sq_sortedRoots_conv` and `sum_cube_sortedRoots_conv`, so that no statement carries a
hypothesis on `n`.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The two top coefficients -/

/-- The weight `convWeight n 1 1 = (n-1)/n`, the only weight of the two top coefficients that
is not `1`. -/
theorem convWeight_one_one (n : ℕ) : convWeight K (n + 2) 1 1 = ((n : K) + 1) / (n + 2) := by
  rw [convWeight, show n + 2 - 1 = n + 1 by lia, show n + 2 - (1 + 1) = n by lia,
    (n + 1).factorial_succ, n.factorial_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h3 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
  push_cast
  rw [show ((n : K) + 1 + 1) = n + 2 by ring]
  field_simp

/-- The coefficient of `Xⁿ` in `p ⊞[n+1] q`: `c₁ = a₁ + b₁` in the paper's notation. -/
theorem coeff_conv_succ (p q : K[X]) :
    (p ⊞[n + 1] q).coeff n = p.coeff (n + 1) * q.coeff n + p.coeff n * q.coeff (n + 1) := by
  have h := coeff_conv (n := n + 1) p q (k := 1) (by lia)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one] at h
  simpa [convWeight_zero_left, convWeight_zero_right] using h

/-- The coefficient of `Xⁿ` in `p ⊞[n+2] q`: `c₂ = a₂ + b₂ + (n+1)/(n+2) · a₁ b₁` in the
paper's notation. -/
theorem coeff_conv_add_two (p q : K[X]) :
    (p ⊞[n + 2] q).coeff n = p.coeff (n + 2) * q.coeff n +
      ((n : K) + 1) / (n + 2) * (p.coeff (n + 1) * q.coeff (n + 1)) +
      p.coeff n * q.coeff (n + 2) := by
  have h := coeff_conv (n := n + 2) p q (k := 2) (by lia)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ, sum_range_one] at h
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, show n + 2 - 1 = n + 1 by lia,
    show 2 - 1 = 1 by rfl, convWeight_zero_left, convWeight_zero_right, convWeight_one_one] at h
  rw [h]
  ring

/-- The weight `convWeight n 1 2 = (n-2)/n`, the only weight of the third coefficient that is
not `1`. -/
theorem convWeight_one_two (n : ℕ) : convWeight K (n + 3) 1 2 = ((n : K) + 1) / (n + 3) := by
  rw [convWeight, show n + 3 - 1 = n + 2 by lia, show n + 3 - 2 = n + 1 by lia,
    show n + 3 - (1 + 2) = n by lia, (n + 2).factorial_succ, n.factorial_succ]
  have h1 : ((n + 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  have h2 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h3 : ((n : K) + 3) ≠ 0 := by exact_mod_cast (n + 2).succ_ne_zero
  push_cast
  rw [show ((n : K) + 2 + 1) = n + 3 by ring]
  field_simp

/-- The coefficient of `Xⁿ` in `p ⊞[n+3] q`: `c₃ = a₃ + b₃ + (n+1)/(n+3) · (a₂b₁ + a₁b₂)` in the
paper's notation. -/
theorem coeff_conv_add_three (p q : K[X]) :
    (p ⊞[n + 3] q).coeff n = p.coeff (n + 3) * q.coeff n +
      ((n : K) + 1) / (n + 3) * (p.coeff (n + 2) * q.coeff (n + 1)) +
      ((n : K) + 1) / (n + 3) * (p.coeff (n + 1) * q.coeff (n + 2)) +
      p.coeff n * q.coeff (n + 3) := by
  have hw : convWeight K (n + 3) 2 1 = ((n : K) + 1) / (n + 3) := by
    rw [convWeight_comm, convWeight_one_two]
  have h := coeff_conv (n := n + 3) p q (k := 3) (by lia)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one] at h
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, show n + 3 - 1 = n + 2 by lia,
    show n + 3 - 2 = n + 1 by lia, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
    convWeight_zero_left, convWeight_zero_right, convWeight_one_two, hw] at h
  rw [h]
  ring

/-! ### Additivity of mean and variance -/

section Real

variable (α β : Fin n → ℝ)

/-- The sum of the roots of `P_α ⊞[n] P_β` is `∑α + ∑β`, in sorted-root form. -/
theorem sum_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∑ i, sortedRoots n (rootPoly α ⊞[n] rootPoly β) i = ∑ i, α i + ∑ i, β i := by
  have hγ := rootPoly_sortedRoots (monic_rootPoly_conv α β) (natDegree_rootPoly_conv α β) hr
  cases n with
  | zero => simp
  | succ m =>
    have h := congrArg (fun r : ℝ[X] ↦ r.coeff m) hγ
    simp only [coeff_rootPoly_succ, coeff_conv_succ, coeff_rootPoly_self] at h
    linarith

/-- Paper eq. (31) at `t = 0`: `∑γ² = ∑α² + ∑β² + 2n ᾱ β̄` for the sorted root vector `γ` of
`P_α ⊞[n] P_β`. -/
theorem sum_sq_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∑ i, sortedRoots n (rootPoly α ⊞[n] rootPoly β) i ^ 2 =
      ∑ i, α i ^ 2 + ∑ i, β i ^ 2 + 2 * n * (𝔼 i, α i) * (𝔼 i, β i) := by
  have hγ := rootPoly_sortedRoots (monic_rootPoly_conv α β) (natDegree_rootPoly_conv α β) hr
  have hs := sum_sortedRoots_conv α β hr
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β)
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rcases n with _ | _ | m
  · simp
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs ⊢
    rw [hs]
    push_cast
    ring
  · have h := congrArg (fun r : ℝ[X] ↦ r.coeff m) hγ
    simp only [coeff_conv_add_two, coeff_rootPoly_succ, coeff_rootPoly_self] at h
    have hγ2 := two_mul_coeff_rootPoly γ
    have hα2 := two_mul_coeff_rootPoly α
    have hβ2 := two_mul_coeff_rootPoly β
    have key : ∑ i, γ i ^ 2 = ∑ i, α i ^ 2 + ∑ i, β i ^ 2 +
        2 * (1 - ((m : ℝ) + 1) / (m + 2)) * (∑ i, α i) * (∑ i, β i) := by
      linear_combination hγ2 - hα2 - hβ2 - 2 * h + (∑ i, γ i + ∑ i, α i + ∑ i, β i) * hs
    rw [key]
    push_cast
    field_simp
    ring

/-- The third central moment adds under `⊞[n]`: for *centered* inputs the sorted root vector
`γ` of `P_α ⊞[n] P_β` has `∑ γᵢ³ = ∑ αᵢ³ + ∑ βᵢ³`. With `∑α = ∑β = 0` the coefficient of
`Xⁿ⁻¹` vanishes in both inputs, so the three coefficient formulas collapse to `eₖ(γ) = eₖ(α) +
eₖ(β)` for `k ≤ 3`, and `p₃ = 3e₃` when `e₁ = 0`. The degrees `n ≤ 2` are degenerate: there a
centered root vector already has `∑ρ³ = 0`.

The paper uses this only in degree three, inside its proof of the stability conjecture (its
eq. (102), `Outlook/Stability.lean`), but it holds in every degree — it is the additivity of
the third free cumulant, the next one after the mean (`sum_sortedRoots_conv`) and the variance
(`variance_sortedRoots_conv`). The fourth central moment does *not* add. -/
theorem sum_cube_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β))
    (hα : ∑ i, α i = 0) (hβ : ∑ i, β i = 0) :
    ∑ i, sortedRoots n (rootPoly α ⊞[n] rootPoly β) i ^ 3 = ∑ i, α i ^ 3 + ∑ i, β i ^ 3 := by
  -- in degree at most two a centered root vector already has vanishing third moment
  have key : ∀ (k : ℕ) (ρ : Fin k → ℝ), k ≤ 2 → ∑ i, ρ i = 0 → ∑ i, ρ i ^ 3 = 0 := by
    intro k ρ hk h
    match k, hk with
    | 0, _ => simp
    | 1, _ =>
      simp only [Fin.sum_univ_one] at h ⊢
      rw [h]
      ring
    | 2, _ =>
      simp only [Fin.sum_univ_two] at h ⊢
      linear_combination (ρ 0 ^ 2 - ρ 0 * ρ 1 + ρ 1 ^ 2) * h
  have hγ := rootPoly_sortedRoots (monic_rootPoly_conv α β) (natDegree_rootPoly_conv α β) hr
  have hs : ∑ i, sortedRoots n (rootPoly α ⊞[n] rootPoly β) i = 0 := by
    rw [sum_sortedRoots_conv α β hr, hα, hβ, add_zero]
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β)
  rcases le_or_gt n 2 with hn | hn
  · rw [key n γ hn hs, key n α hn hα, key n β hn hβ, add_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by lia⟩
    have h := congrArg (fun r : ℝ[X] ↦ r.coeff m) hγ
    simp only [coeff_conv_add_three, coeff_rootPoly_self, coeff_rootPoly_succ, hα, hβ] at h
    have hγ3 := six_mul_coeff_rootPoly γ
    have hα3 := six_mul_coeff_rootPoly α
    have hβ3 := six_mul_coeff_rootPoly β
    rw [hs] at hγ3
    rw [hα] at hα3
    rw [hβ] at hβ3
    linear_combination (-1 / 2 : ℝ) * hγ3 + (1 / 2 : ℝ) * hα3 + (1 / 2 : ℝ) * hβ3 - 3 * h

/-- The sum of the roots of `P_α ⊞[n] P_β` is `∑α + ∑β`. -/
theorem sum_roots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    (rootPoly α ⊞[n] rootPoly β).roots.sum = ∑ i, α i + ∑ i, β i := by
  have hc : (rootPoly α ⊞[n] rootPoly β).roots.card = n :=
    hr.natDegree_eq_card_roots.symm.trans (natDegree_rootPoly_conv α β)
  rw [← univ_val_map_sortedRoots hc, ← sum_eq_multiset_sum]
  exact sum_sortedRoots_conv α β hr

/-- Paper eq. (31) at `t = 0`, for the root multiset. -/
theorem sum_sq_roots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    ((rootPoly α ⊞[n] rootPoly β).roots.map (· ^ 2)).sum =
      ∑ i, α i ^ 2 + ∑ i, β i ^ 2 + 2 * n * (𝔼 i, α i) * (𝔼 i, β i) := by
  have hc : (rootPoly α ⊞[n] rootPoly β).roots.card = n :=
    hr.natDegree_eq_card_roots.symm.trans (natDegree_rootPoly_conv α β)
  rw [← univ_val_map_sortedRoots hc, Multiset.map_map, ← sum_eq_multiset_sum]
  exact sum_sq_sortedRoots_conv α β hr

/-- Means add under convolution. -/
theorem expect_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    𝔼 i, sortedRoots n (rootPoly α ⊞[n] rootPoly β) i = 𝔼 i, α i + 𝔼 i, β i := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [sum_sortedRoots_conv α β hr, add_div]

/-- Variances add under convolution. -/
theorem variance_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    variance (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) = variance α + variance β := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [variance]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [variance_eq_sum_sq_div_sub_sq, sum_sq_sortedRoots_conv α β hr,
      expect_sortedRoots_conv α β hr]
    field_simp
    ring

/-- Paper eq. (48): the centered form of the second-moment identity. The squared norms of
the *centered* root vectors add, with no `2n ᾱ β̄` correction — variance additivity, cleared of
the `n⁻¹`. This is the identity that makes the radial direction `α° ⊕ β°` norm-preserving for
the Jacobian (`Curve/SingularDirection.lean`). -/
theorem sum_sq_balance_sortedRoots_conv (hr : RealRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∑ i, Fintype.balance (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) i ^ 2 =
      ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 := by
  rw [sum_sq_balance, sum_sq_balance, sum_sq_balance, variance_sortedRoots_conv α β hr]
  ring

end Real

end FiniteFree
