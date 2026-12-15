module

public import FiniteFreeCurves.Polynomial.RootVector
public import FiniteFreeCurves.Convolution.Derivative

@[expose] public section

/-!
# The permutation formula (paper Lemma 2.1)

The coefficient formula hides the roots. Paper Lemma 2.1 (book, ch. 4) exhibits
`P_α ⊞[n] P_β` as an average of polynomials whose roots are visible:

  `P_α ⊞[n] P_β = (n!)⁻¹ ∑_{π ∈ Sₙ} ∏ᵢ (X - αᵢ - β_{π(i)})`   (`permAvg_eq_conv`).

The proof is not the paper's (elementary symmetric polynomials and a double counting over
permutations and subsets) but an induction on `n` through a *root-splitting recursion*
(`X_sub_C_mul_conv_rootPoly`): for `P` of degree `≤ n`,

  `((X - a) P) ⊞[n+1] P_β = (n+1)⁻¹ ∑ⱼ (X - a - βⱼ) · (P ⊞[n] ∏_{i ≠ j} (X - βᵢ))`.

The recursion is a consequence of the differential-operator form of `⊞`: moving the factor
`X` across `⊞[n+1]` produces `p ⊞[n] (q - X q'/(n+1))` (`X_mul_conv`), and for `q = P_β` the
derivative `q'` is the sum of the cofactors `∏_{i ≠ j} (X - βᵢ)` (`derivative_rootPoly`),
while `q - X q'/(n+1) = -(n+1)⁻¹ ∑ⱼ βⱼ ∏_{i ≠ j} (X - βᵢ)`. On the permutation side the same
recursion is the decomposition `S_{n+1} ≃ Fin (n+1) × Sₙ` of Mathlib
(`Equiv.Perm.decomposeFin`): a permutation is the image `π(0) = j` of the first index together
with a permutation of the rest. No elementary symmetric polynomial, subset count or
transitivity argument is needed.

Everything is over an arbitrary field of characteristic zero, like the convolution itself.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The permutation average `𝓕ₙ(x, α, β) = (n!)⁻¹ ∑_π ∏ᵢ (x - αᵢ - β_{π(i)})` of paper
eq. (23), as a polynomial in `x`. -/
noncomputable def permAvg (α β : Fin n → K) : K[X] :=
  (n.factorial : K)⁻¹ • ∑ π : Equiv.Perm (Fin n), ∏ i, (X - C (α i + β (π i)))

/-- The root-splitting recursion: for `P` of degree `≤ n`,
`((X - a) P) ⊞[n+1] P_β = (n+1)⁻¹ ∑ⱼ (X - a - βⱼ) · (P ⊞[n] ∏_{i ≠ j} (X - βᵢ))`. -/
theorem X_sub_C_mul_conv_rootPoly (a : K) {P : K[X]} (hP : P.natDegree ≤ n)
    (β : Fin (n + 1) → K) :
    ((X - C a) * P) ⊞[n + 1] rootPoly β = ((n : K) + 1)⁻¹ •
      ∑ j, (X - C (a + β j)) * (P ⊞[n] ∏ i ∈ univ.erase j, (X - C (β i))) := by
  set q := rootPoly β with hq
  set Q : Fin (n + 1) → K[X] := fun j ↦ ∏ i ∈ univ.erase j, (X - C (β i))
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hD : normDeriv (n + 1) q = ((n : K) + 1)⁻¹ • ∑ j, Q j := by
    rw [normDeriv, hq, derivative_rootPoly]
    push_cast
    rfl
  have hqj : ∀ j, q = (X - C (β j)) * Q j := fun j ↦
    (mul_prod_erase _ _ (mem_univ j)).symm
  have hsum : ∑ _j : Fin (n + 1), q = ((n : K) + 1) • q := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K]
    push_cast
    rfl
  have hrem : q - X * normDeriv (n + 1) q = ((n : K) + 1)⁻¹ • ∑ j, (-(β j)) • Q j := by
    refine smul_right_injective K[X] hn ?_
    change ((n : K) + 1) • (q - X * normDeriv (n + 1) q) =
      ((n : K) + 1) • (((n : K) + 1)⁻¹ • ∑ j, (-(β j)) • Q j)
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul, hD, mul_smul_comm, smul_sub, smul_smul,
      mul_inv_cancel₀ hn, one_smul, mul_sum, ← hsum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hqj j, smul_eq_C_mul, C_neg]
    ring
  simp_rw [sub_mul, ← smul_eq_C_mul, conv_sub_left, conv_smul_left, X_mul_conv hP, conv_succ hP,
    hrem, hD, conv_smul_right, conv_sum]
  simp only [smul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [conv_smul_right, smul_eq_C_mul, C_neg, C_add]
  ring

/-- Paper Lemma 2.1: the permutation formula for finite free convolution. -/
theorem permAvg_eq_conv (α β : Fin n → K) : permAvg α β = rootPoly α ⊞[n] rootPoly β := by
  induction n with
  | zero =>
    have h : ∀ γ : Fin 0 → K, rootPoly γ = X ^ 0 := fun γ ↦ by simp [rootPoly]
    rw [h, h, X_pow_conv (by simp), permAvg]
    simp
  | succ n ih =>
    have hfact : ((n + 1).factorial : K)⁻¹ = ((n : K) + 1)⁻¹ * (n.factorial : K)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_inv]
    rw [rootPoly_succ, X_sub_C_mul_conv_rootPoly (α 0) (natDegree_rootPoly _).le β, permAvg,
      ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, hfact, mul_smul,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    -- the cofactor of `β p` is `P_{β'}` for `β' = β ∘ swap 0 p ∘ succ`
    have hβ : rootPoly (fun r ↦ β (Equiv.swap 0 p r.succ)) =
        ∏ i ∈ univ.erase p, (X - C (β i)) := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero (β p))
      rw [Finset.mul_prod_erase univ (fun i ↦ X - C (β i)) (mem_univ p)]
      change _ = rootPoly β
      simp [← rootPoly_comp_perm β (Equiv.swap 0 p), rootPoly_succ]
    rw [← hβ, ← ih, permAvg, mul_smul_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]

end FiniteFree
