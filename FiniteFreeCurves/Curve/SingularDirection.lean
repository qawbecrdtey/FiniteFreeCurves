module

public import FiniteFreeCurves.Curve.Split
public import FiniteFreeCurves.Curve.Defect
public import FiniteFreeCurves.Score.Transport

@[expose] public section

/-!
# Corollary 1.3: the unit singular direction

Paper Corollary 1.3 and equations (47), (48) (book, ch. 12). On the separately centered
space `𝒱` the Jacobian of the root map is a contraction (`sum_sq_jacobian_le`,
`Curve/Stam.lean`); this file says that the norm-preserving directions are precisely the
multiples of the radial direction `α° ⊕ β°`. For `n ≥ 2` that direction is nonzero, so the
operator norm of `J|_𝒱` is exactly `1` and the singular value `1` is simple. The statements
carry no hypothesis on `n`: for `n ≤ 1` the space `𝒱` is `{0}`, `J|_𝒱` is the zero map with no
singular value `1`, and they hold trivially.

The two halves are proved separately, and only one of them uses the matrix defect:

* `jacobian_balance` (paper eq. (47)) and `sum_sq_jacobian_balance` (paper eq. (48)) say that
  the radial direction is norm-preserving, so `1` *is* a singular value when `n ≥ 2`. Neither
  uses a determinantal representation. Eq. (47) is the derivative at `t = 0` of the explicit
  factorization of `Curve/Split.lean` at `a = b = 0`, `c = 1`: there the output roots are
  `γᵢ + tγ°ᵢ`, that is `γ̄ + (1 + t)γ°ᵢ`, which is increasing in `i` for every `t > -1` and hence
  *is* the ordered root vector near `t = 0`; so the chain rule and `HasDerivAt.unique` identify
  `J(α° ⊕ β°)` with `γ°`. Eq. (48) is variance additivity (`sum_sq_balance_sortedRoots_conv`,
  `Convolution/Moments.lean`).
* `sum_sq_jacobian_eq_iff` is the corollary itself, in the form "the singular value `1` is
  simple". Its forward direction goes through the matrix defect, and with it through the
  *Hermitian* pencil (`defect_eq_zero_iff`, `Curve/Defect.lean`). The remaining assertion of the
  paper's statement, that `1` is the *operator* norm, is `sum_sq_jacobian_le` (`Curve/Stam.lean`)
  together with `sum_sq_jacobian_balance`; it is not restated as a single declaration, because
  `‖J|_𝒱‖` would need the restricted operator and its norm, which is exactly what this file is
  arranged to avoid.

The paper's kernel formulation `ker(I_𝒱 - (J|_𝒱)* (J|_𝒱)) = span{α° ⊕ β°}` is replaced by the
norm equality it is equivalent to — the two agree because `I - J*J` is positive semidefinite
on `𝒱`, and a positive semidefinite operator kills every vector on which its quadratic form
vanishes — which avoids defining the adjoint of a restricted map.

`splitLocus_inf_separatelyCentered` describes the split locus inside `𝒱`. It lives
here rather than in `Curve/Split.lean` because it is the only statement about the split locus
that mentions `𝒱`, and keeping `𝒱` out of `Curve/Split.lean` is what keeps the classification
independent of the score machinery of `Score/Transport.lean`.

Paper Remark 1.4 — both simplicity hypotheses are needed, since for `P_β = xⁿ` the output is
`P_α` and every centered direction `u ⊕ 0` preserves norm, a space of dimension `n - 1` — has
nothing to state: the remark is precisely that `sum_sq_jacobian_eq_iff` does not apply, its
hypothesis `Function.Injective β` failing.
-/

open Polynomial Finset Filter Topology
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-! ### The radial direction is norm-preserving -/

/-- Paper eq. (47): the Jacobian sends the radial direction to the
radial direction, `J(α° ⊕ β°) = γ°`. Differentiating the explicit factorization of the split
curve at `a = b = 0`, `c = 1`. -/
theorem jacobian_balance (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    jacobian α β (Fintype.balance α, Fintype.balance β) = Fintype.balance (rootMap α β) := by
  -- the output roots of the dilation move affinely, and stay ordered for `t > -1`
  have hkey : ∀ t : ℝ, 0 ≤ 1 + t →
      rootMap (α + t • Fintype.balance α) (β + t • Fintype.balance β) =
        fun i ↦ rootMap α β i + t * Fintype.balance (rootMap α β) i := by
    intro t ht
    have hab : ∀ ρ : Fin n → ℝ,
        (0 : ℝ) • (1 : Fin n → ℝ) + (1 : ℝ) • Fintype.balance ρ = Fintype.balance ρ := by
      intro ρ; simp
    have h := curvePoly_smul_one_add_smul_balance α β 0 0 1 1 t
    rw [hab, hab] at h
    have hcurve : rootPoly (α + t • Fintype.balance α) ⊞[n] rootPoly (β + t • Fintype.balance β)
        = rootPoly fun i ↦ rootMap α β i + t * Fintype.balance (rootMap α β) i := by
      rw [← curvePoly_one, h]
      congr 1 with i
      simp
    rw [rootMap, hcurve, sortedRoots_rootPoly]
    intro i j hij
    have hγ := monotone_rootMap α β hij
    simp only [Fintype.balance_apply]
    linarith [mul_nonneg ht (sub_nonneg.2 hγ)]
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      rootMap (α + t • Fintype.balance α) (β + t • Fintype.balance β) =
        fun i ↦ rootMap α β i + t * Fintype.balance (rootMap α β) i := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact hkey t (by linarith [Set.mem_Ioi.1 ht])
  have hlin : HasDerivAt
      (fun t : ℝ ↦ fun i ↦ rootMap α β i + t * Fintype.balance (rootMap α β) i)
      (Fintype.balance (rootMap α β)) 0 :=
    hasDerivAt_pi.2 fun i ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (Fintype.balance (rootMap α β) i)).const_add (rootMap α β i)
  exact (hasDerivAt_rootMap_line hout (Fintype.balance α) (Fintype.balance β)).unique
    (hlin.congr_of_eventuallyEq hev)

/-- Paper Corollary 1.3, first assertion: the radial direction is
norm-preserving. For `n ≥ 2` it is nonzero (a simple output of degree `n ≥ 2` cannot come from
two constant root vectors), so `1` is a singular value of `J|_𝒱`; for `n ≤ 1` it is zero. It is
eq. (47) above followed by eq. (48), which is `sum_sq_balance_sortedRoots_conv`
(`Convolution/Moments.lean`) — variance additivity in centered form. -/
theorem sum_sq_jacobian_balance (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∑ i, jacobian α β (Fintype.balance α, Fintype.balance β) i ^ 2 =
      ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 := by
  rw [jacobian_balance hout]
  exact sum_sq_balance_sortedRoots_conv α β (realRooted_rootPoly_conv α β)

/-! ### The split locus meets the centered space in the radial line -/

/-- The split locus meets the separately centered space
`𝒱` exactly in the radial line. A velocity of the split locus is separately centered precisely
when both its translation speeds vanish, since `∑ᵢ (a + c α°ᵢ) = n a`. No hypothesis is
needed: for `n = 0` both sides are the trivial submodule. -/
theorem splitLocus_inf_separatelyCentered (α β : Fin n → ℝ) :
    splitLocus α β ⊓ separatelyCentered n =
      Submodule.span ℝ
        {((Fintype.balance α, Fintype.balance β) : (Fin n → ℝ) × (Fin n → ℝ))} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Submodule.ext fun w ↦ by
      rw [show w = 0 from by ext i <;> exact i.elim0]
      simp
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.2 fun w hw ↦ ?_)
  · obtain ⟨a, b, c, hu, hv⟩ := (mem_splitLocus_iff w.1 w.2).1 hw.1
    have hna : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have ha : a = 0 := by
      have h := (mem_separatelyCentered.1 hw.2).1
      rw [hu, sum_smul_one_add_smul_balance] at h
      exact (mul_eq_zero.1 h).resolve_left hna
    have hb : b = 0 := by
      have h := (mem_separatelyCentered.1 hw.2).2
      rw [hv, sum_smul_one_add_smul_balance] at h
      exact (mul_eq_zero.1 h).resolve_left hna
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    refine Prod.ext ?_ ?_
    · rw [hu, ha, zero_smul, zero_add]; rfl
    · rw [hv, hb, zero_smul, zero_add]; rfl
  · rw [Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨(mem_splitLocus_iff _ _).2 ⟨0, 0, 1, by simp, by simp⟩,
      balance_mem_separatelyCentered α β⟩

/-! ### The corollary -/

/-- Paper Corollary 1.3: on the separately centered space the Jacobian
of the root map preserves the norm exactly along the radial line — that is, for `n ≥ 2`, the
singular value `1` of `J|_𝒱` is simple. That `1` is the operator norm is the other two halves of
the paper's statement, and they are Lean theorems too: the bound is `sum_sq_jacobian_le`
(`Curve/Stam.lean`, not imported here), and it is attained at the radial direction by
`sum_sq_jacobian_balance` above.

Both inputs must be simple: for `β = 0` every centered `u ⊕ 0` preserves norm (paper
Remark 1.4). The equivalence needs no hypothesis on `n`: in degree `n ≤ 1` the space `𝒱` is
`{0}` and both sides hold, but there `J|_𝒱` is the zero map, with no singular value `1`. -/
theorem sum_sq_jacobian_eq_iff (hα : Function.Injective α) (hβ : Function.Injective β)
    {u v : Fin n → ℝ} (hw : (u, v) ∈ separatelyCentered n) :
    ∑ i, jacobian α β (u, v) i ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 ↔
      ∃ c : ℝ, (u, v) = c • (Fintype.balance α, Fintype.balance β) := by
  have hout := simpleRooted_conv_of_injective_left hα β
  constructor
  · intro h
    have hu0 : (𝔼 i, u i) = 0 := by
      rw [Fintype.expect_eq_sum_div_card, (mem_separatelyCentered.1 hw).1, zero_div]
    have hdef : defect α β u v = 0 := by rw [defect, hu0, h]; ring
    have hmem := (splitsIntoLines_curvePoly_iff_mem_splitLocus hα hβ u v).1
      ((defect_eq_zero_iff hout).1 hdef)
    have hrad : (u, v) ∈ Submodule.span ℝ
        {((Fintype.balance α, Fintype.balance β) : (Fin n → ℝ) × (Fin n → ℝ))} := by
      rw [← splitLocus_inf_separatelyCentered α β]
      exact ⟨hmem, hw⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hrad
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    have hu : u = c • Fintype.balance α := congrArg Prod.fst hc
    have hv : v = c • Fintype.balance β := congrArg Prod.snd hc
    have h48 : ∑ i, Fintype.balance (rootMap α β) i ^ 2 =
        ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 :=
      sum_sq_balance_sortedRoots_conv α β (realRooted_rootPoly_conv α β)
    rw [hc, map_smul, jacobian_balance hout, hu, hv]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [h48]
    ring

end FiniteFree
