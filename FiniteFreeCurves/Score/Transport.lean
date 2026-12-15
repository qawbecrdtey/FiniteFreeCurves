module

public import FiniteFreeCurves.Score.Def
public import FiniteFreeCurves.Score.Hermite
public import FiniteFreeCurves.Score.HermiteRoots
public import FiniteFreeCurves.Score.RootMap

@[expose] public section

/-!
# The heat flow and score transport

Paper eq. (24)–(25) and Appendix A after eq. (113) (book, ch. 8 for the heat flow and ch. 9 for
score transport).

**The heat flow.** For a root vector `r`, `heatFlow r σ` is the sorted root vector of
`exp(-(σ/2) ∂²) P_r = P_r ⊞[n] H_{n,σ}` (`heatOp`, `conv_heatPoly`, `Score/Hermite.lean`).
The smooth-roots theorem of `Polynomial/SmoothRoots.lean` applies to the family
`σ ↦ heatOp n σ (rootPoly r)`, whose coefficients are polynomial in `σ`, so for a simple `r`
the flow is smooth near `σ = 0` and the velocity of the `i`-th root is
`-∂_σ(eval rᵢ) / P_r'(rᵢ) = P_r''(rᵢ) / (2 P_r'(rᵢ))`, which is the score
(`score_eq_derivative_ratio`, `Score/Def.lean`): `hasDerivAt_heatFlow`. This is the paper's
sentence "along the polynomial heat flow, each root moves with its score as velocity".

The velocity statement needs `r` *sorted* (`StrictMono r`), not merely simple: `heatFlow r 0` is
the sorted root vector of `P_r`, which is `r` only when `r` is increasing. The transport theorem
below is first proved for sorted inputs and then transferred to merely injective ones through
the permutation covariance of the root map and its Jacobian (`Score/RootMap.lean`).

**Score transport** (paper eq. (25), [GVSS26, Lemma 3.2]): for the Jacobian `J = DΩ(α, β)` of
the root map,

  `J (a s(α) ⊕ b s(β)) = (a + b) s(γ)`,  `γ = Ω(α, β)`.

The proof is the chain rule along the heat flow of `α`: the curve `σ ↦ (heatFlow α σ, β)` has
velocity `(s(α), 0)` at `σ = 0`, and its image under `Ω` is the heat flow of `γ`, because

  `(P_α ⊞ H_σ) ⊞ P_β = (P_α ⊞ P_β) ⊞ H_σ`

by associativity and commutativity of `⊞[n]` (`rootMap_heatFlow_left`). Both sides are
differentiated at `σ = 0` and the two derivatives are compared (`HasDerivAt.unique`). This is
why associativity (`Convolution/Symbol.lean`) and the heat polynomials had to come first. The
one-sided form `D₁Ω s(α) = s(γ)` (`jacobian_score_left`) holds as soon as `α` is simple and the
output is simple, whatever `β` is; this is the form the strict contraction results of Section 5
use for a `β` with repeated coordinates.

**The separately centered space** `𝒱 = {u ⊕ v : ∑ u = 0, ∑ v = 0}` (paper eq. (24)) is the
submodule `separatelyCentered n`; score vectors lie in it because `∑ᵢ s(α)ᵢ = 0` (`sum_score`).

The definition of `separatelyCentered` is made in `FiniteFreeCurves/Vocabulary.lean`, with every
other definition that a headline statement of `comparator/` mentions (that module says why); this
file develops it.
-/

open Polynomial Finset Filter Topology
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ}

/-! ### The heat flow of a root vector -/

/-- The heat flow of a root vector `r`: the ordered roots of `exp(-(σ/2) ∂²) P_r`, that is of
`P_r ⊞[n] H_{n,σ}` (paper eq. (109)). -/
noncomputable def heatFlow (r : Fin n → ℝ) (σ : ℝ) : Fin n → ℝ :=
  sortedRoots n (heatOp n σ (rootPoly r))

/-- At time `0` the heat flow of a sorted root vector is the root vector itself. -/
theorem heatFlow_zero {r : Fin n → ℝ} (hr : Monotone r) : heatFlow r 0 = r := by
  simp [heatFlow, heatOp_zero, sortedRoots_rootPoly hr]

/-- At time `0` the heat flow sorts the coordinates of `r`. Unlike `heatFlow_zero` this needs
no hypothesis, which is what lets a statistic invariant under permutations — the entropy, say —
be read at time `0` for an arbitrary `r` (`Equality/EntropyConcavity.lean`). -/
theorem heatFlow_zero_eq_comp_sort (r : Fin n → ℝ) : heatFlow r 0 = r ∘ Tuple.sort r := by
  rw [heatFlow, heatOp_zero, LinearMap.id_apply, sortedRoots_rootPoly_comp_sort]

/-- The coefficients of `heatOp n σ p` are polynomial functions of `σ`. -/
theorem contDiff_coeff_heatOp (p : ℝ[X]) (m : ℕ) :
    ContDiff ℝ ω (fun σ : ℝ ↦ (heatOp n σ p).coeff m) := by
  have : (fun σ : ℝ ↦ (heatOp n σ p).coeff m) = fun σ ↦ ∑ k ∈ range (n + 1),
      (-σ / 2) ^ k / k.factorial * (derivative^[2 * k] p).coeff m := by
    funext σ
    simp [heatOp_apply]
  rw [this]
  exact ContDiff.sum fun k _ ↦
    (((contDiff_id.neg.div_const _).pow k).div_const _).mul contDiff_const

/-- `heatOp n σ P_r` has degree `n`, for every `σ`; packaged for the smooth-roots theorem. -/
theorem natDegree_heatOp_rootPoly (r : Fin n → ℝ) (σ : ℝ) :
    (heatOp n σ (rootPoly r)).natDegree = n := by
  rw [natDegree_heatOp, natDegree_rootPoly]

/-- `∂_σ (heatOp (n+1) σ p)(x) = -p''(x) / 2` at `σ = 0`: the heat operator is
`1 - (σ/2) ∂² + O(σ²)`. Stated in truncation degree `n + 1` so that the `∂²` term is present. -/
theorem hasDerivAt_eval_heatOp (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (heatOp (n + 1) σ p).eval x)
      (-(derivative (derivative p)).eval x / 2) 0 := by
  have hfun : (fun σ : ℝ ↦ (heatOp (n + 1) σ p).eval x) = fun σ ↦ ∑ k ∈ range (n + 2),
      (-σ / 2) ^ k / k.factorial * (derivative^[2 * k] p).eval x := by
    funext σ
    simp [heatOp_apply, eval_finsetSum]
  rw [hfun]
  have hk : ∀ k : ℕ, HasDerivAt (fun σ : ℝ ↦ (-σ / 2) ^ k / k.factorial *
      (derivative^[2 * k] p).eval x)
      ((k : ℝ) * (-(0 : ℝ) / 2) ^ (k - 1) * (-1 / 2) / k.factorial *
        (derivative^[2 * k] p).eval x) 0 := fun k ↦
    ((((hasDerivAt_id (0 : ℝ)).neg.div_const 2).pow k).div_const _).mul_const _
  have hs := HasDerivAt.sum (u := range (n + 2)) fun k _ ↦ hk k
  rw [Finset.sum_fn] at hs
  refine hs.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
    ring
  · intro k _ hk1
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk1
    · simp
  · intro h
    exact absurd (Finset.mem_range.2 (by lia)) h

/-- Near `σ = 0` the heat flow of a simple root vector stays simple. -/
theorem eventually_simpleRooted_heatOp {r : Fin n → ℝ} (hr : Function.Injective r) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), SimpleRooted (heatOp n σ (rootPoly r)) :=
  eventually_simpleRooted (P := fun σ ↦ heatOp n σ (rootPoly r)) (k := ω) (by simp)
    (fun m ↦ (contDiff_coeff_heatOp _ m).contDiffAt) (natDegree_heatOp_rootPoly r)
    (by simpa [heatOp_zero, simpleRooted_rootPoly_iff] using hr)

/-- Paper, Appendix A after eq. (113): along the heat flow each root moves with its score as
velocity. The root vector must be sorted, so that `heatFlow r 0 = r`. -/
theorem hasDerivAt_heatFlow {r : Fin n → ℝ} (hr : StrictMono r) :
    HasDerivAt (heatFlow r) (score r) 0 := by
  rcases n with _ | n
  · have h1 : heatFlow r = fun _ ↦ score r := funext fun _ ↦ Subsingleton.elim _ _
    have h2 : score r = 0 := Subsingleton.elim _ _
    rw [h1, h2]
    exact hasDerivAt_const _ _
  have hinj := hr.injective
  have h := hasDerivAt_sortedRoots (P := fun σ ↦ heatOp (n + 1) σ (rootPoly r)) (t₀ := 0) (k := ω)
    (by simp) (fun m ↦ (contDiff_coeff_heatOp _ m).contDiffAt) (natDegree_heatOp_rootPoly r)
    (by simpa [heatOp_zero, simpleRooted_rootPoly_iff] using hinj)
  simp only [heatOp_zero, LinearMap.id_apply, sortedRoots_rootPoly hr.monotone] at h
  refine h.congr_deriv ?_
  funext i
  rw [score_eq_derivative_ratio hinj i, (hasDerivAt_eval_heatOp _ _).deriv]
  have := eval_derivative_rootPoly_ne_zero hinj i
  field_simp

/-! ### The flow property and the velocity at a positive time -/

/-- For `σ ≥ 0` the heat flow of `r` stays real-rooted: `exp(-(σ/2) ∂²) P_r` is
`P_r ⊞[n] H_{n,σ}` and both factors are. -/
theorem realRooted_heatOp_rootPoly (r : Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    RealRooted (heatOp n σ (rootPoly r)) := by
  rw [← conv_heatPoly (natDegree_rootPoly r).le]
  exact (realRooted_rootPoly r).conv (realRooted_heatPoly hσ) (natDegree_rootPoly r)
    (natDegree_heatPoly n σ)

/-- For `σ > 0` the heat flow of *any* `r` is simple: `H_{n,σ}` has simple roots, so Fujie's
theorem makes `P_r ⊞[n] H_{n,σ}` simple whatever `r` is. This is the smoothing property of the
heat flow, and it is what lets the de Bruijn identity be differentiated at every positive time
(`Equality/DeBruijn.lean`) with no hypothesis on the initial vector. -/
theorem simpleRooted_heatOp_rootPoly (r : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    SimpleRooted (heatOp n σ (rootPoly r)) := by
  rw [← conv_heatPoly (natDegree_rootPoly r).le]
  exact SimpleRooted.conv_of_right (realRooted_rootPoly r) (simpleRooted_heatPoly hσ)
    (natDegree_rootPoly r) (natDegree_heatPoly n σ)

/-- Wherever the flowed polynomial is simple, the heat flow is strictly increasing. -/
theorem strictMono_heatFlow {r : Fin n → ℝ} {σ : ℝ}
    (hσ : SimpleRooted (heatOp n σ (rootPoly r))) : StrictMono (heatFlow r σ) :=
  (strictMono_sortedRoots_iff (natDegree_heatOp_rootPoly r σ) hσ.realRooted).2 hσ.nodup

/-- For `σ > 0` the heat flow of *any* root vector has pairwise distinct coordinates. -/
theorem injective_heatFlow (r : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Function.Injective (heatFlow r σ) :=
  (strictMono_heatFlow (simpleRooted_heatOp_rootPoly r hσ)).injective

/-- `P` of the flowed vector is the flowed polynomial, as soon as the latter is real-rooted. -/
theorem rootPoly_heatFlow {r : Fin n → ℝ} {σ : ℝ} (hσ : RealRooted (heatOp n σ (rootPoly r))) :
    rootPoly (heatFlow r σ) = heatOp n σ (rootPoly r) :=
  rootPoly_sortedRoots (heatOp_monic (rootPoly_monic r) σ) (natDegree_heatOp_rootPoly r σ) hσ

/-- The heat flow is increasingly ordered, being a `sortedRoots`. -/
theorem monotone_heatFlow {r : Fin n → ℝ} {σ : ℝ}
    (hσ : RealRooted (heatOp n σ (rootPoly r))) : Monotone (heatFlow r σ) :=
  sortedRoots_monotone (by
    rw [← hσ.natDegree_eq_card_roots, natDegree_heatOp_rootPoly])

/-- The flow property `heatFlow (heatFlow r σ) t = heatFlow r (t + σ)`: the exponential law
`heatOp_heatOp` of the heat operator, read on root vectors. -/
theorem heatFlow_heatFlow {r : Fin n → ℝ} {σ : ℝ}
    (hσ : RealRooted (heatOp n σ (rootPoly r))) (t : ℝ) :
    heatFlow (heatFlow r σ) t = heatFlow r (t + σ) := by
  unfold heatFlow
  rw [rootPoly_sortedRoots (heatOp_monic (rootPoly_monic r) σ) (natDegree_heatOp_rootPoly r σ) hσ,
    heatOp_heatOp (by rw [natDegree_rootPoly]; lia)]

/-- Paper, Appendix A after eq. (113), at an arbitrary time: wherever the flowed polynomial is
simple, the velocity of the heat flow is the score of the flowed vector. The hypothesis holds
at every `σ > 0` (`simpleRooted_heatOp_rootPoly`) and at `σ = 0` for a simple `r`; unlike
`hasDerivAt_heatFlow` it needs no ordering hypothesis, because `heatFlow r σ` is sorted by
construction. -/
theorem hasDerivAt_heatFlow_of_simpleRooted {r : Fin n → ℝ} {σ : ℝ}
    (hσ : SimpleRooted (heatOp n σ (rootPoly r))) :
    HasDerivAt (heatFlow r) (score (heatFlow r σ)) σ := by
  have hmono : StrictMono (heatFlow r σ) := strictMono_heatFlow hσ
  have heq : heatFlow r = fun s ↦ heatFlow (heatFlow r σ) (s - σ) := by
    funext s
    rw [heatFlow_heatFlow hσ.realRooted, sub_add_cancel]
  have key : HasDerivAt (fun s ↦ heatFlow (heatFlow r σ) (s - σ)) (score (heatFlow r σ)) σ := by
    simpa [Function.comp_def] using
      (hasDerivAt_heatFlow hmono).scomp_of_eq σ ((hasDerivAt_id σ).sub_const σ) (by simp)
  exact key.congr_of_eventuallyEq (Eventually.of_forall (congrFun heq))

/-! ### The separately centered space -/

/-- Membership in `𝒱`. -/
theorem mem_separatelyCentered {w : (Fin n → ℝ) × (Fin n → ℝ)} :
    w ∈ separatelyCentered n ↔ ∑ i, w.1 i = 0 ∧ ∑ i, w.2 i = 0 :=
  Iff.rfl

/-- Score vectors are separately centered. -/
theorem score_mem_separatelyCentered (a b : ℝ) (α β : Fin n → ℝ) :
    (a • score α, b • score β) ∈ separatelyCentered n := by
  simp [mem_separatelyCentered, ← Finset.mul_sum, sum_score]

/-- Centered root vectors are separately centered. -/
theorem balance_mem_separatelyCentered (α β : Fin n → ℝ) :
    (Fintype.balance α, Fintype.balance β) ∈ separatelyCentered n := by
  simp [mem_separatelyCentered, Fintype.sum_balance]

/-! ### Score transport -/

/-- The root map intertwines the heat flow of the left input with the heat flow of the output:
`Ω(heatFlow α σ, β) = heatFlow (Ω(α, β)) σ`, because `(P_α ⊞ H_σ) ⊞ P_β = (P_α ⊞ P_β) ⊞ H_σ`.
The hypothesis is that the flowed input is still simple-rooted (true for `σ` near `0`). -/
theorem rootMap_heatFlow_left {α : Fin n → ℝ} {σ : ℝ} (hσ : SimpleRooted (heatOp n σ (rootPoly α)))
    (β : Fin n → ℝ) : rootMap (heatFlow α σ) β = heatFlow (rootMap α β) σ := by
  unfold rootMap heatFlow
  congr 1
  rw [rootPoly_sortedRoots (heatOp_monic (rootPoly_monic α) σ) (natDegree_heatOp_rootPoly α σ)
    hσ.realRooted, rootPoly_sortedRoots_conv, ← conv_heatPoly (natDegree_rootPoly α).le,
    ← conv_heatPoly (natDegree_conv_le _ _), conv_assoc, conv_assoc, conv_comm (heatPoly n σ)]

/-- One-sided score transport for a sorted simple left input: `D₁Ω s(α) = s(γ)`. -/
theorem jacobian_score_left_of_strictMono {α β : Fin n → ℝ} (hα : StrictMono α)
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    jacobian α β (score α, 0) = score (rootMap α β) := by
  have h1 : HasDerivAt (fun σ ↦ (heatFlow α σ, β)) (score α, (0 : Fin n → ℝ)) 0 :=
    (hasDerivAt_heatFlow hα).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt ((fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) ∘
      fun σ ↦ (heatFlow α σ, β)) (jacobian α β (score α, 0)) 0 :=
    (hasFDerivAt_rootMap hout).comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by rw [heatFlow_zero hα.monotone])
  have h3 : HasDerivAt ((fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) ∘
      fun σ ↦ (heatFlow α σ, β)) (score (rootMap α β)) 0 := by
    refine (hasDerivAt_heatFlow (strictMono_rootMap hout)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_simpleRooted_heatOp hα.injective] with σ hσ
    exact rootMap_heatFlow_left hσ β
  exact h2.unique h3

/-- Paper eq. (25), one-sided form: `D₁Ω s(α) = s(γ)` whenever `α` is simple and the output is
simple, whatever `β` is. -/
theorem jacobian_score_left {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    jacobian α β (score α, 0) = score (rootMap α β) := by
  set σ := Tuple.sort α with hσdef
  have hσ : StrictMono (α ∘ σ) :=
    (Tuple.monotone_sort α).strictMono_of_injective (hα.comp σ.injective)
  have hout' : SimpleRooted (rootPoly (α ∘ σ) ⊞[n] rootPoly β) := by rwa [rootPoly_comp_perm]
  have h := jacobian_score_left_of_strictMono hσ hout'
  rw [rootMap_comp_perm_left, score_comp_perm, jacobian_comp_perm_left σ hout] at h
  exact h

/-- Paper eq. (25), one-sided form on the right: `D₂Ω s(β) = s(γ)`. -/
theorem jacobian_score_right {α β : Fin n → ℝ} (hβ : Function.Injective β)
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    jacobian α β (0, score β) = score (rootMap α β) := by
  rw [jacobian_swap hout, rootMap_comm]
  exact jacobian_score_left hβ (by rwa [conv_comm])

/-- Paper eq. (25), score transport: `J (a s(α) ⊕ b s(β)) = (a + b) s(γ)` for simple `α`, `β`. -/
theorem jacobian_score {α β : Fin n → ℝ} (hα : Function.Injective α) (hβ : Function.Injective β)
    (a b : ℝ) : jacobian α β (a • score α, b • score β) = (a + b) • score (rootMap α β) := by
  have hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β) := simpleRooted_conv_of_injective_left hα β
  have hsplit : (a • score α, b • score β) = a • ((score α, 0) : (Fin n → ℝ) × (Fin n → ℝ)) +
      b • ((0, score β) : (Fin n → ℝ) × (Fin n → ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, jacobian_score_left hα hout,
    jacobian_score_right hβ hout, add_smul]

end FiniteFree
