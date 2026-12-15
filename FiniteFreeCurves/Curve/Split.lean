module

public import FiniteFreeCurves.Curve.Rigidity
public import FiniteFreeCurves.Score.RootMap

@[expose] public section

/-!
# Theorem 1.2: the classification of split finite free curves

Paper Theorem 1.2 and equations (11), (12), (46) (book, ch. 12). For simple inputs
`α`, `β` the curve `h_{u ⊕ v}` splits into `n` real lines exactly when

  `u = a 1 + c α°`,   `v = b 1 + c β°`   (paper eq. (11)),

that is, exactly when each input is translated at its own speed and both are dilated at one
common rate. The three generators `1 ⊕ 0`, `0 ⊕ 1` and `α° ⊕ β°` span the *split locus*
`splitLocus α β` (paper eq. (12)), whose dimension is three in every degree `n ≥ 2`, however
large — for `n ≤ 1` the third generator is `0` and the span is smaller.

**No Helton–Vinnikov theorem is used here.** The paper's proof invokes Theorem 1.1 in one
sentence, to rule out the case where all output lines are parallel; `variance_velocity_add`
(`Curve/Rigidity.lean`) rules it out by variance additivity instead, and in doing so hands over
the two translation speeds directly. So this file does not import `Curve/Defect.lean`: the split
classification sits next to the matrix defect, not below it.

**No reduction to the separately centered space is used either**, so the paper's shear
eq. (42) does not appear. The paper first replaces `w` by `w° = u° ⊕ v°` and classifies inside
`𝒱`; here both branches of the case split produce the constants `a` and `b` of eq. (11)
themselves — in the parallel branch as the two constant velocities, in the other as
`(K - ᾱ)/t₀` and `(L - β̄)/t₀` — so there is nothing to recenter.

The direction that needs no hypothesis at all is eq. (46),
`curvePoly_smul_one_add_smul_balance`: translation and dilation covariance of `⊞[n]` compute
the curve of a split velocity explicitly, its output lines being `x = yγᵢ + t(a + b + cγ°ᵢ)`.
The forward direction is the paper's: a splitting makes the output roots move along lines
(`hΩ`), and either those lines are all parallel, when `variance_velocity_add` gives `c = 0`,
or Lemma 3.4 (`exists_common_collapse`) gives a common collapse time `t₀ ≠ 0` and `c = -1/t₀`.

The definition of `splitLocus` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other
definition that a headline statement of `comparator/` mentions (that module says why); this file
develops it.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-! ### The split locus -/

/-- Membership in the split locus, written out as paper eq. (11). -/
theorem mem_splitLocus_iff (u v : Fin n → ℝ) :
    (u, v) ∈ splitLocus α β ↔
      ∃ a b c : ℝ, u = a • 1 + c • Fintype.balance α ∧ v = b • 1 + c • Fintype.balance β := by
  rw [splitLocus, Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, w, hw, hwa⟩
    obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hw
    exact ⟨a, b, c, by simpa using congrArg Prod.fst hwa,
      by simpa using congrArg Prod.snd hwa⟩
  · rintro ⟨a, b, c, rfl, rfl⟩
    exact ⟨a, b • (0, 1) + c • (Fintype.balance α, Fintype.balance β),
      Submodule.mem_span_pair.2 ⟨b, c, rfl⟩, by rw [Prod.ext_iff]; constructor <;> simp⟩

/-! ### The explicit factorization -/

/-- Paper eq. (46): the curve of a split velocity, computed. Translating each input at its own speed
`a`, `b` and dilating both centered inputs at the common rate `c` moves the output roots along the
lines `x = yγᵢ + t(a + b + cγ°ᵢ)`, where `γ = Ω(α, β)`.

No hypothesis on `α` or `β`: this is translation covariance
(`taylor_conv_taylor`) and dilation covariance (`rootPoly_smul_conv`) of `⊞[n]`, together with
the fact that centering commutes with the root map (`rootMap_balance`). -/
theorem curvePoly_smul_one_add_smul_balance (α β : Fin n → ℝ) (a b c y t : ℝ) :
    curvePoly α β (a • 1 + c • Fintype.balance α) (b • 1 + c • Fintype.balance β) y t =
      rootPoly (y • rootMap α β + t • fun i ↦ a + b + c * Fintype.balance (rootMap α β) i) := by
  have hmean : (𝔼 i, rootMap α β i) = (𝔼 i, α i) + 𝔼 i, β i :=
    expect_sortedRoots_conv α β (realRooted_rootPoly_conv α β)
  have hsplit : ∀ (ρ : Fin n → ℝ) (p : ℝ),
      rootPoly (y • ρ + t • (p • 1 + c • Fintype.balance ρ)) =
        taylor (-(y * (𝔼 i, ρ i) + t * p)) (rootPoly ((y + t * c) • Fintype.balance ρ)) := by
    intro ρ p
    rw [taylor_rootPoly]
    congr 1 with i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Fintype.balance_apply,
      sub_neg_eq_add]
    ring
  have hbalconv : rootPoly (Fintype.balance α) ⊞[n] rootPoly (Fintype.balance β) =
      rootPoly (Fintype.balance (rootMap α β)) := by
    rw [← rootMap_balance, rootPoly_rootMap]
  rw [curvePoly, hsplit, hsplit,
    taylor_conv_taylor _ _ (natDegree_rootPoly _).le (natDegree_rootPoly _).le,
    ← scaleRoots_rootPoly, ← scaleRoots_rootPoly,
    scaleRoots_conv (natDegree_rootPoly _) (natDegree_rootPoly _), hbalconv,
    scaleRoots_rootPoly, taylor_rootPoly]
  congr 1 with i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.balance_apply, hmean]
  ring

/-- The easy half of Theorem 1.2: every direction of the split locus splits the curve. -/
theorem splitsIntoLines_curvePoly_of_mem_splitLocus {u v : Fin n → ℝ}
    (h : (u, v) ∈ splitLocus α β) : SplitsIntoLines n (curvePoly α β u v) := by
  obtain ⟨a, b, c, rfl, rfl⟩ := (mem_splitLocus_iff u v).1 h
  exact ⟨rootMap α β, fun i ↦ a + b + c * Fintype.balance (rootMap α β) i,
    curvePoly_smul_one_add_smul_balance α β a b c⟩

/-! ### The classification -/

/-- Paper Theorem 1.2: the classification of split finite free curves. For simple inputs, the curve
splits into `n` real lines exactly when the velocity is an independent translation of each input
plus a common dilation of both.

No hypothesis on `n`: in degree `n ≤ 1` every curve splits and every velocity has the stated
form, with `c = 0`. -/
theorem splitsIntoLines_curvePoly_iff (hα : Function.Injective α) (hβ : Function.Injective β)
    (u v : Fin n → ℝ) :
    SplitsIntoLines n (curvePoly α β u v) ↔
      ∃ a b c : ℝ, u = a • 1 + c • Fintype.balance α ∧ v = b • 1 + c • Fintype.balance β := by
  refine ⟨fun hs ↦ ?_, fun h ↦ splitsIntoLines_curvePoly_of_mem_splitLocus
    ((mem_splitLocus_iff u v).2 h)⟩
  obtain ⟨γ, z, hγz⟩ := hs
  -- the affine-trajectory hypothesis of Lemma 3.4, read off the splitting in the chart `y = 1`
  have hΩ : ∀ t : ℝ, rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly (γ + t • z) :=
    fun t ↦ by rw [← curvePoly_one, hγz 1 t, one_smul]
  by_cases hz : ∀ i j, z i = z j
  · -- all output lines are parallel: the velocities are the two translations
    have h := variance_velocity_add hΩ
    rw [(variance_eq_zero_iff z).2 hz] at h
    have hnu := variance_nonneg u
    have hnv := variance_nonneg v
    obtain ⟨a, ha⟩ := (variance_eq_zero_iff_exists_smul_one u).1 (by linarith)
    obtain ⟨b, hb⟩ := (variance_eq_zero_iff_exists_smul_one v).1 (by linarith)
    exact ⟨a, b, 0, by simp [ha], by simp [hb]⟩
  · -- otherwise Lemma 3.4 collapses both inputs at one time `t₀ ≠ 0`, and `c = -1/t₀`
    obtain ⟨i, hi⟩ := not_forall.1 hz
    obtain ⟨j, hij⟩ := not_forall.1 hi
    obtain ⟨t₀, ht₀, hu, hv, -⟩ := exists_common_collapse hα hβ hΩ ⟨i, j, hij⟩
    obtain ⟨K, hK⟩ := (variance_eq_zero_iff_exists_smul_one (α + t₀ • u)).1
      ((variance_eq_zero_iff _).2 fun i j ↦ by simpa using hu i j)
    obtain ⟨L, hL⟩ := (variance_eq_zero_iff_exists_smul_one (β + t₀ • v)).1
      ((variance_eq_zero_iff _).2 fun i j ↦ by simpa using hv i j)
    -- a family collapsing to the constant `M` at `t₀` has velocity `(M - ρ̄)/t₀ 1 - ρ°/t₀`
    have key : ∀ (ρ ω : Fin n → ℝ) (M : ℝ), ρ + t₀ • ω = M • 1 →
        ω = ((M - 𝔼 i, ρ i) / t₀) • 1 + (-(1 / t₀)) • Fintype.balance ρ := by
      intro ρ ω M hM
      funext i
      have h := congrFun hM i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fintype.balance_apply]
      field_simp
      linarith
    exact ⟨_, _, _, key α u K hK, key β v L hL⟩

/-- Paper Theorem 1.2 with the split locus: the set of velocities whose curve splits is exactly
`L_{α,β}`. -/
theorem splitsIntoLines_curvePoly_iff_mem_splitLocus (hα : Function.Injective α)
    (hβ : Function.Injective β) (u v : Fin n → ℝ) :
    SplitsIntoLines n (curvePoly α β u v) ↔ (u, v) ∈ splitLocus α β :=
  (splitsIntoLines_curvePoly_iff hα hβ u v).trans (mem_splitLocus_iff u v).symm

/-- The split locus is three-dimensional in every degree `n ≥ 2`, however large. Its three
generators are independent because a simple root vector of length at least two has a nonzero
centering — and one of the two suffices, so no hypothesis on `β` is needed here, although the
classification that makes this *the split locus* needs `β` simple too. The bound `2 ≤ n` cannot be
dropped: for `n = 1` the third generator is `0`. -/
theorem finrank_splitLocus (hn : 2 ≤ n) (hα : Function.Injective α) (β : Fin n → ℝ) :
    Module.finrank ℝ (splitLocus α β) = 3 := by
  have hli : LinearIndependent ℝ ![((1 : Fin n → ℝ), (0 : Fin n → ℝ)), (0, 1),
      (Fintype.balance α, Fintype.balance β)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hfst : ∀ i, g 0 + g 2 * Fintype.balance α i = 0 := fun i ↦ by
      simpa using congrFun (congrArg Prod.fst hg) i
    have hsnd : ∀ i, g 1 + g 2 * Fintype.balance β i = 0 := fun i ↦ by
      simpa using congrFun (congrArg Prod.snd hg) i
    have h0 : g 0 = 0 := by
      have hs : ∑ i, (g 0 • (1 : Fin n → ℝ) + g 2 • Fintype.balance α) i = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hfst]
        exact sum_const_zero
      rw [sum_smul_one_add_smul_balance] at hs
      exact (mul_eq_zero.1 hs).resolve_left (Nat.cast_ne_zero.2 (by lia))
    have h2 : g 2 = 0 := by
      by_contra hg2
      refine balance_ne_zero_of_injective hα hn (funext fun i ↦ ?_)
      have h := hfst i
      rw [h0, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_left hg2
    have h1 : g 1 = 0 := by
      have h := hsnd ⟨0, by lia⟩
      rw [h2, zero_mul, add_zero] at h
      exact h
    intro i
    fin_cases i <;> assumption
  have hrange : ({(1, 0), (0, 1), (Fintype.balance α, Fintype.balance β)} :
      Set ((Fin n → ℝ) × (Fin n → ℝ))) =
      Set.range ![((1 : Fin n → ℝ), (0 : Fin n → ℝ)), (0, 1),
        (Fintype.balance α, Fintype.balance β)] := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  rw [splitLocus, hrange, finrank_span_eq_card hli, Fintype.card_fin]

end FiniteFree
