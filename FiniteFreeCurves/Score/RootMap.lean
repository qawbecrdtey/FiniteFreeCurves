module

public import FiniteFreeCurves.Polynomial.SmoothRoots
public import FiniteFreeCurves.Convolution.Smooth
public import FiniteFreeCurves.Convolution.Moments
public import FiniteFreeCurves.Convolution.RealRooted
public import FiniteFreeCurves.Convolution.Atoms

import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The root map `Ω` and its Jacobian `J`

Paper eq. (22) (book, ch. 9): the ordered root map sends a pair of root vectors to the sorted
root vector of the convolution,

  `Ω(α, β) = roots↑(P_α ⊞[n] P_β)`   (`rootMap`),

and its Jacobian is `J = DΩ(α, β) : ℝⁿ ⊕ ℝⁿ → ℝⁿ` (`jacobian`). Walsh's theorem, through
`Convolution/RealRooted.lean`, is what makes `Ω` a root vector at all: `P_{Ω(α,β)} = P_α ⊞[n] P_β`
(`rootPoly_rootMap`).

`jacobian α β` is Mathlib's Fréchet derivative `fderiv` of the map `(α, β) ↦ Ω(α, β)` on
`(Fin n → ℝ) × (Fin n → ℝ)`. This makes it a total definition, equal to `0` wherever `Ω` is not
differentiable; the theorem `hasFDerivAt_rootMap` says that under the paper's standing hypothesis
"the output is simple" it is the genuine derivative, and `contDiffAt_rootMap` that `Ω` is in fact
analytic there. Both come from `Polynomial/SmoothRoots.lean` applied to the family
`(α, β) ↦ P_α ⊞[n] P_β`, whose coefficients are polynomial in `(α, β)`
(`contDiff_coeff_rootPoly_conv`, `Convolution/Smooth.lean`) and whose degree is `n` everywhere
(`natDegree_rootPoly_conv`). Fujie's theorem, through `Convolution/Atoms.lean`, supplies the
hypothesis whenever one input is simple (`simpleRooted_conv_of_injective_left`), which is the
paper's remark that `J` exists even when the other input has repeated coordinates.

The section "The moment identities, differentiated" carries the additivity of the first three
moments (`Convolution/Moments.lean`) over to the Jacobian, by differentiating it along the line
`t ↦ (α + tu, β + tv)`: `∑ᵢ (Jw)ᵢ = ∑u + ∑v` always (`sum_jacobian`), and on the separately
centered space also `⟨γ°, Jw⟩ = ⟨α°, u⟩ + ⟨β°, v⟩` and `⟨(γ°)², Jw⟩ = ⟨(α°)², u⟩ + ⟨(β°)², v⟩`
(`sum_mul_balance_jacobian`, `sum_sq_mul_balance_jacobian`, both instances of
`sum_pow_mul_balance_jacobian`). In degree three those three linear functionals determine `J` on
`𝒱`, which is what the stability conjecture of `Outlook/Stability.lean` needs.

The last section records how `Ω` and `J` behave under the two symmetries that cost nothing at the
level of polynomials: swapping the inputs (`rootMap_comm`, `jacobian_swap`) and permuting the
coordinates of an input (`rootMap_comp_perm_left`, `jacobian_comp_perm_left`). The Jacobian
identities are the chain rule along the corresponding linear isomorphisms of `ℝⁿ ⊕ ℝⁿ`; they let
statements proved for increasingly ordered inputs (as the heat flow of `Score/Transport.lean`
produces them) be transported to merely injective inputs.

The definitions of `rootMap` and `jacobian` are made in `FiniteFreeCurves/Vocabulary.lean`, with
every other definition that a headline statement of `comparator/` mentions (that module says why);
this file develops them.
-/

open Polynomial Filter Topology
open scoped ContDiff BigOperators

namespace FiniteFree

variable {n : ℕ}

/-! ### The root map -/

/-- Walsh's theorem in root-map form: `P_{Ω(α,β)} = P_α ⊞[n] P_β`. -/
theorem rootPoly_rootMap (α β : Fin n → ℝ) :
    rootPoly (rootMap α β) = rootPoly α ⊞[n] rootPoly β :=
  rootPoly_sortedRoots_conv α β

/-- `Ω` is symmetric in its two arguments. -/
theorem rootMap_comm (α β : Fin n → ℝ) : rootMap α β = rootMap β α := by
  rw [rootMap, rootMap, conv_comm]

/-- `Ω` does not see the order of the coordinates of its left argument. -/
theorem rootMap_comp_perm_left (α β : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rootMap (α ∘ σ) β = rootMap α β := by
  rw [rootMap, rootMap, rootPoly_comp_perm]

/-- `Ω` does not see the order of the coordinates of its right argument. -/
theorem rootMap_comp_perm_right (α β : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rootMap α (β ∘ σ) = rootMap α β := by
  rw [rootMap, rootMap, rootPoly_comp_perm]

/-- `Ω(α, β)` is increasingly ordered. -/
theorem monotone_rootMap (α β : Fin n → ℝ) : Monotone (rootMap α β) :=
  sortedRoots_monotone (((realRooted_rootPoly_conv α β).natDegree_eq_card_roots).symm.trans
    (natDegree_rootPoly_conv α β)).ge

/-- The output roots add up to the sum of the input roots (additivity of means). This is the
`E ᵀ 1 = 1` of paper Theorem 5.1 (`Contraction/Jacobian.lean`). -/
theorem sum_rootMap (α β : Fin n → ℝ) : ∑ i, rootMap α β i = ∑ i, α i + ∑ i, β i :=
  sum_sortedRoots_conv α β (realRooted_rootPoly_conv α β)

/-- The mean of the output roots is the sum of the input means. -/
theorem expect_rootMap (α β : Fin n → ℝ) :
    (𝔼 i, rootMap α β i) = (𝔼 i, α i) + 𝔼 i, β i :=
  expect_sortedRoots_conv α β (realRooted_rootPoly_conv α β)

open Finset in
/-- Centering commutes with the root map: `Ω(α°, β°) = Ω(α, β)°`. Translation covariance of
`⊞[n]` moves the two input means out of the convolution and the mean of the output is their
sum; both sides are increasingly ordered, so they agree as vectors and not merely as
multisets. This is what identifies the output velocity of a dilation with `γ°`
(`Curve/Split.lean`, paper eq. (46)). -/
theorem rootMap_balance (α β : Fin n → ℝ) :
    rootMap (Fintype.balance α) (Fintype.balance β) = Fintype.balance (rootMap α β) := by
  have hbal : ∀ ρ : Fin n → ℝ, rootPoly (Fintype.balance ρ) = taylor (𝔼 i, ρ i) (rootPoly ρ) :=
    fun ρ ↦ by rw [taylor_rootPoly]; congr 1 with i
  have hmean := expect_rootMap α β
  have hconv : rootPoly (Fintype.balance α) ⊞[n] rootPoly (Fintype.balance β) =
      rootPoly (Fintype.balance (rootMap α β)) := by
    rw [hbal, hbal, taylor_conv_taylor _ _ (natDegree_rootPoly α).le (natDegree_rootPoly β).le,
      ← rootPoly_rootMap, hbal, hmean]
  rw [rootMap, hconv, sortedRoots_rootPoly fun i j hij ↦ by
    simpa only [Fintype.balance_apply] using sub_le_sub_right (monotone_rootMap α β hij) _]

/-- The third central moment adds under `Ω`, in centered form:
`∑ᵢ (Ω(α,β)°ᵢ)³ = ∑ᵢ (α°ᵢ)³ + ∑ᵢ (β°ᵢ)³`. It is `sum_cube_sortedRoots_conv`
(`Convolution/Moments.lean`), whose centering hypotheses `rootMap_balance` supplies. -/
theorem sum_cube_balance_rootMap (α β : Fin n → ℝ) :
    ∑ i, Fintype.balance (rootMap α β) i ^ 3 =
      ∑ i, Fintype.balance α i ^ 3 + ∑ i, Fintype.balance β i ^ 3 := by
  rw [← rootMap_balance]
  exact sum_cube_sortedRoots_conv _ _ (realRooted_rootPoly_conv _ _) (Fintype.sum_balance α)
    (Fintype.sum_balance β)

/-- Translation covariance: `Ω(α + s·1, β) = Ω(α, β) + s·1`. Translating one input translates
every output root by the same amount; both sides are increasingly ordered, so they agree as
vectors and not merely as multisets. This is the `E 1 = 1` of paper Theorem 5.1
(`Contraction/Jacobian.lean`), and it is what lets the centered root distance of paper
Theorem 5.3 be computed from the centered inputs. -/
theorem rootMap_add_const (α β : Fin n → ℝ) (s : ℝ) :
    rootMap (fun i ↦ α i + s) β = fun i ↦ rootMap α β i + s := by
  have h : rootPoly (fun i ↦ α i + s) ⊞[n] rootPoly β =
      rootPoly (fun i ↦ rootMap α β i + s) := by
    rw [show (fun i ↦ α i + s) = (fun i ↦ α i - -s) from funext fun i ↦ by ring,
      ← taylor_rootPoly, taylor_conv _ (natDegree_rootPoly α).le, ← rootPoly_rootMap,
      taylor_rootPoly]
    exact congrArg rootPoly (funext fun i ↦ by ring)
  rw [rootMap, h]
  exact sortedRoots_rootPoly fun i j hij ↦ add_le_add_left (monotone_rootMap α β hij) s

/-- Convolving with a point mass translates the root vector: `Ω(ρ, b 1) = ρ + b` for an
increasing `ρ`. The hypothesis cannot be dropped, since `Ω` returns its output sorted. -/
theorem rootMap_const {ρ : Fin n → ℝ} (hρ : Monotone ρ) (b : ℝ) :
    rootMap ρ (fun _ ↦ b) = fun i ↦ ρ i + b := by
  rw [rootMap, conv_rootPoly_const]
  exact sortedRoots_rootPoly fun i j hij ↦ add_le_add_left (hρ hij) b

open Finset in
/-- Centering the left input does not move the centering of the output: by translation
covariance the output only moves by the constant `-𝔼α`. This is what lets the centered root
distance of paper Theorem 5.3 (`Contraction/Transport.lean`) be computed from the centered
inputs. -/
theorem balance_rootMap_balance (α β : Fin n → ℝ) :
    Fintype.balance (rootMap (Fintype.balance α) β) = Fintype.balance (rootMap α β) := by
  have h : rootMap (Fintype.balance α) β = fun i ↦ rootMap α β i + -(𝔼 i, α i) := by
    rw [show Fintype.balance α = fun i ↦ α i + -(𝔼 i, α i) from
      funext fun i ↦ by rw [Fintype.balance_apply, sub_eq_add_neg], rootMap_add_const]
  rw [h]
  exact balance_add_const _ _

/-- Dilation commutes with the root map: `Ω(cα, cβ) = c Ω(α, β)` for `c ≥ 0`. This is the
dilation covariance of `⊞[n]` (`rootPoly_smul_conv`) plus the observation that a nonnegative
multiple of an increasing vector is increasing, so that the two sides agree as *vectors* and
not merely as multisets. The sign hypothesis cannot be dropped: a negative `c` reverses the
order, so the sorted root vector is the reversal of `c Ω(α, β)`. -/
theorem rootMap_smul {c : ℝ} (hc : 0 ≤ c) (α β : Fin n → ℝ) :
    rootMap (c • α) (c • β) = c • rootMap α β := by
  rw [rootMap, rootPoly_smul_conv, ← rootPoly_rootMap, scaleRoots_rootPoly]
  exact sortedRoots_rootPoly fun i j hij ↦ by
    simpa using mul_le_mul_of_nonneg_left (monotone_rootMap α β hij) hc

/-- `Ω(α, β)` is strictly increasing when the output is simple-rooted. -/
theorem strictMono_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    StrictMono (rootMap α β) :=
  (strictMono_sortedRoots_iff (natDegree_rootPoly_conv α β) h.realRooted).2 h.nodup

/-- Fujie's theorem in root-vector form: a simple left input makes the output simple. -/
theorem simpleRooted_conv_of_injective_left {α : Fin n → ℝ} (hα : Function.Injective α)
    (β : Fin n → ℝ) : SimpleRooted (rootPoly α ⊞[n] rootPoly β) :=
  ((simpleRooted_rootPoly_iff α).2 hα).conv_of_left (realRooted_rootPoly β) (natDegree_rootPoly α)
    (natDegree_rootPoly β)

/-- Fujie's theorem in root-vector form: a simple right input makes the output simple. -/
theorem simpleRooted_conv_of_injective_right (α : Fin n → ℝ) {β : Fin n → ℝ}
    (hβ : Function.Injective β) : SimpleRooted (rootPoly α ⊞[n] rootPoly β) := by
  rw [conv_comm]
  exact simpleRooted_conv_of_injective_left hβ α

/-- Fujie's theorem in root-vector form: a simple left input makes the *output vector* simple.
This is the form every consumer of the output's simplicity uses. -/
theorem injective_rootMap_of_injective_left {α : Fin n → ℝ} (hα : Function.Injective α)
    (β : Fin n → ℝ) : Function.Injective (rootMap α β) :=
  (strictMono_rootMap (simpleRooted_conv_of_injective_left hα β)).injective

/-! ### The Jacobian -/

/-- Near a pair with simple-rooted output, the output stays simple-rooted. -/
theorem eventually_simpleRooted_conv {α β : Fin n → ℝ}
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∀ᶠ w in 𝓝 (α, β), SimpleRooted (rootPoly w.1 ⊞[n] rootPoly w.2) :=
  eventually_simpleRooted (P := fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootPoly w.1 ⊞[n] rootPoly w.2)
    (by simp) (fun m ↦ (contDiff_coeff_rootPoly_conv m).contDiffAt)
    (fun w ↦ natDegree_rootPoly_conv _ _) h

/-- `Ω` is analytic at a pair with simple-rooted output. -/
theorem contDiffAt_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    ContDiffAt ℝ ω (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (α, β) :=
  contDiffAt_sortedRoots (P := fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootPoly w.1 ⊞[n] rootPoly w.2)
    (by simp) (fun m ↦ (contDiff_coeff_rootPoly_conv m).contDiffAt)
    (fun w ↦ natDegree_rootPoly_conv _ _) h

/-- Paper eq. (22): at a pair with simple-rooted output, `J` is the derivative of `Ω`. -/
theorem hasFDerivAt_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    HasFDerivAt (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (jacobian α β) (α, β) :=
  ((contDiffAt_rootMap h).differentiableAt (by simp)).hasFDerivAt

/-- The velocity of the output roots when both inputs move along straight lines: the chain
rule for `t ↦ Ω(α + tu, β + tv)` at `t = 0`. Both the matrix defect (`Curve/Defect.lean`) and
the unit singular direction (`Curve/SingularDirection.lean`) differentiate along such a line,
so the chain-rule boilerplate is stated once here. -/
theorem hasDerivAt_rootMap_line {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ rootMap (α + t • u) (β + t • v)) (jacobian α β (u, v)) 0 := by
  have hline : HasDerivAt
      (fun t : ℝ ↦ ((α + t • u, β + t • v) : (Fin n → ℝ) × (Fin n → ℝ))) (u, v) 0 := by
    have hu : HasDerivAt (fun t : ℝ ↦ α + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add α
    have hv : HasDerivAt (fun t : ℝ ↦ β + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add β
    exact hu.prodMk hv
  simpa [Function.comp_def] using
    (hasFDerivAt_rootMap hout).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)

/-- The one fact behind every symmetry of `J`: a continuous linear substitution `T` of the
velocity that leaves `Ω` unchanged passes through the Jacobian, `J(T w₀) ∘ T = J w₀`. Swapping the
two inputs and permuting the coordinates of one of them are the instances used below. -/
theorem jacobian_comp_of_rootMap_comp {α β : Fin n → ℝ}
    (T : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ))
    (hT : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), rootMap (T w).1 (T w).2 = rootMap w.1 w.2)
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (h' : SimpleRooted (rootPoly (T (α, β)).1 ⊞[n] rootPoly (T (α, β)).2))
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    jacobian (T (α, β)).1 (T (α, β)).2 (T w) = jacobian α β w := by
  have hc := (hasFDerivAt_rootMap h').comp (α, β) (T.hasFDerivAt (x := (α, β)))
  have heq : (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) ∘ ⇑T =
      fun w ↦ rootMap w.1 w.2 := funext hT
  rw [heq] at hc
  rw [(hasFDerivAt_rootMap h).unique hc]
  rfl

/-- Permuting the coordinates of an input, as a continuous linear map on the velocity space. -/
noncomputable def compPerm (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)

@[simp]
theorem compPerm_apply (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) : compPerm σ u = u ∘ σ := rfl

/-- Swapping the inputs swaps the arguments of `J`. -/
theorem jacobian_swap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (u v : Fin n → ℝ) : jacobian α β (u, v) = jacobian β α (v, u) :=
  (jacobian_comp_of_rootMap_comp
    (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) (Fin n → ℝ)).toContinuousLinearMap
    (fun w ↦ rootMap_comm w.2 w.1) h
    (show SimpleRooted (rootPoly β ⊞[n] rootPoly α) by rwa [conv_comm]) (u, v)).symm

/-- On the diagonal the two partial derivatives of `Ω` agree, so a velocity applied to both
inputs counts twice: `J(u, u) = 2 J(u, 0)`. This is the chain rule behind the derivative of
self-convolution (`Outlook/Convergence.lean`). -/
theorem jacobian_diag {α : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly α))
    (u : Fin n → ℝ) : jacobian α α (u, u) = (2 : ℝ) • jacobian α α (u, 0) := by
  have hsplit : ((u, u) : (Fin n → ℝ) × (Fin n → ℝ)) = (u, 0) + (0, u) := by simp
  rw [hsplit, map_add, jacobian_swap h 0 u, two_smul]

/-- Permuting the coordinates of the left input permutes the left argument of `J`. -/
theorem jacobian_comp_perm_left {α β : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) :
    jacobian (α ∘ σ) β (u ∘ σ, v) = jacobian α β (u, v) :=
  jacobian_comp_of_rootMap_comp ((compPerm σ).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
    (fun w ↦ rootMap_comp_perm_left w.1 w.2 σ) h
    (show SimpleRooted (rootPoly (α ∘ σ) ⊞[n] rootPoly β) by rwa [rootPoly_comp_perm]) (u, v)

/-- Permuting the coordinates of the right input permutes the right argument of `J`. -/
theorem jacobian_comp_perm_right {α β : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) :
    jacobian α (β ∘ σ) (u, v ∘ σ) = jacobian α β (u, v) :=
  jacobian_comp_of_rootMap_comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (compPerm σ))
    (fun w ↦ rootMap_comp_perm_right w.1 w.2 σ) h
    (show SimpleRooted (rootPoly α ⊞[n] rootPoly (β ∘ σ)) by rwa [rootPoly_comp_perm]) (u, v)

/-! ### The moment identities, differentiated

The additivity of means and of variances (paper eq. (48)) and their third-moment companion,
differentiated along the line `t ↦ (α + tu, β + tv)`: each says that a linear functional of the
output velocity `Jw` is the same functional of the input velocity `w`. The last two are what pins
`J` down in degree three (`Outlook/Stability.lean`), where the centered space is a plane and these
two functionals are a basis of its dual.
-/

open Finset in
/-- Differentiating the additivity of means: the output velocity has the same coordinate sum as the
input velocity, so `J` maps the separately centered space `𝒱` into the centered vectors. -/
theorem sum_jacobian {α β : Fin n → ℝ} (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (u v : Fin n → ℝ) : ∑ i, jacobian α β (u, v) i = ∑ i, u i + ∑ i, v i := by
  have hline : ∀ ρ ν : Fin n → ℝ, ∀ t : ℝ, ∑ i, (ρ + t • ν) i = ∑ i, ρ i + t * ∑ i, ν i :=
    fun ρ ν t ↦ by simp [sum_add_distrib, mul_sum]
  have h1 : HasDerivAt (fun t : ℝ ↦ ∑ i, rootMap (α + t • u) (β + t • v) i)
      (∑ i, jacobian α β (u, v) i) 0 := by
    have h := HasDerivAt.sum (u := (univ : Finset (Fin n)))
      fun i _ ↦ hasDerivAt_pi.1 (hasDerivAt_rootMap_line hout u v) i
    simpa [Finset.sum_fn] using h
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ i, rootMap (α + t • u) (β + t • v) i)
      (∑ i, u i + ∑ i, v i) 0 := by
    have heq : ∀ t : ℝ, ∑ i, rootMap (α + t • u) (β + t • v) i =
        ∑ i, α i + ∑ i, β i + t * (∑ i, u i + ∑ i, v i) := by
      intro t
      rw [sum_rootMap, hline, hline]
      ring
    simp only [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ i, u i + ∑ i, v i)).const_add
      (∑ i, α i + ∑ i, β i)
  exact h1.unique h2

open Finset in
/-- The velocity of the `(k+1)`-st power sum of a moving vector, measured from a fixed origin
`m`: the derivative at `t = 0` of `t ↦ ∑ᵢ ((ρ + tu)ᵢ - m)^{k+1}`. -/
theorem hasDerivAt_sum_pow_line (ρ u : Fin n → ℝ) (m : ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i, ((ρ + t • u) i - m) ^ (k + 1))
      ((k + 1) * ∑ i, (ρ i - m) ^ k * u i) 0 := by
  have h : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ ((ρ + t • u) i - m) ^ (k + 1))
      ((k + 1) * (ρ i - m) ^ k * u i) 0 := by
    intro i
    have h0 : HasDerivAt (fun t : ℝ ↦ (ρ + t • u) i - m) (u i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (ρ i)).sub_const m
    refine (h0.pow (k + 1)).congr_deriv ?_
    simp
  simpa [Finset.sum_fn, mul_sum, mul_assoc] using
    HasDerivAt.sum (u := (univ : Finset (Fin n))) fun i _ ↦ h i

open Finset in
/-- The velocity of the `(k+1)`-st power sum of the *output* roots, measured from a fixed
origin `m`: the derivative at `t = 0` of `t ↦ ∑ᵢ (Ω(α + tu, β + tv)ᵢ - m)^{k+1}`. -/
theorem hasDerivAt_sum_pow_rootMap_line {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) (m : ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i, (rootMap (α + t • u) (β + t • v) i - m) ^ (k + 1))
      ((k + 1) * ∑ i, (rootMap α β i - m) ^ k * jacobian α β (u, v) i) 0 := by
  have hroot := hasDerivAt_rootMap_line hout u v
  have h : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ (rootMap (α + t • u) (β + t • v) i - m) ^ (k + 1))
        ((k + 1) * (rootMap α β i - m) ^ k * jacobian α β (u, v) i) 0 :=
    fun i ↦ (((hasDerivAt_pi.1 hroot i).sub_const m).pow (k + 1)).congr_deriv (by simp)
  simpa [Finset.sum_fn, mul_sum, mul_assoc] using
    HasDerivAt.sum (u := (univ : Finset (Fin n))) fun i _ ↦ h i

open Finset in
/-- The derivative of an additive central moment. If the `(k+1)`-st central moment adds under
`Ω`, then along a separately centered line its polarization does: the pairing of the output
velocity `Jw` with the `k`-th powers of the centered output roots is the pairing of `w` with
the `k`-th powers of the centered input roots. The two instances used are `k = 1`, paper
eq. (48), and `k = 2`, which is what pins `J` down in degree three
(`Outlook/Stability.lean`). -/
theorem sum_pow_mul_balance_jacobian {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) {u v : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) {k : ℕ}
    (hmom : ∀ ρ σ : Fin n → ℝ, ∑ i, Fintype.balance (rootMap ρ σ) i ^ (k + 1) =
      ∑ i, Fintype.balance ρ i ^ (k + 1) + ∑ i, Fintype.balance σ i ^ (k + 1)) :
    ∑ i, Fintype.balance (rootMap α β) i ^ k * jacobian α β (u, v) i =
      ∑ i, Fintype.balance α i ^ k * u i + ∑ i, Fintype.balance β i ^ k * v i := by
  set a := 𝔼 i, α i with ha
  set b := 𝔼 i, β i with hb
  have hbα : ∀ (t : ℝ) (i : Fin n), Fintype.balance (α + t • u) i = (α + t • u) i - a :=
    fun t i ↦ by rw [Fintype.balance_apply, expect_add_smul hu]
  have hbβ : ∀ (t : ℝ) (i : Fin n), Fintype.balance (β + t • v) i = (β + t • v) i - b :=
    fun t i ↦ by rw [Fintype.balance_apply, expect_add_smul hv]
  have hbγ : ∀ (t : ℝ) (i : Fin n), Fintype.balance (rootMap (α + t • u) (β + t • v)) i =
      rootMap (α + t • u) (β + t • v) i - (a + b) :=
    fun t i ↦ by rw [Fintype.balance_apply, expect_rootMap, expect_add_smul hu, expect_add_smul hv]
  have heq : ∀ t : ℝ, ∑ i, (rootMap (α + t • u) (β + t • v) i - (a + b)) ^ (k + 1) =
      ∑ i, ((α + t • u) i - a) ^ (k + 1) + ∑ i, ((β + t • v) i - b) ^ (k + 1) := fun t ↦ by
    simp only [← hbα, ← hbβ, ← hbγ]
    exact hmom _ _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ∑ i, (rootMap (α + t • u) (β + t • v) i - (a + b)) ^ (k + 1))
      (((k : ℝ) + 1) * (∑ i, (α i - a) ^ k * u i) +
        ((k : ℝ) + 1) * ∑ i, (β i - b) ^ k * v i) 0 := by
    simp only [heq]
    exact (hasDerivAt_sum_pow_line α u a k).add (hasDerivAt_sum_pow_line β v b k)
  have hkey := (hasDerivAt_sum_pow_rootMap_line hout u v (a + b) k).unique h2
  have hbal : ∀ i, Fintype.balance (rootMap α β) i = rootMap α β i - (a + b) :=
    fun i ↦ by rw [Fintype.balance_apply, expect_rootMap]
  simp only [hbal, Fintype.balance_apply, ← ha, ← hb]
  field_simp at hkey
  linarith [hkey]

open Finset in
/-- Paper eq. (48) differentiated along a separately centered line: `⟨γ°, Jw⟩ = ⟨α°, u⟩ +
⟨β°, v⟩`, where `γ = Ω(α, β)`. The radial pairing of the output velocity is the radial pairing
of the input velocity. -/
theorem sum_mul_balance_jacobian {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) {u v : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    ∑ i, Fintype.balance (rootMap α β) i * jacobian α β (u, v) i =
      ∑ i, Fintype.balance α i * u i + ∑ i, Fintype.balance β i * v i := by
  simpa using sum_pow_mul_balance_jacobian (k := 1) hout hu hv
    fun ρ σ ↦ sum_sq_balance_sortedRoots_conv ρ σ (realRooted_rootPoly_conv ρ σ)

open Finset in
/-- The third-moment companion of paper eq. (48), differentiated: `⟨(γ°)², Jw⟩ = ⟨(α°)², u⟩ +
⟨(β°)², v⟩`. Together with `sum_mul_balance_jacobian` and `sum_jacobian` it determines `J` on
the separately centered space in degree three, where that space is a plane. -/
theorem sum_sq_mul_balance_jacobian {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) {u v : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    ∑ i, Fintype.balance (rootMap α β) i ^ 2 * jacobian α β (u, v) i =
      ∑ i, Fintype.balance α i ^ 2 * u i + ∑ i, Fintype.balance β i ^ 2 * v i :=
  sum_pow_mul_balance_jacobian (k := 2) hout hu hv fun ρ σ ↦ sum_cube_balance_rootMap ρ σ

end FiniteFree
