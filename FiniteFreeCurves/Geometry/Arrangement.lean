module

public import FiniteFreeCurves.Curve.Split

@[expose] public section

/-!
# Paper Theorem 7.2: the real collision arrangement, and paper Example 7.3

Book, ch. 16. For simple inputs `α`, `β` and `2 ≤ r ≤ n`, the set `Σ_r` of
velocities `w = u ⊕ v` some real fiber of whose curve carries a root of multiplicity at least
`r` is a finite union of linear subspaces,

  `Σ_r = ⋃_{#S = n - r} (L_{α,β} + ℝ^S)`   (paper eq. (89)),

indexed by the sets `S` of *input labels* — elements of `Fin n ⊕ Fin n`, the `2n` coordinates of
a velocity. `ℝ^S` is `coordSubspace S`, the velocities supported on `S`, and `L_{α,β}` is the
split locus of `Curve/Split.lean`. Since `L_{α,β}` meets every `ℝ^S` with `#S ≤ n - 2` in `0`
(`splitLocus_inf_coordSubspace`), each piece has dimension `n - r + 3` and the pieces are
pairwise distinct (`splitLocus_sup_coordSubspace_injOn`). At `r = n` the index set is a single
point and `Σ_n` is the split locus itself, which is paper Theorem 1.2 read off the arrangement.

## The route

Both inclusions are Fujie's atom theorem plus the exact multiplicity formula
`rootMultiplicity_conv_add`, in the two directions:

* `⊇`: a velocity `w = ℓ + z` with `ℓ = (a1 + cα°, b1 + cβ°)` split and `z` supported on `S`
  is tested at the *single* parameter `(y, t) = (-c, 1)`, where the two moving inputs become
  `a - c𝔼α + z₁` and `b - c𝔼β + z₂`: outside `S` they are constant, so the two blocks have at
  least `2n - #S = n + r` elements together and `rootMultiplicity_conv_add` produces a root of
  multiplicity `≥ r`. No Helton–Vinnikov theorem and no analysis: the whole direction is the
  coefficient formula of `⊞[n]`.
* `⊆`: at a parameter `(y, t)` with a root of multiplicity `r ≥ 2`, first `t ≠ 0` — at `t = 0`
  the fiber is `P_{yα} ⊞[n] P_{yβ}`, which is *simple* by Fujie
  (`simpleRooted_conv_of_injective_left`) — and then Fujie's atom theorem hands over two blocks
  whose sizes add to `n + ρ`, `ρ ≥ r`. On each block the velocity is the split velocity of
  `c = -y/t`, so the difference is supported on the complement of the two blocks, a set of at
  most `n - ρ ≤ n - r` labels, which `Finset.exists_superset_card_eq` inflates to the required
  size. **No `scaleRoots` lemma for `rootMultiplicity` is needed**: a block of `yα + tu` at the
  value `a` is a block of `(y/t)α + u` at `a/t`, so dividing the block equations by `t`
  replaces the normalisation of the parameter.

The support bound `card_support_of_mem_splitLocus` — a nonzero split velocity has at least `n`
nonzero coordinates — is what separates the pieces. It is the injectivity of `α°` (and of `β°`):
for `c ≠ 0` the affine family `i ↦ a + cα°ᵢ` vanishes at no more than one index, so each half of
the velocity has at least `n - 1` nonzero coordinates, and `2(n - 1) ≥ n` for `n ≥ 2`; for
`c = 0` one of the two halves is a nonzero constant vector, with all `n` coordinates nonzero.

## Example 7.3

Paper Example 7.3 is `α = β = u = (-1, 0, 1)`, `v = 0` in degree three, whose curve is
`x(x² - (y + t)² - y²)`: reducible, but with no real singular point, so reducibility of the
curve is strictly weaker than membership in `Σ₂`. The convolution is computed by bilinearity
from `X ⊞[3] X = 0` (`conv_X_conv_X`), and the absence of a real singularity is
`Polynomial.one_lt_rootMultiplicity_iff_isRoot`: a double root of `x³ - Dx` would force
`D = 3x²` and `x³ = Dx`, hence `x = 0` and `D = 0`, while `D = (y + t)² + y² > 0` off the
origin. No square root and no root vector of the cubic is needed.

## Hypotheses

`collisionLocus_eq` and `collisionLocus_self` carry **no hypothesis on `β`**: the `⊇` direction
is a computation, and the `⊆` direction needs a simple input only to know that the fiber over
`t = 0` is simple, for which `α` alone suffices (`simpleRooted_conv_of_injective_left`). Both
hypotheses are needed for the *geometry* of the arrangement — the dimension of a piece and the
distinctness of the pieces, which are the support bound and so need both `α°` and `β°`
injective. `collisionLocus_self` does need `2 ≤ n`, since it is `collisionLocus_eq` at `r = n`;
its conclusion happens to be true for `n ≤ 1` as well (there every velocity is split and every
fiber has a root), but that is a different argument and is not formalized.

The definitions of `coordFun`, `coordSubspace` and `collisionLocus` are made in
`FiniteFreeCurves/Vocabulary.lean`, with every other definition that a headline statement of
`comparator/` mentions (that module says why); this file develops them.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-! ### Coordinates on the space of velocities -/

/-- The coordinate of a left label. -/
@[simp] theorem coordFun_inl (i : Fin n) (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    coordFun (Sum.inl i) w = w.1 i := rfl

/-- The coordinate of a right label. -/
@[simp] theorem coordFun_inr (i : Fin n) (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    coordFun (Sum.inr i) w = w.2 i := rfl

/-- Two velocities with the same coordinates are equal. -/
theorem ext_of_coordFun {w w' : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : ∀ j, coordFun j w = coordFun j w') : w = w' :=
  Prod.ext_iff.2 ⟨funext fun i ↦ h (Sum.inl i), funext fun i ↦ h (Sum.inr i)⟩

/-- The standard velocity of a single input label: the unit vector of that coordinate. -/
def coordVec (j : Fin n ⊕ Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  j.elim (fun i ↦ (Pi.single i 1, 0)) fun i ↦ (0, Pi.single i 1)

/-- The standard velocities *are* the standard basis of `(Fin n → ℝ) × (Fin n → ℝ)` indexed by
the `2n` input labels: `Pi.basisFun` on each half, put side by side by `Basis.prod`. Only the
independence below needs this; the rest of the file uses the duality `coordFun_coordVec`, which
is why `coordVec` is spelled out rather than defined as the basis. -/
theorem coordVec_eq_basis :
    (coordVec : Fin n ⊕ Fin n → (Fin n → ℝ) × (Fin n → ℝ))
      = ⇑((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))) := by
  funext j
  cases j <;> simp [coordVec]

/-- The coordinates of a standard velocity. -/
theorem coordFun_coordVec (j k : Fin n ⊕ Fin n) :
    coordFun k (coordVec j) = if k = j then 1 else 0 := by
  cases j <;> cases k <;> simp [coordVec, Pi.single_apply]

/-- The coordinates of a combination of standard velocities. -/
theorem coordFun_sum_smul_coordVec (T : Finset (Fin n ⊕ Fin n)) (g : Fin n ⊕ Fin n → ℝ)
    (k : Fin n ⊕ Fin n) :
    coordFun k (∑ j ∈ T, g j • coordVec j) = if k ∈ T then g k else 0 := by
  rw [map_sum]
  simp only [map_smul, coordFun_coordVec, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq T k g

/-- Membership in `ℝ^S`, by definition: the coordinates outside `S` vanish. -/
theorem mem_coordSubspace {S : Finset (Fin n ⊕ Fin n)} {w : (Fin n → ℝ) × (Fin n → ℝ)} :
    w ∈ coordSubspace S ↔ ∀ j ∉ S, coordFun j w = 0 := Iff.rfl

/-- Membership in `ℝ^S`, read as a bound on the support of the velocity. -/
theorem mem_coordSubspace_iff_subset {S : Finset (Fin n ⊕ Fin n)}
    {w : (Fin n → ℝ) × (Fin n → ℝ)} :
    w ∈ coordSubspace S ↔ ({j | coordFun j w ≠ 0} : Finset (Fin n ⊕ Fin n)) ⊆ S := by
  rw [mem_coordSubspace]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · by_contra hjS
    exact (mem_filter.1 hj).2 (h j hjS)
  · by_contra h0
    exact hj (h (mem_filter.2 ⟨mem_univ j, h0⟩))

/-- `ℝ^∅` is the zero subspace. -/
theorem coordSubspace_empty : coordSubspace (∅ : Finset (Fin n ⊕ Fin n)) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun w hw ↦
    ext_of_coordFun fun j ↦ by rw [hw j (Finset.notMem_empty j), map_zero]

/-- `ℝ^S` is spanned by the standard velocities of the labels of `S`. -/
theorem coordSubspace_eq_span (S : Finset (Fin n ⊕ Fin n)) :
    coordSubspace S =
      Submodule.span ℝ (Set.range fun j : {x // x ∈ S} ↦ coordVec (j : Fin n ⊕ Fin n)) := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · have hrep : w = ∑ j ∈ S, coordFun j w • coordVec j := by
      refine ext_of_coordFun fun k ↦ ?_
      rw [coordFun_sum_smul_coordVec]
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk, hw k hk]
    rw [hrep]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro - ⟨⟨j, hj⟩, rfl⟩
    refine mem_coordSubspace.2 fun k hk ↦ ?_
    rw [coordFun_coordVec]
    exact ite_eq_right fun (h : k = j) ↦ hk (by rw [h]; exact hj)

/-- The standard velocities of distinct labels are independent: they are a subfamily of a
basis. -/
theorem linearIndependent_coordVec (S : Finset (Fin n ⊕ Fin n)) :
    LinearIndependent ℝ fun j : {x // x ∈ S} ↦ coordVec (j : Fin n ⊕ Fin n) := by
  rw [show (fun j : {x // x ∈ S} ↦ coordVec (j : Fin n ⊕ Fin n))
      = ⇑((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))) ∘ Subtype.val from
    funext fun j ↦ congrFun coordVec_eq_basis _]
  exact ((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))).linearIndependent.comp _
    Subtype.val_injective

/-- `ℝ^S` has dimension `#S`. -/
theorem finrank_coordSubspace (S : Finset (Fin n ⊕ Fin n)) :
    Module.finrank ℝ (coordSubspace S) = #S := by
  rw [coordSubspace_eq_span, finrank_span_eq_card (linearIndependent_coordVec S),
    Fintype.card_coe]

/-- The support of a velocity splits into the supports of its two halves. -/
theorem card_support_mk (w₁ w₂ : Fin n → ℝ) :
    #{j : Fin n ⊕ Fin n | coordFun j (w₁, w₂) ≠ 0} = #{i | w₁ i ≠ 0} + #{i | w₂ i ≠ 0} := by
  have h1 : (({j | coordFun j (w₁, w₂) ≠ 0} : Finset (Fin n ⊕ Fin n))).toLeft
      = ({i | w₁ i ≠ 0} : Finset (Fin n)) := by
    ext i; simp
  have h2 : (({j | coordFun j (w₁, w₂) ≠ 0} : Finset (Fin n ⊕ Fin n))).toRight
      = ({i | w₂ i ≠ 0} : Finset (Fin n)) := by
    ext i; simp
  rw [← Finset.card_toLeft_add_card_toRight, h1, h2]

/-! ### The support of a split velocity -/

/-- The support bound of paper Theorem 7.2: a nonzero velocity of the split locus has at least
`n` nonzero coordinates. With `c = 0` one of the two halves is a nonzero multiple of `1`, with
all `n` coordinates nonzero; with `c ≠ 0` the affine family `i ↦ a + cα°ᵢ` is injective, so it
vanishes at no more than one index and each half has at least `n - 1` nonzero coordinates. -/
theorem card_support_of_mem_splitLocus (hα : Function.Injective α) (hβ : Function.Injective β)
    (hn : 2 ≤ n) {w : (Fin n → ℝ) × (Fin n → ℝ)} (hw : w ∈ splitLocus α β) (hw0 : w ≠ 0) :
    n ≤ #{j : Fin n ⊕ Fin n | coordFun j w ≠ 0} := by
  obtain ⟨u, v⟩ := w
  obtain ⟨a, b, c, rfl, rfl⟩ := (mem_splitLocus_iff u v).1 hw
  rw [card_support_mk]
  rcases eq_or_ne c 0 with rfl | hc
  · -- a pure translation: one of the two halves is a nonzero constant vector
    have hval : ∀ (d : ℝ) (ρ : Fin n → ℝ), d ≠ 0 →
        n ≤ #{i | (d • (1 : Fin n → ℝ) + (0 : ℝ) • Fintype.balance ρ) i ≠ 0} := by
      intro d ρ hd
      have huniv : ({i | (d • (1 : Fin n → ℝ) + (0 : ℝ) • Fintype.balance ρ) i ≠ 0} :
          Finset (Fin n)) = univ := by
        refine Finset.eq_univ_iff_forall.2 fun i ↦ ?_
        simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one, zero_mul, add_zero]
        exact hd
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne b 0 with rfl | hb
      · exact absurd (Prod.ext_iff.2 ⟨by simp, by simp⟩) hw0
      · exact le_trans (hval b β hb) (Nat.le_add_left _ _)
    · exact le_trans (hval a α ha) (Nat.le_add_right _ _)
  · -- a genuine dilation: each half vanishes at no more than one index
    have hone : ∀ (d : ℝ) (ρ : Fin n → ℝ), Function.Injective ρ →
        #{i | (d • (1 : Fin n → ℝ) + c • Fintype.balance ρ) i = 0} ≤ 1 := by
      intro d ρ hρ
      refine card_le_one.2 fun i hi j hj ↦ ?_
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one, Fintype.balance_apply] at hi hj
      refine hρ ?_
      have h : c * (ρ i - ρ j) = 0 := by linear_combination hi - hj
      have h' := (mul_eq_zero.1 h).resolve_left hc
      linarith
    have h1 := hone a α hα
    have h2 := hone b β hβ
    have e1 := Fintype.card_filter_eq_add_card_filter_ne
      (a • (1 : Fin n → ℝ) + c • Fintype.balance α) 0
    have e2 := Fintype.card_filter_eq_add_card_filter_ne
      (b • (1 : Fin n → ℝ) + c • Fintype.balance β) 0
    rw [Fintype.card_fin] at e1 e2
    lia

/-- A velocity of the split locus supported on fewer than `n` labels is zero: the support bound
of paper Theorem 7.2, contrapositive. -/
theorem eq_zero_of_mem_splitLocus_of_card_lt (hα : Function.Injective α)
    (hβ : Function.Injective β) (hn : 2 ≤ n) {T : Finset (Fin n ⊕ Fin n)}
    {w : (Fin n → ℝ) × (Fin n → ℝ)} (hw : w ∈ splitLocus α β) (hT : w ∈ coordSubspace T)
    (hcard : #T < n) : w = 0 := by
  by_contra h0
  have h1 := card_support_of_mem_splitLocus hα hβ hn hw h0
  have h2 := Finset.card_le_card (mem_coordSubspace_iff_subset.1 hT)
  lia

/-- The split locus meets every small coordinate subspace in `0`. -/
theorem splitLocus_inf_coordSubspace (hα : Function.Injective α) (hβ : Function.Injective β)
    (hn : 2 ≤ n) {S : Finset (Fin n ⊕ Fin n)} (hS : #S ≤ n - 2) :
    splitLocus α β ⊓ coordSubspace S = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun w hw ↦
    eq_zero_of_mem_splitLocus_of_card_lt hα hβ hn hw.1 hw.2 (by lia)

/-- Each piece of the arrangement of paper Theorem 7.2 has dimension `#S + 3`. -/
theorem finrank_splitLocus_sup_coordSubspace (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) {S : Finset (Fin n ⊕ Fin n)} (hS : #S ≤ n - 2) :
    Module.finrank ℝ ↥(splitLocus α β ⊔ coordSubspace S) = 3 + #S := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (splitLocus α β) (coordSubspace S)
  rw [splitLocus_inf_coordSubspace hα hβ hn hS, finrank_bot, add_zero,
    finrank_splitLocus hn hα β, finrank_coordSubspace] at h
  exact h

/-- The pieces of the arrangement of paper Theorem 7.2 are pairwise distinct: a label `j ∈ S`
puts its standard velocity in the piece of `S`, and the piece of `S'` can only contain it if
`j ∈ S'`, since the split part of any decomposition is supported on `insert j S'`, a set of
fewer than `n` labels, hence zero. -/
theorem splitLocus_sup_coordSubspace_injOn (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    Set.InjOn (fun S : Finset (Fin n ⊕ Fin n) ↦ splitLocus α β ⊔ coordSubspace S)
      {S | #S ≤ n - 2} := by
  have key : ∀ S S' : Finset (Fin n ⊕ Fin n), #S' ≤ n - 2 →
      splitLocus α β ⊔ coordSubspace S ≤ splitLocus α β ⊔ coordSubspace S' → S ⊆ S' := by
    intro S S' hS' hle j hj
    have hmem : coordVec j ∈ splitLocus α β ⊔ coordSubspace S' :=
      hle (Submodule.mem_sup_right (mem_coordSubspace.2 fun k hk ↦ by
        rw [coordFun_coordVec]
        exact ite_eq_right fun (h : k = j) ↦ hk (by rw [h]; exact hj)))
    obtain ⟨l, hl, z, hz, hsum⟩ := Submodule.mem_sup.1 hmem
    have hlsupp : l ∈ coordSubspace (insert j S') := by
      refine mem_coordSubspace.2 fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hk (mem_insert.2 (Or.inl h))
      have hkS : k ∉ S' := fun h ↦ hk (mem_insert.2 (Or.inr h))
      have h := congrArg (coordFun k) hsum
      rw [map_add, mem_coordSubspace.1 hz k hkS, add_zero, coordFun_coordVec, ite_eq_right hkj] at h
      exact h
    have hcard : #(insert j S') < n := lt_of_le_of_lt (card_insert_le j S') (by lia)
    have hl0 : l = 0 := eq_zero_of_mem_splitLocus_of_card_lt hα hβ hn hl hlsupp hcard
    rw [hl0, zero_add] at hsum
    by_contra hjS
    have h := mem_coordSubspace.1 hz j hjS
    rw [hsum, coordFun_coordVec, ite_eq_left rfl] at h
    exact one_ne_zero h
  intro S hS S' hS' heq
  exact Finset.Subset.antisymm (key S S' hS' heq.le) (key S' S hS heq.ge)

/-! ### The collision locus -/

/-- Paper Theorem 7.2, eq. (89): the real collision arrangement. For `2 ≤ r ≤ n` the set of
velocities with a real fiber carrying a root of multiplicity at least `r` is the union of the
subspaces `L_{α,β} + ℝ^S` over the sets `S` of `n - r` input labels.

No hypothesis on `β`: the inclusion `⊇` is a computation with `⊞[n]`, and `⊆` uses simplicity
of an input only at `t = 0`, where `yα` already provides it. -/
theorem collisionLocus_eq (hα : Function.Injective α) {r : ℕ} (h2 : 2 ≤ r) (hrn : r ≤ n) :
    collisionLocus α β r =
      ⋃ S ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).powersetCard (n - r),
        ((splitLocus α β ⊔ coordSubspace S : Submodule ℝ _) : Set _) := by
  -- the multiplicity of the common value of a family constant off the support of `zz`
  have hcount : ∀ (d : ℝ) (zz : Fin n → ℝ),
      (rootPoly fun i ↦ d + zz i).rootMultiplicity d = #{i | zz i = 0} := by
    intro d zz
    rw [rootMultiplicity_rootPoly]
    congr 1
    ext i
    simp
  ext w
  constructor
  · rintro ⟨y, t, x, hyt, hx⟩
    obtain ⟨u, v⟩ := w
    have hxc : r ≤ (rootPoly (y • α + t • u) ⊞[n] rootPoly (y • β + t • v)).rootMultiplicity x :=
      hx
    -- at `t = 0` the fiber is simple, by Fujie
    have ht : t ≠ 0 := by
      rintro rfl
      have hy : y ≠ 0 := fun h ↦ hyt (Prod.mk_eq_zero.2 ⟨h, rfl⟩)
      have hyα : Function.Injective (y • α) := by
        intro i j hij
        have h : y * α i = y * α j := hij
        exact hα (mul_left_cancel₀ hy h)
      have hs : SimpleRooted
          (rootPoly (y • α + (0 : ℝ) • u) ⊞[n] rootPoly (y • β + (0 : ℝ) • v)) := by
        rw [zero_smul, add_zero, zero_smul, add_zero]
        exact simpleRooted_conv_of_injective_left hyα _
      have h1 : (rootPoly (y • α + (0 : ℝ) • u) ⊞[n]
          rootPoly (y • β + (0 : ℝ) • v)).rootMultiplicity x ≤ 1 := hs.rootMultiplicity_le_one x
      lia
    -- Fujie's atom theorem: two blocks of total size `n + ρ`
    obtain ⟨a, b, -, -, -, hmk⟩ := exists_atom_of_two_le_rootMultiplicity_conv
      (realRooted_rootPoly (y • α + t • u)) (realRooted_rootPoly (y • β + t • v))
      (natDegree_rootPoly _) (natDegree_rootPoly _) (c := x) (by lia)
    rw [rootMultiplicity_rootPoly, rootMultiplicity_rootPoly] at hmk
    -- on a block the velocity is the split velocity of `c = -y/t`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(y / t) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a / t + c * (𝔼 i, α i) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = b / t + c * (𝔼 i, β i) := ⟨_, rfl⟩
    have hval : ∀ (ρ ω : Fin n → ℝ) (d D : ℝ), D = d / t + c * (𝔼 i, ρ i) →
        ∀ i, (y • ρ + t • ω) i = d →
          (D • (1 : Fin n → ℝ) + c • Fintype.balance ρ) i = ω i := by
      intro ρ ω d D hD i hi
      have hi' : y * ρ i + t * ω i = d := hi
      have hω : ω i = d / t + c * ρ i := by
        rw [hc]
        field_simp
        linear_combination hi'
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fintype.balance_apply]
      rw [hD, hω]
      ring
    obtain ⟨z₁, hz₁eq⟩ : ∃ z₁ : Fin n → ℝ,
        u = A • (1 : Fin n → ℝ) + c • Fintype.balance α + z₁ :=
      ⟨u - (A • (1 : Fin n → ℝ) + c • Fintype.balance α), by abel⟩
    obtain ⟨z₂, hz₂eq⟩ : ∃ z₂ : Fin n → ℝ,
        v = B • (1 : Fin n → ℝ) + c • Fintype.balance β + z₂ :=
      ⟨v - (B • (1 : Fin n → ℝ) + c • Fintype.balance β), by abel⟩
    have hzero : ∀ (ρ ω zz : Fin n → ℝ) (d D : ℝ), D = d / t + c * (𝔼 i, ρ i) →
        ω = D • (1 : Fin n → ℝ) + c • Fintype.balance ρ + zz →
        ∀ i, (y • ρ + t • ω) i = d → zz i = 0 := by
      intro ρ ω zz d D hD hω i hi
      have h := congrFun hω i
      rw [Pi.add_apply, hval ρ ω d D hD i hi] at h
      linarith
    -- the remainder is supported on at most `n - r` labels
    have hsmall : #{j : Fin n ⊕ Fin n | coordFun j (z₁, z₂) ≠ 0} ≤ n - r := by
      rw [card_support_mk]
      have s1 : #{i : Fin n | (y • α + t • u) i = a} ≤ #{i : Fin n | z₁ i = 0} :=
        Finset.card_le_card fun i hi ↦ mem_filter.2 ⟨mem_univ i,
          hzero α u z₁ a A hA hz₁eq i (mem_filter.1 hi).2⟩
      have s2 : #{i : Fin n | (y • β + t • v) i = b} ≤ #{i : Fin n | z₂ i = 0} :=
        Finset.card_le_card fun i hi ↦ mem_filter.2 ⟨mem_univ i,
          hzero β v z₂ b B hB hz₂eq i (mem_filter.1 hi).2⟩
      have e1 := Fintype.card_filter_eq_add_card_filter_ne z₁ 0
      have e2 := Fintype.card_filter_eq_add_card_filter_ne z₂ 0
      rw [Fintype.card_fin] at e1 e2
      lia
    have hbig : n - r ≤ Fintype.card (Fin n ⊕ Fin n) := by
      rw [Fintype.card_sum, Fintype.card_fin]
      lia
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_superset_card_eq hsmall hbig
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_sup]
    refine ⟨(A • (1 : Fin n → ℝ) + c • Fintype.balance α,
      B • (1 : Fin n → ℝ) + c • Fintype.balance β),
      (mem_splitLocus_iff _ _).2 ⟨A, B, c, rfl, rfl⟩, (z₁, z₂),
      mem_coordSubspace_iff_subset.2 hSsub, ?_⟩
    rw [Prod.mk_add_mk, ← hz₁eq, ← hz₂eq]
  · intro hw
    obtain ⟨S, hS, hwS⟩ := Set.mem_iUnion₂.1 hw
    obtain ⟨-, hScard⟩ := Finset.mem_powersetCard.1 hS
    rw [SetLike.mem_coe, Submodule.mem_sup] at hwS
    obtain ⟨l, hl, z, hz, rfl⟩ := hwS
    obtain ⟨u₀, v₀⟩ := l
    obtain ⟨z₁, z₂⟩ := z
    obtain ⟨a, b, c, rfl, rfl⟩ := (mem_splitLocus_iff u₀ v₀).1 hl
    obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ,
        u = a • (1 : Fin n → ℝ) + c • Fintype.balance α + z₁ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ,
        v = b • (1 : Fin n → ℝ) + c • Fintype.balance β + z₂ := ⟨_, rfl⟩
    have hpair : (a • (1 : Fin n → ℝ) + c • Fintype.balance α,
        b • (1 : Fin n → ℝ) + c • Fintype.balance β) + (z₁, z₂) = (u, v) := by
      rw [hu, hv, Prod.mk_add_mk]
    rw [hpair]
    -- at the parameter `(-c, 1)` both moving inputs are constant off the support of `z`
    have hmove : ∀ (ρ ω zz : Fin n → ℝ) (d : ℝ),
        ω = d • (1 : Fin n → ℝ) + c • Fintype.balance ρ + zz →
        (-c) • ρ + (1 : ℝ) • ω = fun i ↦ (d - c * (𝔼 j, ρ j)) + zz i := by
      intro ρ ω zz d hω
      funext i
      rw [hω]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, one_mul,
        Fintype.balance_apply]
      ring
    have hbound : n + r ≤ #{i : Fin n | z₁ i = 0} + #{i : Fin n | z₂ i = 0} := by
      have hsub := Finset.card_le_card (mem_coordSubspace_iff_subset.1 hz)
      rw [card_support_mk] at hsub
      have e1 := Fintype.card_filter_eq_add_card_filter_ne z₁ 0
      have e2 := Fintype.card_filter_eq_add_card_filter_ne z₂ 0
      rw [Fintype.card_fin] at e1 e2
      lia
    have hmul := rootMultiplicity_conv_add (n := n)
      (rootPoly_monic fun i ↦ (a - c * (𝔼 j, α j)) + z₁ i).ne_zero
      (rootPoly_monic fun i ↦ (b - c * (𝔼 j, β j)) + z₂ i).ne_zero
      (natDegree_rootPoly _).le (natDegree_rootPoly _).le
      (a := a - c * (𝔼 j, α j)) (b := b - c * (𝔼 j, β j))
      (by rw [hcount, hcount]; lia)
    have hne0 : ((-c : ℝ), (1 : ℝ)) ≠ 0 := by
      intro h
      have h1 : (1 : ℝ) = 0 := congrArg Prod.snd h
      exact one_ne_zero h1
    refine ⟨-c, 1, (a - c * (𝔼 j, α j)) + (b - c * (𝔼 j, β j)), hne0, ?_⟩
    dsimp only
    rw [curvePoly, hmove α u z₁ a hu, hmove β v z₂ b hv, hmul, hcount, hcount]
    lia

/-- `Σ_n = L_{α,β}`: the split locus is the top piece of the arrangement of paper Theorem 7.2,
the index set `{S : #S = 0}` being a single point. This is paper Theorem 1.2 read off the
arrangement — and, like `collisionLocus_eq`, it needs no hypothesis on `β`. -/
theorem collisionLocus_self (hα : Function.Injective α) (hn : 2 ≤ n) :
    collisionLocus α β n = (splitLocus α β : Set _) := by
  rw [collisionLocus_eq hα hn le_rfl, Nat.sub_self, Finset.powersetCard_zero]
  simp [coordSubspace_empty]

/-! ### Paper Example 7.3 -/

/-- The convolution of the two linear polynomials vanishes in degree three: by the differential
form of `⊞[3]` only the second derivative of `X` could contribute, and it is `0`. -/
theorem conv_X_conv_X : (X : ℝ[X]) ⊞[3] X = 0 := by
  have hXd : (X : ℝ[X]).natDegree ≤ 3 := by rw [natDegree_X]; norm_num
  have h2 : derivative^[2] (X : ℝ[X]) = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_X, derivative_one]
  rw [conv_eq_sum_iterate_derivative hXd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Polynomial.coeff_X, h2]

/-- The convolution of two cubics `X³ - A X`: the coefficients add. -/
theorem conv_X_pow_three_sub_C_mul_X (A B : ℝ) :
    (X ^ 3 - C A * X) ⊞[3] (X ^ 3 - C B * X) = X ^ 3 - C (A + B) * X := by
  have hXd : (X : ℝ[X]).natDegree ≤ 3 := by rw [natDegree_X]; norm_num
  have hCX : ∀ D : ℝ, (C D * X : ℝ[X]).natDegree ≤ 3 := fun D ↦
    (natDegree_C_mul_le D X).trans hXd
  have hXp : (X ^ 3 : ℝ[X]).natDegree ≤ 3 := by rw [natDegree_X_pow]
  have hcubic : ∀ D : ℝ, (X ^ 3 - C D * X : ℝ[X]).natDegree ≤ 3 := fun D ↦ by
    refine le_trans (natDegree_sub_le (X ^ 3 : ℝ[X]) (C D * X)) ?_
    exact max_le hXp (hCX D)
  have hzero : (C A * X : ℝ[X]) ⊞[3] (C B * X) = 0 := by
    rw [← smul_eq_C_mul (a := A) (p := (X : ℝ[X])), ← smul_eq_C_mul (a := B) (p := (X : ℝ[X])),
      conv_smul_left, conv_smul_right, conv_X_conv_X, smul_zero, smul_zero]
  rw [conv_sub_left, X_pow_conv (hcubic B), conv_sub_right, conv_X_pow (hCX A), hzero, sub_zero,
    map_add, add_mul]
  ring

/-- The root polynomial of a multiple of `(-1, 0, 1)`. -/
theorem rootPoly_smul_neg_one_zero_one (s : ℝ) :
    rootPoly (s • ![(-1 : ℝ), 0, 1]) = X ^ 3 - C (s ^ 2) * X := by
  have h2 : (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [rootPoly, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    h2, mul_neg, mul_one, mul_zero, map_neg, map_zero, sub_zero, sub_neg_eq_add]
  rw [sq, map_mul]
  ring

/-- Paper Example 7.3, the curve of `α = β = u = (-1, 0, 1)`, `v = 0`:
`h_w(x, y, t) = x(x² - (y + t)² - y²)`. -/
theorem curvePoly_example (y t : ℝ) :
    curvePoly ![-1, 0, 1] ![-1, 0, 1] ![-1, 0, 1] 0 y t =
      X * (X ^ 2 - C ((y + t) ^ 2 + y ^ 2)) := by
  have h1 : y • (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) + t • ![(-1 : ℝ), 0, 1]
      = (y + t) • ![(-1 : ℝ), 0, 1] := (add_smul y t _).symm
  have h2 : y • (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) + t • (0 : Fin 3 → ℝ)
      = y • ![(-1 : ℝ), 0, 1] := by rw [smul_zero, add_zero]
  rw [curvePoly, h1, h2, rootPoly_smul_neg_one_zero_one, rootPoly_smul_neg_one_zero_one,
    conv_X_pow_three_sub_C_mul_X]
  ring

/-- Paper Example 7.3: the curve of `α = β = u = (-1, 0, 1)`, `v = 0` is reducible, yet it has
no real singular point — off the origin `(y + t)² + y² > 0`, and a double root of `x³ - Dx`
would force `D = 3x²` and `x³ = Dx`, hence `x = 0` and `D = 0`. So reducibility of the curve is
strictly weaker than membership in `Σ₂`. -/
theorem notMem_collisionLocus_example :
    ((![-1, 0, 1] : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) ∉ collisionLocus ![-1, 0, 1] ![-1, 0, 1] 2 := by
  rintro ⟨y, t, x, hyt, hx⟩
  have hsq : ∀ c : ℝ, c ≠ 0 → 0 < c ^ 2 := fun c hc ↦
    (sq_nonneg c).lt_of_ne (Ne.symm (pow_ne_zero 2 hc))
  have hD : 0 < (y + t) ^ 2 + y ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · have ht : t ≠ 0 := fun h ↦ hyt (Prod.mk_eq_zero.2 ⟨rfl, h⟩)
      simpa using hsq t ht
    · have hy2 := hsq y hy
      have hyt2 := sq_nonneg (y + t)
      linarith
  have hx' : 2 ≤ (X * (X ^ 2 - C ((y + t) ^ 2 + y ^ 2))).rootMultiplicity x := by
    rw [← curvePoly_example]
    exact hx
  have hne : (X * (X ^ 2 - C ((y + t) ^ 2 + y ^ 2)) : ℝ[X]) ≠ 0 := by
    rw [← curvePoly_example]
    exact (curvePoly_monic _ _ _ _ y t).ne_zero
  obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot (t := x) hne).1 (by lia)
  have hr' : x * (x ^ 2 - ((y + t) ^ 2 + y ^ 2)) = 0 := by
    simpa [IsRoot] using hr
  have hd' : 3 * x ^ 2 - ((y + t) ^ 2 + y ^ 2) = 0 := by
    have h : (derivative (X * (X ^ 2 - C ((y + t) ^ 2 + y ^ 2)) : ℝ[X])).eval x = 0 := hd
    rw [derivative_mul, derivative_X, derivative_sub, derivative_X_pow, derivative_C] at h
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, one_mul,
      sub_zero, Nat.cast_ofNat] at h
    linear_combination h
  have hx3 : x ^ 3 = 0 := by linear_combination (x / 2) * hd' - (1 / 2) * hr'
  have hx0 : x = 0 := (pow_eq_zero_iff (by norm_num)).1 hx3
  rw [hx0] at hd'
  norm_num at hd'
  linarith

end FiniteFree
