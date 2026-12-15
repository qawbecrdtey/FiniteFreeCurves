module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Root vectors and the polynomial `P_α`

For a root vector `α : Fin n → ℝ` the paper defines `P_α(x) = ∏ᵢ (x - αᵢ)`; here it is
`FiniteFree.rootPoly α` (book, ch. 3). The inverse operation, reading off the increasingly
ordered roots of a real-rooted polynomial as a vector, is `FiniteFree.sortedRoots n p`.

`rootPoly` is defined over an arbitrary commutative ring `R`, not just `ℝ`, and its purely
algebraic properties (monic, degree, roots, evaluation, permutation invariance, behaviour under
`Polynomial.map`) are stated at that generality: the Walsh subproject applies the same
polynomial to complex root vectors, and `map_rootPoly` is how a real `P_α` is transported to
`ℂ`. Only `sortedRoots` and the statements about `RealRooted` are specific to `ℝ`.

Vieta's formulas for the three top coefficients of `P_α` are `coeff_rootPoly_succ`,
`two_mul_coeff_rootPoly` and `six_mul_coeff_rootPoly`, written in power sums rather than in
elementary symmetric functions, which is the form the moment identities of
`Convolution/Moments.lean` consume.

Root vectors are plain functions `Fin n → ℝ`, not elements of `EuclideanSpace`; the paper's
norms are written as explicit sums of squares wherever they occur.

The definitions of `rootPoly` and `sortedRoots` are made in `FiniteFreeCurves/Vocabulary.lean`, with
every other definition that a headline statement of `comparator/` mentions (that module says why);
this file develops them.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-! ### The polynomial `P_α` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- `P_α` is monic. -/
theorem rootPoly_monic (α : Fin n → R) : (rootPoly α).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)

/-- `P_α` has degree `n`. -/
theorem natDegree_rootPoly [Nontrivial R] (α : Fin n → R) : (rootPoly α).natDegree = n := by
  simp [rootPoly, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]

/-- `P_α` as a product over the multiset of coordinates of `α`. -/
theorem rootPoly_eq_multiset_prod (α : Fin n → R) :
    rootPoly α = ((Finset.univ.val.map α).map (X - C ·)).prod := by
  rw [rootPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

/-- The roots of `P_α` are the coordinates of `α`, with multiplicity. -/
theorem roots_rootPoly [IsDomain R] (α : Fin n → R) :
    (rootPoly α).roots = Finset.univ.val.map α := by
  rw [rootPoly_eq_multiset_prod, roots_multiset_prod_X_sub_C]

open Finset in
/-- The multiplicity of `a` as a root of `P_α` is the number of coordinates of `α` equal to
`a`. This is how the *blocks* of a collision are counted in the incidence argument of
`Curve/Collision.lean`. -/
theorem rootMultiplicity_rootPoly [IsDomain R] [DecidableEq R] (α : Fin n → R) (a : R) :
    (rootPoly α).rootMultiplicity a = #{i | α i = a} := by
  rw [← count_roots, roots_rootPoly, Multiset.count_map]
  simp only [eq_comm]
  rfl

/-- Evaluating `P_α`. -/
theorem eval_rootPoly (α : Fin n → R) (x : R) : (rootPoly α).eval x = ∏ i, (x - α i) := by
  simp [rootPoly, eval_prod]

/-- Each coordinate of `α` is a root of `P_α`. -/
theorem eval_rootPoly_self (α : Fin n → R) (i : Fin n) : (rootPoly α).eval (α i) = 0 := by
  rw [eval_rootPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- `P_α` does not depend on the order of the coordinates of `α`. -/
theorem rootPoly_comp_perm (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    rootPoly (α ∘ σ) = rootPoly α :=
  Equiv.prod_comp σ fun i ↦ X - C (α i)

/-- A constant root vector gives a point mass: `P_{b 1} = (X - b)ⁿ`. -/
theorem rootPoly_const (b : R) : rootPoly (fun _ : Fin n ↦ b) = (X - C b) ^ n := by
  rw [rootPoly, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Splitting off the `j`-th linear factor of `P_α`: `P_α = (X - αⱼ) ∏_{k ≠ j} (X - α_k)`, with
the cofactor written as the `P` of the root vector `α ∘ succAbove j` on `Fin n`. This is the
polynomial the paper calls `pⱼ` (eq. (66)); stating it in degree `n + 1` avoids both a
truncated subtraction and a subtype index. -/
theorem rootPoly_eq_X_sub_C_mul (α : Fin (n + 1) → R) (j : Fin (n + 1)) :
    rootPoly α = (X - C (α j)) * rootPoly (α ∘ j.succAbove) :=
  Fin.prod_univ_succAbove (fun i ↦ X - C (α i)) j

/-- `X · P_α` is monic. -/
theorem monic_X_mul_rootPoly (α : Fin n → R) : (X * rootPoly α).Monic :=
  monic_X.mul (rootPoly_monic α)

/-- `X · P_α` has degree `n + 1`: it is `P_α` with one extra root at the origin. -/
theorem natDegree_X_mul_rootPoly [Nontrivial R] (α : Fin n → R) :
    (X * rootPoly α).natDegree = n + 1 := by
  rw [monic_X.natDegree_mul (rootPoly_monic α), natDegree_X, natDegree_rootPoly, add_comm]

/-- `P_α` with the `j`-th root moved to `t` (the paper's `f_t`, eq. (66)): only the `j`-th
linear factor changes. -/
theorem rootPoly_update (α : Fin (n + 1) → R) (j : Fin (n + 1)) (t : R) :
    rootPoly (Function.update α j t) = (X - C t) * rootPoly (α ∘ j.succAbove) := by
  have h : Function.update α j t ∘ j.succAbove = α ∘ j.succAbove :=
    funext fun i ↦ Function.update_of_ne (j.succAbove_ne i) _ _
  rw [rootPoly_eq_X_sub_C_mul (Function.update α j t) j, h, Function.update_self]

/-- `P_α` under a ring homomorphism: `map f P_α = P_{f ∘ α}`. -/
theorem map_rootPoly {S : Type*} [CommRing S] (f : R →+* S) (α : Fin n → R) :
    (rootPoly α).map f = rootPoly (fun i ↦ f (α i)) := by
  simp [rootPoly, Polynomial.map_prod]

/-- `∂ P_β = ∑ⱼ ∏_{i ≠ j} (X - βᵢ)`: the derivative of `P_β` is the sum of its cofactors. -/
theorem derivative_rootPoly (β : Fin n → R) :
    derivative (rootPoly β) = ∑ j, ∏ i ∈ Finset.univ.erase j, (X - C (β i)) := by
  simp [rootPoly, derivative_prod_finset]

/-- `∂ P_α` at the root `αᵢ`: only the cofactor of `i` survives, giving `∏_{j ≠ i} (αᵢ - αⱼ)`.
No hypothesis on `α`: with a repeated coordinate the product is `0`, as it should be. -/
theorem eval_derivative_rootPoly (α : Fin n → R) (i : Fin n) :
    (derivative (rootPoly α)).eval (α i) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  rw [derivative_rootPoly, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ _⟩) (by simp)
  · simp

/-- `P_α = (X - α₀) · P_{α'}`, with `α'` the tail of `α`. -/
theorem rootPoly_succ (α : Fin (n + 1) → R) :
    rootPoly α = (X - C (α 0)) * rootPoly (fun i ↦ α i.succ) :=
  Fin.prod_univ_succ _

/-- The top coefficient of `P_α` is `1`. -/
theorem coeff_rootPoly_self [Nontrivial R] (α : Fin n → R) : (rootPoly α).coeff n = 1 := by
  have h := (rootPoly_monic α).coeff_natDegree
  rwa [natDegree_rootPoly] at h

/-- Vieta: the coefficient of `Xⁿ` in `P_α` for `α ∈ Rⁿ⁺¹` is `-∑ᵢ αᵢ`. -/
theorem coeff_rootPoly_succ (α : Fin (n + 1) → R) :
    (rootPoly α).coeff n = -∑ i, α i := by
  simpa [rootPoly] using
    prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) α (by simp)

/-- Vieta: twice the coefficient of `Xⁿ` in `P_α` for `α ∈ Rⁿ⁺²` is `(∑ᵢ αᵢ)² - ∑ᵢ αᵢ²`. -/
theorem two_mul_coeff_rootPoly (α : Fin (n + 2) → R) :
    2 * (rootPoly α).coeff n = (∑ i, α i) ^ 2 - ∑ i, α i ^ 2 := by
  induction n with
  | zero =>
    rw [rootPoly, Fin.prod_univ_two, mul_coeff_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
    ring
  | succ n ih =>
    rw [rootPoly_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_rootPoly_succ,
      mul_sub, ih, Fin.sum_univ_succ α, Fin.sum_univ_succ (fun i ↦ α i ^ 2)]
    ring

/-- Vieta: `-6` times the coefficient of `Xⁿ` in `P_α` for `α ∈ Rⁿ⁺³` is
`(∑ᵢ αᵢ)³ - 3 (∑ᵢ αᵢ)(∑ᵢ αᵢ²) + 2 ∑ᵢ αᵢ³`, which is `6 e₃` written in power sums (Newton). The
induction step splits off `α₀` and uses both this statement and `two_mul_coeff_rootPoly` for the
tail, since `(X - C α₀) · P_{α'}` reads the two top coefficients of `P_{α'}`. -/
theorem six_mul_coeff_rootPoly (α : Fin (n + 3) → R) :
    -6 * (rootPoly α).coeff n =
      (∑ i, α i) ^ 3 - 3 * (∑ i, α i) * (∑ i, α i ^ 2) + 2 * ∑ i, α i ^ 3 := by
  induction n with
  | zero =>
    rw [rootPoly, Fin.prod_univ_three, mul_coeff_zero, mul_coeff_zero, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
    ring
  | succ n ih =>
    rw [rootPoly_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, Fin.sum_univ_succ α,
      Fin.sum_univ_succ fun i ↦ α i ^ 2, Fin.sum_univ_succ fun i ↦ α i ^ 3]
    linear_combination ih (fun i ↦ α i.succ) +
      3 * α 0 * two_mul_coeff_rootPoly (n := n + 1) fun i ↦ α i.succ

end CommRing

/-- `P_α` is real-rooted. -/
theorem realRooted_rootPoly (α : Fin n → ℝ) : RealRooted (rootPoly α) := by
  refine splits_iff_card_roots.2 ?_
  simp [roots_rootPoly, natDegree_rootPoly]

/-- `P_α` has pairwise distinct roots iff the coordinates of `α` are pairwise distinct. This
is the form in which a *collision* is recognised: `¬ (rootPoly ρ).roots.Nodup` says that two
coordinates of `ρ` agree. -/
theorem nodup_roots_rootPoly_iff (α : Fin n → ℝ) :
    (rootPoly α).roots.Nodup ↔ Function.Injective α := by
  rw [roots_rootPoly, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]

/-- `P_α` is simple-rooted iff the coordinates of `α` are pairwise distinct. -/
theorem simpleRooted_rootPoly_iff (α : Fin n → ℝ) :
    SimpleRooted (rootPoly α) ↔ Function.Injective α :=
  ⟨((nodup_roots_rootPoly_iff α).1 ·.nodup),
    (⟨realRooted_rootPoly α, (nodup_roots_rootPoly_iff α).2 ·⟩)⟩

/-- A monic polynomial of degree `n` with `n` pairwise distinct roots `α` is `P_α`: the `n`
distinct roots already exhaust the degree, so there is no room for another one. This is how a
family of branches is recognised as *all* the roots of the polynomial it solves
(`Tangent/Branches.lean`), and it is the only place where the count is made. -/
theorem rootPoly_eq_of_injective_isRoot {p : ℝ[X]} (hm : p.Monic) (hn : p.natDegree = n)
    {α : Fin n → ℝ} (hα : Function.Injective α) (hr : ∀ i, p.IsRoot (α i)) : rootPoly α = p := by
  have hnodup : (Finset.univ.val.map α).Nodup := by
    rw [Fin.univ_val_map, Multiset.coe_nodup]
    exact List.nodup_ofFn.2 hα
  have hle : Finset.univ.val.map α ≤ p.roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact mem_roots'.2 ⟨hm.ne_zero, hr i⟩
  have heq : Finset.univ.val.map α = p.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa [hn] using p.card_roots')
  have hsplit : RealRooted p := splits_iff_card_roots.2 (by rw [← heq, hn]; simp)
  rw [rootPoly_eq_multiset_prod, heq]
  conv_rhs => rw [hsplit.eq_prod_roots]
  rw [hm.leadingCoeff, map_one, one_mul]

/-! ### Sorted roots -/

/-- The sorted root vector does not depend on the declared length, only on the index: both
sides are the same entry of the same sorted list. This is what lets the roots of polynomials of
*varying* degree — the tangent polynomials of the several clusters of a collision — be indexed
uniformly by `Fin n` (`Tangent/Branches.lean`). -/
theorem sortedRoots_mk_eq (p : ℝ[X]) {m m' j : ℕ} (hj : j < m) (hj' : j < m') :
    sortedRoots m p ⟨j, hj⟩ = sortedRoots m' p ⟨j, hj'⟩ :=
  rfl

/-- The sorted root vector is monotone as long as `p` has at least `n` roots. -/
theorem sortedRoots_monotone {p : ℝ[X]} (hn : n ≤ p.roots.card) :
    Monotone (sortedRoots n p) := by
  intro i j hij
  simp_rw [sortedRoots]
  have := Multiset.length_sort (s := p.roots) (· ≤ ·)
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  exact (Multiset.pairwise_sort p.roots _).sortedLE.getElem_le_getElem_of_le hij

/-- If `p` has exactly `n` roots, the sorted root vector lists them: as a multiset, its
coordinates are `p.roots`. -/
theorem univ_val_map_sortedRoots {p : ℝ[X]} (hn : p.roots.card = n) :
    Finset.univ.val.map (sortedRoots n p) = p.roots := by
  rw [Fin.univ_val_map, ← Multiset.sort_eq p.roots (· ≤ ·)]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun _ _ h ↦ ?_
  simp [sortedRoots, List.getElem?_eq_getElem h]

/-- A real-rooted polynomial of degree `n` is its leading coefficient times `P_α` for its
sorted root vector `α`. -/
theorem leadingCoeff_smul_rootPoly_sortedRoots {p : ℝ[X]} (hn : p.natDegree = n)
    (hr : RealRooted p) : p.leadingCoeff • rootPoly (sortedRoots n p) = p := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  rw [smul_eq_C_mul, rootPoly_eq_multiset_prod, univ_val_map_sortedRoots hc]
  exact hr.eq_prod_roots.symm

/-- A monic real-rooted polynomial of degree `n` is `P_α` for its sorted root vector `α`. -/
theorem rootPoly_sortedRoots {p : ℝ[X]} (hm : p.Monic) (hn : p.natDegree = n)
    (hr : RealRooted p) : rootPoly (sortedRoots n p) = p := by
  simpa [hm.leadingCoeff] using leadingCoeff_smul_rootPoly_sortedRoots hn hr

/-- A monotone vector whose coordinates are exactly the roots of `p`, with multiplicity, is
the sorted root vector of `p`. -/
theorem sortedRoots_eq_of_monotone {p : ℝ[X]} {v : Fin n → ℝ} (hv : Monotone v)
    (h : Finset.univ.val.map v = p.roots) : sortedRoots n p = v := by
  funext i
  have hl : p.roots.sort (· ≤ ·) = List.ofFn v := by
    apply List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE hv.sortedLE_ofFn
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← h, Fin.univ_val_map]
  simp [sortedRoots, hl]

/-- Sorting the roots of `P_α` for monotone `α` gives back `α`. -/
theorem sortedRoots_rootPoly {α : Fin n → ℝ} (hα : Monotone α) :
    sortedRoots n (rootPoly α) = α :=
  sortedRoots_eq_of_monotone hα (roots_rootPoly α).symm

/-- Sorting the roots of `P_ρ` sorts the coordinates of `ρ`. Unlike `sortedRoots_rootPoly`
this needs no hypothesis on `ρ`, which is what makes it the right tool for reading a statistic
(the variance, say) off the sorted output of a convolution. -/
theorem sortedRoots_rootPoly_comp_sort (ρ : Fin n → ℝ) :
    sortedRoots n (rootPoly ρ) = ρ ∘ Tuple.sort ρ :=
  sortedRoots_eq_of_monotone (Tuple.monotone_sort ρ)
    (by rw [← roots_rootPoly (ρ ∘ Tuple.sort ρ), rootPoly_comp_perm, roots_rootPoly])

/-- Two root vectors with the same root polynomial differ by a permutation of the
coordinates: `sortedRoots` lists both, in increasing order, by
`sortedRoots_rootPoly_comp_sort`. This is what carries a statistic proved for the *sorted*
root vector of a polynomial — the mean, the variance, the entropy of the roots of `H_{n,τ}`,
say — to every vector with that root polynomial, through the `_comp_perm` invariance lemmas. -/
theorem exists_comp_perm_of_rootPoly_eq {ρ σ : Fin n → ℝ} (h : rootPoly ρ = rootPoly σ) :
    ∃ π : Equiv.Perm (Fin n), ρ = σ ∘ π := by
  have hs : ρ ∘ Tuple.sort ρ = σ ∘ Tuple.sort σ := by
    rw [← sortedRoots_rootPoly_comp_sort, ← sortedRoots_rootPoly_comp_sort, h]
  refine ⟨(Tuple.sort ρ).symm.trans (Tuple.sort σ), funext fun i ↦ ?_⟩
  simpa using congrFun hs ((Tuple.sort ρ).symm i)

/-- `P_β` is a point mass exactly when `β` is constant: a root vector with the same root
polynomial as a constant one is a permutation of it, hence constant. This is how the paper's
hypothesis "`q` is not a point mass" is read on root vectors (`Contraction/Jacobian.lean`). -/
theorem rootPoly_eq_pow_iff (β : Fin n → ℝ) (b : ℝ) :
    rootPoly β = (X - C b) ^ n ↔ β = fun _ ↦ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, rootPoly_const]⟩
  obtain ⟨π, hπ⟩ := exists_comp_perm_of_rootPoly_eq (h.trans (rootPoly_const b).symm)
  exact hπ

/-- The sorted root vector of a real-rooted polynomial of degree `n` is strictly increasing iff
the roots are pairwise distinct. -/
theorem strictMono_sortedRoots_iff {p : ℝ[X]} (hn : p.natDegree = n) (hr : RealRooted p) :
    StrictMono (sortedRoots n p) ↔ p.roots.Nodup := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  rw [← univ_val_map_sortedRoots hc, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]
  exact ⟨StrictMono.injective, ((sortedRoots_monotone hc.ge).strictMono_of_injective ·)⟩

end FiniteFree
