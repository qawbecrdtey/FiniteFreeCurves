module

public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-!
# Ternary forms, monic in `x`, as families of univariate polynomials

The paper's ternary forms `h(x, y, t)` — the universal form `𝓕ₙ`, the curve polynomial `h_w`,
and the determinantal forms `det (xI - yA - tB)` — are all homogeneous of degree `n` and monic
in `x`. The project does not represent them as `MvPolynomial (Fin 3) ℝ` (book, ch. 10): every use
is through the univariate polynomial `x ↦ h(x, y, t)` at a real parameter `(y, t)`, so a form is
a *family* `h : ℝ → ℝ → ℝ[X]`, and this file develops the predicates on such families that
the curve chapters and the Helton–Vinnikov subproject share:

* `IsMonicTernaryForm n h`: `h y t` is monic of degree `n` for every `(y, t)`, and the
  coefficient of `Xᵐ` is a homogeneous polynomial of degree `n - m` in `(y, t)` — the
  homogeneity of the form. The witness is an `MvPolynomial (Fin 2) ℝ`, evaluated at `![y, t]`.
  It is asked for every `m`, not only `m ≤ n`: for `m > n` the coefficient vanishes and `0` is
  homogeneous of degree `0`, so the field is a total statement with no side condition, which is
  what its consumers want (they `choose` the witnesses).
* `HyperbolicFamily h`: monic and real-rooted at every `(y, t)`; this is hyperbolicity in the
  direction `(1, 0, 0)` (Gårding's definition specialised to that direction).
* `SplitsIntoLines n h`: `h y t = ∏ᵢ (X - C (y γᵢ + t zᵢ))`, i.e. `h` is a product of `n` real
  linear forms `x - yγᵢ - tzᵢ`, normalised to be monic in `x`. Written with `rootPoly`, so that
  "the output roots are `y γᵢ + t zᵢ`" is literally the definition.
* `Represents A B h`: `h y t = det (x I - y A - t B)`, i.e. the pair `(A, B)` is a determinantal
  representation of the form. This is the *conclusion* of the Helton–Vinnikov theorem and a
  *hypothesis* of everything the curve chapters deduce from it, so it belongs in the layer the
  two share rather than in either of them, so that the subproject's statement names it instead
  of repeating its definition. Only the four lemmas that unfold it are here; everything that needs
  the spectral theorem — starting with "a *symmetric* pencil is a hyperbolic family" — is in
  `Curve/Pencil.lean`.
* `RepresentsOver R A B h`: the same with the matrices over an `ℝ`-algebra `R` and the fiber
  complexified, `(y • A + t • B).charpoly = (h y t).map (algebraMap ℝ R)`. Its case `R = ℝ` is
  `Represents` (`representsOver_real_iff`) and its case `R = ℂ` with `A`, `B` Hermitian is the
  Hermitian determinantal representation, the conclusion of
  `FiniteFree.heltonVinnikovHermitian`. Both cases feed one and the same defect identity
  (`Curve/Defect.lean`), which is why the *proof* of Theorem 1.1's inequality does not need the
  real symmetric representation.

The Helton–Vinnikov theorem (`HeltonVinnikov/Statement.lean`) is stated with the first
predicate as hypothesis and the last as conclusion; this module is therefore the foundational
layer that the subproject imports, and it imports no theory of the convolution (only the
definitions of `Vocabulary.lean`). The examples —
`h_w` is a monic ternary form and a hyperbolic family, a split family is both — are in
`Curve/Form.lean`.

The definitions of `IsMonicTernaryForm`, `SplitsIntoLines`, `Represents` and `RepresentsOver` are
made in `FiniteFreeCurves/Vocabulary.lean`, with every other definition that a headline statement of
`comparator/` mentions (that module says why); this file develops them.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-- Hyperbolicity in the `x`-direction of a family of polynomials indexed by `(y, t)`: every
fiber is monic and real-rooted (book, ch. 10). -/
def HyperbolicFamily (h : ℝ → ℝ → ℝ[X]) : Prop :=
  (∀ y t, (h y t).Monic) ∧ (∀ y t, RealRooted (h y t))

/-- The paper's unnormalised phrasing of the same thing: `h` is a product of `n` real linear
forms `aᵢx + bᵢy + cᵢt`, with no condition on the `aᵢ`. `SplitsIntoLines` is the normalised
version, and the two agree for a family whose fibers are monic
(`splitsIntoLines_iff_isProductOfLinearForms`). -/
def IsProductOfLinearForms (n : ℕ) (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∃ a b c : Fin n → ℝ, ∀ y t, h y t = ∏ i, (C (a i) * X + C (b i * y + c i * t))

/-- A normalised splitting is a splitting: take `aᵢ = 1`. -/
theorem SplitsIntoLines.isProductOfLinearForms {h : ℝ → ℝ → ℝ[X]} (hh : SplitsIntoLines n h) :
    IsProductOfLinearForms n h := by
  obtain ⟨γ, z, hγz⟩ := hh
  refine ⟨1, -γ, -z, fun y t ↦ ?_⟩
  rw [hγz y t, rootPoly]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (-γ) i * y + (-z) i * t = -((y • γ + t • z) i) := by
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, map_neg, ← sub_eq_add_neg, Pi.one_apply, map_one, one_mul]

/-- Paper Theorem 1.1, last assertion, in the paper's own phrasing: for a family whose fibers
are monic, being a product of `n` real linear forms is being a product of `n` real
linear forms *monic in `x`*. Each `aᵢ` is nonzero, because a vanishing one makes the `i`-th
factor vanish at `(y, t) = (0, 0)`, where the fiber is monic and so nonzero; then `∏ aᵢ = 1`
by monicity, so dividing the `i`-th factor by `aᵢ` normalises the splitting. No hypothesis on
the degree of the fibers is needed: it is forced by the product. -/
theorem splitsIntoLines_iff_isProductOfLinearForms {h : ℝ → ℝ → ℝ[X]}
    (hm : ∀ y t, (h y t).Monic) :
    SplitsIntoLines n h ↔ IsProductOfLinearForms n h := by
  refine ⟨SplitsIntoLines.isProductOfLinearForms, ?_⟩
  rintro ⟨a, b, c, habc⟩
  have ha : ∀ i, a i ≠ 0 := fun i hai ↦ by
    -- at `(y, t) = (0, 0)` the `i`-th factor is `0`, so the fiber is `0` and not monic
    refine (hm 0 0).ne_zero ?_
    rw [habc]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hai, map_zero, zero_mul, zero_add, mul_zero, mul_zero, add_zero, map_zero]
  have hprod : ∏ i, a i = 1 := by
    have hmon := (hm 0 0).leadingCoeff
    rw [habc 0 0, leadingCoeff_prod] at hmon
    rw [← hmon]
    exact Finset.prod_congr rfl fun i _ ↦ (leadingCoeff_linear (ha i)).symm
  refine ⟨fun i ↦ -(b i / a i), fun i ↦ -(c i / a i), fun y t ↦ ?_⟩
  have hfac : ∀ i : Fin n, C (a i) * X + C (b i * y + c i * t) =
      C (a i) * (X - C (((y • fun j ↦ -(b j / a j)) + t • fun j ↦ -(c j / a j)) i)) := fun i ↦ by
    have hg : -(a i * ((y • fun j ↦ -(b j / a j)) + t • fun j ↦ -(c j / a j)) i) =
        b i * y + c i * t := by
      have hai := ha i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [mul_sub, ← C_mul, sub_eq_add_neg, ← C_neg, hg]
  rw [habc y t, rootPoly, Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib,
    ← map_prod, hprod, map_one, one_mul]

/-- The fibers of a hyperbolic family are monic. -/
theorem HyperbolicFamily.monic {h : ℝ → ℝ → ℝ[X]} (hh : HyperbolicFamily h) (y t : ℝ) :
    (h y t).Monic :=
  hh.1 y t

/-- The fibers of a hyperbolic family are real-rooted. -/
theorem HyperbolicFamily.realRooted {h : ℝ → ℝ → ℝ[X]} (hh : HyperbolicFamily h) (y t : ℝ) :
    RealRooted (h y t) :=
  hh.2 y t

/-- A monic ternary form whose fibers are real-rooted is a hyperbolic family. -/
theorem IsMonicTernaryForm.hyperbolicFamily {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (hhyp : ∀ y t, RealRooted (h y t)) : HyperbolicFamily h :=
  ⟨hform.monic, hhyp⟩

/-- The degree parameter of a monic ternary form is unique: it is read off from any one fiber. -/
theorem IsMonicTernaryForm.natDegree_eq {h : ℝ → ℝ → ℝ[X]} {m : ℕ}
    (hform : IsMonicTernaryForm n h) (hm : IsMonicTernaryForm m h) : n = m := by
  rw [← hform.natDegree 0 0, hm.natDegree 0 0]

/-- Homogeneity, in the form the rest of the project uses it: scaling the parameter `(y, t)`
by `c` scales the roots of the fiber by `c`, i.e. `h (cy) (ct) = (h y t).scaleRoots c`. The
statement holds for every `c`, `0` included, where both sides are `Xⁿ`. -/
theorem IsMonicTernaryForm.scaleRoots {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (c y t : ℝ) : h (c * y) (c * t) = (h y t).scaleRoots c := by
  ext m
  obtain ⟨P, hP, hPe⟩ := hform.homogeneous m
  have hsmul : (![c * y, c * t] : Fin 2 → ℝ) = c • ![y, t] := by
    ext i; fin_cases i <;> simp
  rw [coeff_scaleRoots, hform.natDegree y t, hPe, hPe, hsmul, hP.eval_smul, mul_comm]

/-- The fibers of a monic ternary form are nonzero. -/
theorem IsMonicTernaryForm.ne_zero {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (y t : ℝ) : h y t ≠ 0 :=
  (hform.monic y t).ne_zero

/-! ### Determinantal representations -/

variable {A B : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → ℝ → ℝ[X]}

/-- The fiber of a pencil at `(1, 0)` is the characteristic polynomial of `A`. -/
theorem Represents.charpoly_left (hrep : Represents A B h) : A.charpoly = h 1 0 := by
  rw [← hrep, one_smul, zero_smul, add_zero]

/-- The fiber of a pencil at `(0, 1)` is the characteristic polynomial of `B`. -/
theorem Represents.charpoly_right (hrep : Represents A B h) : B.charpoly = h 0 1 := by
  rw [← hrep, zero_smul, one_smul, zero_add]

/-- The fibers of a pencil are monic. -/
theorem Represents.monic (hrep : Represents A B h) (y t : ℝ) : (h y t).Monic :=
  hrep y t ▸ Matrix.charpoly_monic _

/-- The fibers of a pencil have degree `n`. -/
theorem Represents.natDegree (hrep : Represents A B h) (y t : ℝ) : (h y t).natDegree = n := by
  rw [← hrep, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-! ### Determinantal representations over an extension of the scalars -/

section RepresentsOver

variable {R : Type*} [CommRing R] [Algebra ℝ R]

variable {A B : Matrix (Fin n) (Fin n) R} {h : ℝ → ℝ → ℝ[X]}

/-- The fiber of a pencil over `R` at `(1, 0)` is the characteristic polynomial of `A`. -/
theorem RepresentsOver.charpoly_left (hrep : RepresentsOver R A B h) :
    A.charpoly = (h 1 0).map (algebraMap ℝ R) := by
  rw [← hrep, one_smul, zero_smul, add_zero]

/-- The fiber of a pencil over `R` at `(0, 1)` is the characteristic polynomial of `B`. -/
theorem RepresentsOver.charpoly_right (hrep : RepresentsOver R A B h) :
    B.charpoly = (h 0 1).map (algebraMap ℝ R) := by
  rw [← hrep, zero_smul, one_smul, zero_add]

end RepresentsOver

/-- Over `ℝ` itself, representing over the scalars is representing: the scalar extension is the
identity. -/
theorem representsOver_real_iff {A B : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → ℝ → ℝ[X]} :
    RepresentsOver ℝ A B h ↔ Represents A B h := by
  simp only [RepresentsOver, Represents, Algebra.algebraMap_self, Polynomial.map_id]

/-- A real determinantal representation is one over `ℝ`. -/
theorem Represents.representsOver {A B : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → ℝ → ℝ[X]}
    (hrep : Represents A B h) : RepresentsOver ℝ A B h :=
  representsOver_real_iff.2 hrep

/-- A family that splits into `n` real lines is represented by the pair of diagonal matrices
built from its lines, `x - yγᵢ - tzᵢ ↦ (γᵢ, zᵢ)` (paper eq. (34), read backwards). The lines
may be listed in any order, so `γ` can be taken increasing; that is what identifies it with the
output root vector `Ω(α, β)` in the splitting criterion of Theorem 1.1. -/
theorem represents_diagonal_of_splitsIntoLines (hh : SplitsIntoLines n h) :
    ∃ γ z : Fin n → ℝ, Monotone γ ∧ Represents (Matrix.diagonal γ) (Matrix.diagonal z) h := by
  obtain ⟨γ, z, hγz⟩ := hh
  refine ⟨γ ∘ Tuple.sort γ, z ∘ Tuple.sort γ, Tuple.monotone_sort γ, fun y t ↦ ?_⟩
  have hsmul : y • Matrix.diagonal (γ ∘ Tuple.sort γ) + t • Matrix.diagonal (z ∘ Tuple.sort γ) =
      Matrix.diagonal (y • (γ ∘ Tuple.sort γ) + t • (z ∘ Tuple.sort γ)) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    rfl
  rw [hsmul, Matrix.charpoly_diagonal, hγz y t, ← rootPoly,
    show y • (γ ∘ Tuple.sort γ) + t • (z ∘ Tuple.sort γ) = (y • γ + t • z) ∘ Tuple.sort γ from
      rfl, rootPoly_comp_perm]

end FiniteFree
