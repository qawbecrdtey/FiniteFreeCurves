module

public import FiniteFreeCurves.Curve.TernaryForm
public import ToMathlib.Analysis.Polynomial.Order
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# The local equation of a ternary form at a point of the chart `t = 1`

Book, ch. 16. A ternary form `h(x, y, t)` is carried in this project by the family
`h : ℝ → ℝ → ℝ[X]` of its fibers (`IsMonicTernaryForm`, `Curve/TernaryForm.lean`), which is all
that the convolution, the pencil and the split classification ever need. Paper Theorem 7.1 is
different: it is a statement about the *tangent cone* of the curve `h = 0` at a real point, so
the form itself has to appear, as a polynomial in two variables in the affine chart `t = 1`
recentred at the point.

`IsLocalEquation h x₀ y₀ G` says that the binary polynomial `G` is that recentred form:
`G(X, Y) = h(x₀ + X, y₀ + Y, 1)`. It is a predicate rather than a definition, because the
construction from `IsMonicTernaryForm` chooses homogeneous witnesses for the coefficients while
the polynomial itself does not depend on the choice: `IsMonicTernaryForm.exists_isLocalEquation`
produces one and `IsLocalEquation.unique` says there is only one. Paper Theorem 7.1 is a
headline statement of `comparator/Challenge.lean`, so the predicate is made in
`FiniteFreeCurves/Vocabulary.lean`, with the other definitions those statements mention, and
developed here.

## Reading the tangent cone

The point has multiplicity `r` and an ordinary, totally real tangent cone exactly when the
homogeneous components of `G` below degree `r` vanish and the degree-`r` one is a product of
`r` distinct real linear forms; "singular point" and "tangent cone" are not Mathlib notions for
plane curves, and this is their standard definition in terms that Mathlib has
(`MvPolynomial.homogeneousComponent`).

Two bridges make those components computable from the analysis of `Tangent/`, and they are what
the rest of `Geometry/` uses:

* `IsLocalEquation.homogeneousComponent_eq_of_tendsto`, the forward one: if the rescaled fibers
  `Y ↦ h(x₀ + Yz, y₀ + Y, 1) / Yʳ` converge for every `z`, the components below `r` vanish and
  the degree-`r` one is the binary form with those limits as its values on `X₁ = 1`. The proof
  restricts `G` to the line `X₀ = z X₁` — a univariate polynomial whose `d`-th coefficient is
  the degree-`d` component at `(z, 1)`, `MvPolynomial.coeff_aeval_C_mul_X` — and reads the
  coefficients off the limit with `Polynomial.coeff_eq_of_tendsto_div_pow`.
* `IsLocalEquation.coeff_taylor`, the backward one: the Taylor coefficients of the fiber through
  the point are the values of the components at the direction `(1, 0)`, so a point whose local
  equation has no constant and no linear part is a repeated root of its own fiber.

Neither statement mentions the convolution; both are about an arbitrary monic ternary family.
-/

open Polynomial Filter Topology

namespace FiniteFree

variable {n : ℕ} {h : ℝ → ℝ → ℝ[X]} {G : MvPolynomial (Fin 2) ℝ} {x₀ y₀ : ℝ}

/-! ### Existence and uniqueness -/

/-- A monic ternary form has a local equation at every point of the chart `t = 1`: substitute
`y₀ + X₁` and `1` into the homogeneous witness of each coefficient and expand the fiber in
powers of `x₀ + X₀`. -/
theorem IsMonicTernaryForm.exists_isLocalEquation (hform : IsMonicTernaryForm n h) (x₀ y₀ : ℝ) :
    ∃ G, IsLocalEquation h x₀ y₀ G := by
  classical
  choose P hPhom hPeval using hform.homogeneous
  set S : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 1 + MvPolynomial.C y₀, 1] with hS
  refine ⟨∑ m ∈ Finset.range (n + 1),
    MvPolynomial.aeval S (P m) * (MvPolynomial.X 0 + MvPolynomial.C x₀) ^ m, fun Xv Yv ↦ ?_⟩
  have harg : (fun i ↦ MvPolynomial.aeval (![Xv, Yv] : Fin 2 → ℝ) (S i)) = ![y₀ + Yv, 1] := by
    funext i
    fin_cases i <;> simp [hS, add_comm]
  have hcoeff : ∀ m, MvPolynomial.eval (![Xv, Yv] : Fin 2 → ℝ) (MvPolynomial.aeval S (P m))
      = (h (y₀ + Yv) 1).coeff m := fun m ↦ by
    have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℝ) S
      (MvPolynomial.aeval (![Xv, Yv] : Fin 2 → ℝ))) (P m)
    rw [harg] at hcomp
    simpa [MvPolynomial.aeval_eq_eval, hPeval m (y₀ + Yv) 1] using hcomp
  rw [map_sum, eval_eq_sum_range' (n := n + 1)
    (by rw [hform.natDegree (y₀ + Yv) 1]; lia)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, hcoeff m, map_pow, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, add_comm Xv x₀]

/-- The local equation is unique: two binary polynomials with the same values are equal. -/
theorem IsLocalEquation.unique {G' : MvPolynomial (Fin 2) ℝ} (hG : IsLocalEquation h x₀ y₀ G)
    (hG' : IsLocalEquation h x₀ y₀ G') : G = G' := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, hG, hG']

/-! ### The forward bridge: components from a rescaled limit -/

/-- The restriction of the local equation to the line `X₀ = z X₁`, evaluated: it is the fiber
at `y₀ + Y` evaluated at `x₀ + Y z`. -/
private theorem IsLocalEquation.eval_line (hG : IsLocalEquation h x₀ y₀ G) (z Y : ℝ) :
    (MvPolynomial.aeval (fun i ↦ C ((![z, 1] : Fin 2 → ℝ) i) * X) G).eval Y
      = (h (y₀ + Y) 1).eval (x₀ + Y * z) := by
  have harg : (Y • (![z, 1] : Fin 2 → ℝ)) = ![Y * z, Y] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.eval_aeval_C_mul_X, harg, hG]

/-- Paper Theorem 7.1, the shape in which the tangent convolution supplies the tangent cone: if
the rescaled fibers converge for every `z`, the homogeneous components of the local equation
below `r` vanish and the degree-`r` one is the binary form whose values on `X₁ = 1` are the
limits.

No vocabulary of this project occurs in the conclusion, but the statement is not a general fact
about multivariate polynomials either: it is the "initial form from a rescaled limit" step of
paper Theorem 7.1, and it stays here with its consumer (the same judgement as
`card_add_card_le_of_mul_ne_mul` in `Curve/Collision.lean`). What *is* general in it —
restricting a form to a line reads off its homogeneous components, and a binary form is
determined by its dehomogenisation — is `MvPolynomial.coeff_aeval_C_mul_X` and
`MvPolynomial.IsHomogeneous.funext_of_eval_cons_one` in `ToMathlib/`. -/
theorem IsLocalEquation.homogeneousComponent_eq_of_tendsto (hG : IsLocalEquation h x₀ y₀ G)
    {r : ℕ} {f : ℝ → ℝ}
    (hlim : ∀ z : ℝ, Tendsto (fun Y ↦ (h (y₀ + Y) 1).eval (x₀ + Y * z) / Y ^ r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (f z)))
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous r)
    (hFval : ∀ z, MvPolynomial.eval ![z, 1] F = f z) :
    (∀ d < r, MvPolynomial.homogeneousComponent d G = 0) ∧
      MvPolynomial.homogeneousComponent r G = F := by
  have key : ∀ z : ℝ, (∀ d < r,
      MvPolynomial.eval ![z, 1] (MvPolynomial.homogeneousComponent d G) = 0) ∧
      MvPolynomial.eval ![z, 1] (MvPolynomial.homogeneousComponent r G) = f z := fun z ↦ by
    have hcoeff := Polynomial.coeff_eq_of_tendsto_div_pow
      (p := MvPolynomial.aeval (fun i ↦ C ((![z, 1] : Fin 2 → ℝ) i) * X) G)
      ((hlim z).congr fun Y ↦ by rw [hG.eval_line z Y])
    simpa only [MvPolynomial.coeff_aeval_C_mul_X] using hcoeff
  refine ⟨fun d hd ↦ ?_, ?_⟩
  · exact (MvPolynomial.homogeneousComponent_isHomogeneous d G).funext_of_eval_cons_one
      (MvPolynomial.isHomogeneous_zero _ _ _) fun z ↦ by rw [(key z).1 d hd, map_zero]
  · exact (MvPolynomial.homogeneousComponent_isHomogeneous r G).funext_of_eval_cons_one hF
      fun z ↦ by rw [(key z).2, hFval]

/-! ### The backward bridge: the fiber through the point -/

/-- The Taylor coefficients at `x₀` of the fiber through the point are the values of the
homogeneous components of the local equation at the direction `(1, 0)`. In particular a point
whose local equation has neither a constant nor a linear part is a root of multiplicity at
least two of its own fiber, which is the converse half of paper Theorem 7.1: there is no other
kind of real singular point. -/
theorem IsLocalEquation.coeff_taylor (hG : IsLocalEquation h x₀ y₀ G) (d : ℕ) :
    (taylor x₀ (h y₀ 1)).coeff d
      = MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent d G) := by
  rw [← MvPolynomial.coeff_aeval_C_mul_X]
  congr 2
  refine Polynomial.funext fun Y ↦ ?_
  have harg : (Y • (![1, 0] : Fin 2 → ℝ)) = ![Y, 0] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.eval_aeval_C_mul_X, harg, hG, taylor_eval, add_zero, add_comm]

end FiniteFree
