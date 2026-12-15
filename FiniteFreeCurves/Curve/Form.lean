module

public import FiniteFreeCurves.Curve.TernaryForm
public import FiniteFreeCurves.Convolution.RealRooted
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

/-!
# The curve polynomial `h_w` and the finite free curve `C_w`

The central geometric object of the paper (book, ch. 10): for root vectors `α β : Fin n → ℝ` and a
direction `w = u ⊕ v`, the ternary form `h_w(x, y, t) = 𝓕ₙ(x, yα + tu, yβ + tv)` (paper
eq. (7), (28)), and the finite free curve `C_w = V(h_w) ⊆ ℙ²(ℝ)`. In the chart `y = 1` the
fiber `h_w(·, 1, t)` is `P_{α + tu} ⊞[n] P_{β + tv}`: the curve records the output roots when
the inputs move along the straight lines `α + tu`, `β + tv`.

Following the design of `Curve/TernaryForm.lean`, `h_w` is the *family* of univariate
polynomials `curvePoly α β u v y t = P_{yα + tu} ⊞[n] P_{yβ + tv}`, and its properties as a
form are theorems about the family:

* it is monic of degree `n` in `x` (`curvePoly_monic`, `natDegree_curvePoly`), with the
  fibers `Xⁿ` at `(0, 0)`, `P_α ⊞[n] P_β` at `(1, 0)` and `P_u ⊞[n] P_v` at `(0, 1)`;
* homogeneity of degree `n` in `(x, y, t)` is dilation covariance, `curvePoly_smul`: scaling
  `(y, t)` by `c` scales the roots by `c` (`scaleRoots`), for every `c`, `c = 0` included;
* its coefficients are homogeneous polynomials in `(y, t)` (`isMonicTernaryForm_curvePoly`),
  through the coefficient formula of `⊞[n]` and the elementary symmetric functions of the linear
  forms `yγᵢ + tzᵢ` (`isMonicTernaryForm_rootPoly_smul_add_smul`, which is also the statement
  that a split family is a monic ternary form);
* it is hyperbolic in the `x`-direction (`hyperbolicFamily_curvePoly`): each fiber is the
  convolution of two real-rooted polynomials, so it is real-rooted by Walsh's theorem, through
  `Convolution/RealRooted.lean`.

The curve `C_w` itself is the set `curve α β u v` of points of Mathlib's projective plane
`ℙ ℝ (Fin 3 → ℝ)` whose representative `(x, y, t)` satisfies `h_w(x, y, t) = 0`; homogeneity
makes the condition independent of the representative (`mem_curve_mk`), and `[1 : 0 : 0]` is
not on the curve because `h_w(1, 0, 0) = 1` (`mk_pi_single_zero_notMem_curve`). No other module
uses the set: every theorem downstream, the real geometry of `Geometry/` included, is a statement
about the family `curvePoly` at real parameters `(y, t)`.

The definition of `curvePoly` is made in `FiniteFreeCurves/Vocabulary.lean`, with every other
definition that a headline statement of `comparator/` mentions (that module says why); this file
develops it.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ}

/-! ### Split families are monic ternary forms -/

/-- The family `(y, t) ↦ P_{yγ + tz}` of products of the linear forms `x - yγᵢ - tzᵢ` is a
monic ternary form of degree `n`: its coefficient of `Xᵐ` is `(-1)^(n-m)` times the elementary
symmetric function of degree `n - m` in the `yγᵢ + tzᵢ`. -/
theorem isMonicTernaryForm_rootPoly_smul_add_smul (γ z : Fin n → ℝ) :
    IsMonicTernaryForm n (fun y t ↦ rootPoly (y • γ + t • z)) where
  monic _ _ := rootPoly_monic _
  natDegree _ _ := natDegree_rootPoly _
  homogeneous m := by
    rcases lt_or_ge n m with hm | hm
    · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun y t ↦ ?_⟩
      simp [coeff_eq_zero_of_natDegree_lt ((natDegree_rootPoly _).trans_lt hm)]
    · refine ⟨MvPolynomial.C ((-1) ^ (n - m)) * ∑ S ∈ powersetCard (n - m) univ,
        ∏ i ∈ S, (MvPolynomial.C (γ i) * MvPolynomial.X 0 +
          MvPolynomial.C (z i) * MvPolynomial.X 1), ?_, fun y t ↦ ?_⟩
      · refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS ↦ ?_).C_mul _
        have := MvPolynomial.IsHomogeneous.prod S
          (fun i ↦ MvPolynomial.C (γ i) * MvPolynomial.X 0 + MvPolynomial.C (z i) *
            MvPolynomial.X (1 : Fin 2)) (fun _ ↦ 1)
          fun i _ ↦ (MvPolynomial.isHomogeneous_C_mul_X _ _).add
            (MvPolynomial.isHomogeneous_C_mul_X _ _)
        rwa [sum_const, smul_eq_mul, mul_one, (mem_powersetCard.1 hS).2] at this
      · rw [rootPoly_eq_multiset_prod, Multiset.prod_X_sub_C_coeff _ (by simpa using hm),
          Multiset.card_map, card_val, card_univ, Fintype.card_fin, esymm_map_val]
        simp only [map_mul, map_sum, map_prod, map_add, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine sum_congr rfl fun S _ ↦ prod_congr rfl fun i _ ↦ ?_
        ring

/-- A family that splits into `n` real lines is a monic ternary form of degree `n`. -/
theorem SplitsIntoLines.isMonicTernaryForm {h : ℝ → ℝ → ℝ[X]} (hh : SplitsIntoLines n h) :
    IsMonicTernaryForm n h := by
  obtain ⟨γ, z, hγz⟩ := hh
  have : h = fun y t ↦ rootPoly (y • γ + t • z) := funext fun y ↦ funext fun t ↦ hγz y t
  rw [this]
  exact isMonicTernaryForm_rootPoly_smul_add_smul γ z

/-- A family that splits into `n` real lines is hyperbolic: its roots `yγᵢ + tzᵢ` are real. -/
theorem SplitsIntoLines.hyperbolicFamily {h : ℝ → ℝ → ℝ[X]} (hh : SplitsIntoLines n h) :
    HyperbolicFamily h := by
  obtain ⟨γ, z, hγz⟩ := hh
  exact ⟨fun y t ↦ (hγz y t) ▸ rootPoly_monic _, fun y t ↦ (hγz y t) ▸ realRooted_rootPoly _⟩

/-! ### The curve polynomial -/

variable (α β u v : Fin n → ℝ) (y t : ℝ)

/-- `h_w` is monic in `x`. -/
theorem curvePoly_monic : (curvePoly α β u v y t).Monic :=
  monic_rootPoly_conv _ _

/-- `h_w` has degree `n` in `x`. -/
theorem natDegree_curvePoly : (curvePoly α β u v y t).natDegree = n :=
  natDegree_rootPoly_conv _ _

/-- `h_w(x, 0, 0) = xⁿ`; in particular `h_w(1, 0, 0) = 1`. -/
theorem curvePoly_zero_zero : curvePoly α β u v 0 0 = X ^ n := by
  have : rootPoly (0 : Fin n → ℝ) = X ^ n := by simp [rootPoly, prod_const]
  simp only [curvePoly, zero_smul, add_zero, this]
  exact X_pow_conv (natDegree_X_pow_le n)

/-- The fiber of `h_w` at `(1, 0)` is the output polynomial `P_α ⊞[n] P_β`. -/
theorem curvePoly_one_zero : curvePoly α β u v 1 0 = rootPoly α ⊞[n] rootPoly β := by
  simp [curvePoly]

/-- The fiber of `h_w` at `(0, 1)` is `P_u ⊞[n] P_v`, the convolution of the velocities. -/
theorem curvePoly_zero_one : curvePoly α β u v 0 1 = rootPoly u ⊞[n] rootPoly v := by
  simp [curvePoly]

/-- The fibers of `h_w` over the line `y = 1`, the affine chart in which the paper works:
`h_w(·, 1, t) = P_{α + tu} ⊞[n] P_{β + tv}`, the output of the moving inputs. -/
theorem curvePoly_one : curvePoly α β u v 1 t = rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) := by
  rw [curvePoly, one_smul, one_smul]

/-- Homogeneity of `h_w` of degree `n` in `(x, y, t)`, as dilation covariance: scaling
`(y, t)` by `c` scales the roots by `c`. No hypothesis on `c`: at `c = 0` both sides are `Xⁿ`. -/
theorem curvePoly_smul (c : ℝ) :
    curvePoly α β u v (c * y) (c * t) = (curvePoly α β u v y t).scaleRoots c := by
  rw [curvePoly, curvePoly, ← rootPoly_smul_conv]
  congr 2 <;> ext i <;> simp <;> ring

/-- Walsh's theorem for the fibers of `h_w`: each is real-rooted. -/
theorem realRooted_curvePoly : RealRooted (curvePoly α β u v y t) :=
  realRooted_rootPoly_conv _ _

/-- A fiber of `h_w` is the root polynomial of its own increasingly ordered root vector: it is
monic, of degree `n` and real-rooted. This is the bridge every statement about the
multiplicities of a fiber goes through (`Geometry/`). -/
theorem rootPoly_sortedRoots_curvePoly :
    rootPoly (sortedRoots n (curvePoly α β u v y t)) = curvePoly α β u v y t :=
  rootPoly_sortedRoots (curvePoly_monic α β u v y t) (natDegree_curvePoly α β u v y t)
    (realRooted_curvePoly α β u v y t)

/-- The multiplicity of `x` in a fiber of `h_w` is the number of coordinates of its ordered root
vector equal to `x`. -/
theorem rootMultiplicity_curvePoly (x : ℝ) :
    (curvePoly α β u v y t).rootMultiplicity x =
      #{i | sortedRoots n (curvePoly α β u v y t) i = x} := by
  conv_lhs => rw [← rootPoly_sortedRoots_curvePoly α β u v y t]
  exact rootMultiplicity_rootPoly _ x

/-- `h_w` is a monic ternary form of degree `n` (book, ch. 10), i.e. its
coefficient of `Xᵐ` is a homogeneous polynomial of degree `n - m` in `(y, t)`. -/
theorem isMonicTernaryForm_curvePoly : IsMonicTernaryForm n (curvePoly α β u v) where
  monic := curvePoly_monic α β u v
  natDegree := natDegree_curvePoly α β u v
  homogeneous m := by
    choose P hP using (isMonicTernaryForm_rootPoly_smul_add_smul α u).homogeneous
    choose Q hQ using (isMonicTernaryForm_rootPoly_smul_add_smul β v).homogeneous
    rcases le_or_gt m n with hm | hm
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
      refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        MvPolynomial.C (convWeight ℝ n ij.1 ij.2) * (P (n - ij.1) * Q (n - ij.2)), ?_,
        fun y t ↦ ?_⟩
      · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        have := ((hP (n - ij.1)).1.mul (hQ (n - ij.2)).1).C_mul (convWeight ℝ n ij.1 ij.2)
        rw [Nat.sub_sub_self (by lia), Nat.sub_sub_self (by lia), hij] at this
        rwa [Nat.sub_sub_self hk]
      · rw [curvePoly, coeff_conv _ _ hk]
        simp only [map_sum, map_mul, MvPolynomial.eval_C]
        exact sum_congr rfl fun ij _ ↦ by rw [(hP _).2, (hQ _).2, mul_assoc]
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun y t ↦ by
        simp [curvePoly, coeff_conv_of_lt _ _ hm]⟩

/-- `h_w` is hyperbolic in the direction `(1, 0, 0)`, by Walsh's theorem (book, ch. 10). -/
theorem hyperbolicFamily_curvePoly : HyperbolicFamily (curvePoly α β u v) :=
  ⟨curvePoly_monic α β u v, realRooted_curvePoly α β u v⟩

/-! ### The finite free curve -/

/-- The finite free curve `C_w = V(h_w) ⊆ ℙ²(ℝ)`: the points `[x : y : t]` with
`h_w(x, y, t) = 0`, read off from the representative of the point. -/
def curve (α β u v : Fin n → ℝ) : Set (Projectivization ℝ (Fin 3 → ℝ)) :=
  {P | (curvePoly α β u v (P.rep 1) (P.rep 2)).eval (P.rep 0) = 0}

/-- Membership in `C_w` can be tested on any homogeneous coordinates of the point, by
homogeneity of `h_w`. -/
theorem mem_curve_mk {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    Projectivization.mk ℝ p hp ∈ curve α β u v ↔
      (curvePoly α β u v (p 1) (p 2)).eval (p 0) = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  change (curvePoly α β u v ((Projectivization.mk ℝ p hp).rep 1)
    ((Projectivization.mk ℝ p hp).rep 2)).eval ((Projectivization.mk ℝ p hp).rep 0) = 0 ↔ _
  rw [← hc, Units.smul_def, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, curvePoly_smul, scaleRoots_eval_mul, natDegree_curvePoly,
    mul_eq_zero, pow_eq_zero_iff', or_iff_right (by simp [c.ne_zero])]

/-- `[1 : 0 : 0] ∉ C_w`, since `h_w(1, 0, 0) = 1`. (The nonvanishing proof `hp` is a
hypothesis, so that the statement does not carry a proof term.) -/
theorem mk_pi_single_zero_notMem_curve (hp : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ≠ 0) :
    Projectivization.mk ℝ (Pi.single (0 : Fin 3) (1 : ℝ)) hp ∉ curve α β u v := by
  rw [mem_curve_mk]
  simp [curvePoly_zero_zero]

end FiniteFree
