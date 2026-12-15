module

public import HeltonVinnikov.Degree
public import HeltonVinnikov.Hanselka
public import HeltonVinnikov.Reduction
public import ToMathlib.LinearAlgebra.Matrix.Polynomial

@[expose] public section

/-!
# The Helton–Vinnikov theorem (Lax conjecture in three variables)

The single interface statement of the Helton–Vinnikov subproject (book, ch. 10; its proof, ch. 18 to
ch. 24): a ternary form of degree `n`, monic in `x` and hyperbolic in the `x`-direction, is
`det (xI - yA - tB)` for real symmetric matrices `A`, `B`. It is stated once, here, in the namespace
`FiniteFree` and in the main library's vocabulary (`IsMonicTernaryForm`, `RealRooted`,
`Represents`); the consumer in `FiniteFreeCurves/` (`Curve/Defect.lean`, Theorem 1.1) refers to this
declaration and to the Hermitian variant `FiniteFree.heltonVinnikovHermitian`
(`HermitianStatement.lean`), and to nothing else in `HeltonVinnikov/`.

The conclusion is spelled with `Represents A B h`, not with its definition `∀ y t,
(y • A + t • B).charpoly = h y t`: that predicate is what the curve chapters state their side of
the interface in, so writing it out here would be the second copy of the statement that the
project's subproject rule forbids, and a later change to its shape would silently stop matching.
`Represents` is therefore made in `FiniteFreeCurves/Vocabulary.lean`, with every definition the
headline statements mention, and developed in `Curve/TernaryForm.lean`, the lowest layer both
sides need.

The form is a family `h : ℝ → ℝ → ℝ[X]` (book, ch. 10). Nothing is claimed about uniqueness of
`(A, B)`, no smoothness of the curve `V(h)` is assumed (the split forms of Theorem 1.1 are
singular), and the matrices are real symmetric, not merely Hermitian.

## The proof

The theorem is **proved here**, from Hanselka's theorem (`HeltonVinnikov/Hanselka.lean`), which
is proved in its turn, its geometric input (the divisibility of the Jacobian) included. The three
steps are Hanselka's own derivation of the Helton–Vinnikov theorem from his Theorem 1 (his §6),
with the homogeneity bookkeeping that this project's representation of forms as families adds:

1. `exists_bivariate` (`Reduction.lean`) dehomogenises at `t = 1`: the form becomes a monic
   `f ∈ ℝ[x][t]` of degree `n` whose specialisations are the fibers `h y 1` and whose
   coefficient of `Xᵐ` has degree at most `n - m`. Real-rootedness transfers unchanged.
2. `hanselka` produces a symmetric `M` over `ℝ[x]` with `M.charpoly = f`, and
   `natDegree_le_one_of_isSymm` (`Degree.lean`, Hanselka's Corollary 6.2) says that the degree
   bounds on the two top coefficients of `f` force the entries of `M` to be linear, whence
   `M = A.map C + X • B.map C` with `A`, `B` real symmetric
   (`Matrix.exists_isSymm_map_C_add_X_smul`, in `ToMathlib`: it is a fact about matrices of
   linear polynomials over any commutative ring, not about this theorem).
3. `represents_of_forall_charpoly` (`Reduction.lean`) rehomogenises: a pencil representing the
   fiber `t = 1` represents the whole form.
-/

open Polynomial

namespace FiniteFree

/-- The Helton–Vinnikov theorem (Lax conjecture in three variables): a ternary form of degree
`n`, monic in `x` and hyperbolic in the `x`-direction, is `det (xI - yA - tB)` for real
symmetric `A`, `B`. Stated once, here; every consumer refers to this declaration. -/
theorem heltonVinnikov {n : ℕ} {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (hhyp : ∀ y t, RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧ Represents A B h := by
  obtain ⟨f, hfm, hfn, hfdeg, hfmap⟩ := HeltonVinnikov.exists_bivariate hform
  have hfr : HeltonVinnikov.RealRootedFamily f := fun a ↦ by rw [hfmap a]; exact hhyp a 1
  obtain ⟨M, hMsymm, hMchar⟩ := HeltonVinnikov.hanselka hfm hfn hfr
  have h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1 := by
    rw [hMchar]; exact (hfdeg (n - 1)).trans (by lia)
  have h₂ : (M.charpoly.coeff (n - 2)).natDegree ≤ 2 := by
    rw [hMchar]; exact (hfdeg (n - 2)).trans (by lia)
  obtain ⟨A, B, hA, hB, hM⟩ := Matrix.exists_isSymm_map_C_add_X_smul hMsymm
    (HeltonVinnikov.natDegree_le_one_of_isSymm hMsymm h₁ h₂)
  refine ⟨B, A, hB, hA, HeltonVinnikov.represents_of_forall_charpoly hform fun y ↦ ?_⟩
  have hspec : M.map (Polynomial.evalRingHom y) = A + y • B := by
    rw [hM]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, smul_eq_mul]
  rw [add_comm, ← hspec, Matrix.charpoly_map, hMchar, hfmap y]

end FiniteFree
