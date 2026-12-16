# When Finite Free Curves Split — a Lean 4 formalization

A [Lean 4](https://lean-lang.org/) / [Mathlib](https://github.com/leanprover-community/mathlib4)
formalization of *When Finite Free Curves Split*, by Baran Hashemi and Jihoon Hyun
([arXiv:2609.10367](https://arxiv.org/abs/2609.10367); the PDF is included at the repository
root).

**The numbered results of the paper's Sections 2–8 are formalized, and the package contains no
`sorry`.** The few formalized only in part or not at all (among them Questions 8.2–8.5 and the
global layer of Theorem 7.4) are listed, with what is missing, in the `alignment` of
[`formalization.yaml`](formalization.yaml) and in the book's Appendix A. `lake build` succeeds
with no warning. Everything — including Walsh's theorem and
Fujie's atom theorem, the two external inputs the paper cites, and Hanselka's Theorem 4.1, the
divisibility of the Jacobian of a curve, which was the package's one assumption until the
divisor theory built for it proved it — is proved from Mathlib. See
[The assumption that was the one `sorry`](#the-assumption-that-was-the-one-sorry).

Alongside the Lean code the repository carries two deliverables that are part of the project:

* [`papers/`](papers/) — a book (LaTeX) that explains the formalized paper, and the three
  theorems of the literature it rests on, to undergraduates and early graduate students: the
  mathematics as the library proves it, every place where the formalization departs from the
  literature, and every correction to the literature. The previous edition, the formalization
  plan with its milestones, is kept in `papers/old/`.
* [`records/`](records/) — one directory per Claude Code session, logging what was attempted,
  what compiled, which Mathlib lemmas were found or missing, and every dead end. The project is
  also an experiment in autoformalization, so failures are recorded as carefully as successes.

---

## Where the paper's main results live

The Lean declarations are in namespace `FiniteFree`; the last column names the theorem in namespace
`Comparator` that restates each of them for the Comparator check
([Checking the proofs with Comparator](#checking-the-proofs-with-comparator)).

| Paper | Statement | Lean declaration | File | Comparator theorem |
|---|---|---|---|---|
| **Theorem 1.1** | matrix defect, eq. (9) — the pencil exists | `exists_symm_pencil` | [`FiniteFreeCurves/Curve/Defect.lean`](FiniteFreeCurves/Curve/Defect.lean) | `theorem_1_1_eq_9_symmetric` |
| **Theorem 1.1** | eq. (9) with a Hermitian pencil — unconditional | `exists_herm_pencil` | [`FiniteFreeCurves/Curve/Defect.lean`](FiniteFreeCurves/Curve/Defect.lean) | `theorem_1_1_eq_9_hermitian` |
| **Theorem 1.1** | matrix defect, eq. (10) — the identity | `defect_eq_offDiagEnergy` | [`FiniteFreeCurves/Curve/Defect.lean`](FiniteFreeCurves/Curve/Defect.lean) | `theorem_1_1_eq_10` |
| **Theorem 1.1** | matrix defect, eq. (34) — the splitting criterion | `defect_eq_zero_iff` | [`FiniteFreeCurves/Curve/Defect.lean`](FiniteFreeCurves/Curve/Defect.lean) | `theorem_1_1_eq_34` |
| **Theorem 1.2** | split classification, eq. (11) | `splitsIntoLines_curvePoly_iff` | [`FiniteFreeCurves/Curve/Split.lean`](FiniteFreeCurves/Curve/Split.lean) | `theorem_1_2_eq_11` |
| **Theorem 1.2** | the split locus, eq. (12) | `splitsIntoLines_curvePoly_iff_mem_splitLocus`, `finrank_splitLocus` | [`FiniteFreeCurves/Curve/Split.lean`](FiniteFreeCurves/Curve/Split.lean) | `theorem_1_2_mem_splitLocus`, `theorem_1_2_eq_12` |
| **Corollary 1.3** | the bound: `J` is a contraction on centered directions | `sum_sq_jacobian_le` | [`FiniteFreeCurves/Curve/Stam.lean`](FiniteFreeCurves/Curve/Stam.lean) | `corollary_1_3_contraction` |
| **Corollary 1.3** | the bound is attained at the radial direction, eqs. (47)–(48) | `sum_sq_jacobian_balance` | [`FiniteFreeCurves/Curve/SingularDirection.lean`](FiniteFreeCurves/Curve/SingularDirection.lean) | `corollary_1_3_radial` |
| **Corollary 1.3** | unit singular direction, eq. (13) | `sum_sq_jacobian_eq_iff` | [`FiniteFreeCurves/Curve/SingularDirection.lean`](FiniteFreeCurves/Curve/SingularDirection.lean) | `corollary_1_3_eq_13` |
| **Remark 1.4** | both simplicity hypotheses are needed | *(no declaration — see below)* | — | — |
| **Theorem 1.5** | Hermite equality, Stam half | `stam_eq_iff` | [`FiniteFreeCurves/Equality/Stam.lean`](FiniteFreeCurves/Equality/Stam.lean) | `theorem_1_5_stam` |
| **Theorem 1.5** | Hermite equality, entropy-power half | `entropyPower_eq_iff` | [`FiniteFreeCurves/Equality/EntropyPower.lean`](FiniteFreeCurves/Equality/EntropyPower.lean) | `theorem_1_5_entropyPower` |
| **Theorem 1.5** | the two equality cases agree | `invFisher_eq_iff_entropyPower_eq` | [`FiniteFreeCurves/Equality/EntropyPower.lean`](FiniteFreeCurves/Equality/EntropyPower.lean) | `theorem_1_5_agree` |
| **Theorem 1.6** | real singularities are ordinary, and lie in one fiber | `homogeneousComponent_localEq`, `two_le_rootMultiplicity_of_homogeneousComponent`, `eq_of_two_le_rootMultiplicity` | [`FiniteFreeCurves/Geometry/Singularities.lean`](FiniteFreeCurves/Geometry/Singularities.lean) | `theorem_1_6_ordinary`, `theorem_1_6_ordinary_converse`, `theorem_1_6_one_fiber` |
| **Theorem 1.6** | the arrangement `Σ_r`, eq. (16) | `collisionLocus_eq` | [`FiniteFreeCurves/Geometry/Arrangement.lean`](FiniteFreeCurves/Geometry/Arrangement.lean) | `theorem_1_6_eq_16` |
| **Corollary 3.2** | the finite free Stam inequality, by the matrix proof | `stam` | [`FiniteFreeCurves/Curve/Stam.lean`](FiniteFreeCurves/Curve/Stam.lean) | `corollary_3_2` |

> **There is no Theorem 1.4 in the paper.** The number 1.4 is **Remark 1.4**, which observes that
> both simplicity hypotheses are needed: if `P_β = xⁿ` then the output is `P_α` itself, every
> centered direction `u ⊕ 0` preserves norm, and the classification fails. It is not a separate
> Lean declaration; it is *why* `splitsIntoLines_curvePoly_iff` and `sum_sq_jacobian_eq_iff` each
> carry a hypothesis `hβ : Function.Injective β`, and the computation behind the counterexample
> is `conv_X_pow` (`p ⊞[n] Xⁿ = p`) in
> [`FiniteFreeCurves/Convolution/Def.lean`](FiniteFreeCurves/Convolution/Def.lean). The
> book explains it in `papers/chapter-12/section-2/subsection-4.tex`.

A complete map from *every* numbered statement of the paper (lemmas, propositions, examples,
the appendices) to its Lean name is in the book, Appendix A (`papers/chapter-A/`), generated from
the `alignment` of [`formalization.yaml`](formalization.yaml).

### The statements in full

**Theorem 1.1 (the matrix defect).** The paper's identity is
`‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F`. Its left-hand side is the definition `defect`,
and its right-hand side is `offDiagEnergy U B`, the sum of the squared off-diagonal entries of
`Uᵀ B U`:

```lean
/-- Paper eq. (9): a real symmetric pencil representing `h_w` exists. -/
theorem exists_symm_pencil (α β u v : Fin n → ℝ) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧ Represents A B (curvePoly α β u v)

/-- Paper Theorem 1.1, eq. (10): the matrix defect identity. -/
theorem defect_eq_offDiagEnergy (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hB : B.IsSymm) (hrep : Represents A B (curvePoly α β u v)) (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal (rootMap α β)) :
    defect α β u v = offDiagEnergy U B

/-- Paper Theorem 1.1, eq. (34): the defect vanishes exactly when `h_w` splits into lines. -/
theorem defect_eq_zero_iff (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    defect α β u v = 0 ↔ SplitsIntoLines n (curvePoly α β u v)
```

Symmetry of `A` is not a hypothesis of the identity: `hU` and `hdiag` already force it.
`exists_symm_pencil` is the **only** use of the Helton–Vinnikov theorem in the whole library.

**Theorem 1.2 (classification of split finite free curves).**

```lean
theorem splitsIntoLines_curvePoly_iff (hα : Function.Injective α) (hβ : Function.Injective β)
    (u v : Fin n → ℝ) :
    SplitsIntoLines n (curvePoly α β u v) ↔
      ∃ a b c : ℝ, u = a • 1 + c • Fintype.balance α ∧ v = b • 1 + c • Fintype.balance β

theorem finrank_splitLocus (hn : 2 ≤ n) (hα : Function.Injective α) (β : Fin n → ℝ) :
    Module.finrank ℝ (splitLocus α β) = 3
```

**Corollary 1.3 (the unit singular direction).** The paper's three assertions are three Lean
theorems, each checked by Comparator: the operator-norm bound is `sum_sq_jacobian_le`
(`Curve/Stam.lean`), it is attained at the radial direction by `sum_sq_jacobian_balance`, and the
singular value `1` is simple by

```lean
theorem sum_sq_jacobian_eq_iff (hα : Function.Injective α) (hβ : Function.Injective β)
    {u v : Fin n → ℝ} (hw : (u, v) ∈ separatelyCentered n) :
    ∑ i, jacobian α β (u, v) i ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 ↔
      ∃ c : ℝ, (u, v) = c • (Fintype.balance α, Fintype.balance β)
```

The three carry no hypothesis on `n`, and the equivalence holds in every degree; but they say
what the paper says only for `n ≥ 2`, where the radial direction `α° ⊕ β°` is nonzero. For
`n ≤ 1` the separately centered space is `{0}`: the restricted Jacobian is the zero map, with
operator norm `0` and no singular value `1`, and all three statements hold trivially.

**Theorem 1.5 (Hermite equality).**

```lean
theorem stam_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α) (hβ : Function.Injective β) :
    invFisher (rootMap α β) = invFisher α + invFisher β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb

theorem entropyPower_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    entropyPower (rootMap α β) = entropyPower α + entropyPower β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb

theorem invFisher_eq_iff_entropyPower_eq (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    invFisher (rootMap α β) = invFisher α + invFisher β ↔
      entropyPower (rootMap α β) = entropyPower α + entropyPower β
```

`IsHermiteRoots α τ` says `rootPoly α = taylor m (heatPoly n τ)` for some `m`: `α` is the root
vector of a translated, positively scaled Hermite polynomial.

**Theorem 1.6 (real singularities of finite free curves).** The paper's three assertions are
four Lean theorems, in two files, all four checked by Comparator. First, every real singularity is an ordinary multiple point
with distinct real tangent lines: at a root `x₀` of multiplicity `r ≥ 2` of the fiber over
`[-c : 1]`, the local equation has no homogeneous component below degree `r`, and its degree-`r`
component — the tangent cone — is a nonzero constant times a product of `r` *pairwise distinct
real* linear forms.

```lean
theorem homogeneousComponent_localEq (hα : Function.Injective α) (hβ : Function.Injective β)
    {c x₀ : ℝ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : IsLocalEquation (curvePoly α β u v) x₀ (-c) G)
    (hr : 2 ≤ (curvePoly α β u v (-c) 1).rootMultiplicity x₀) :
    (∀ d < (curvePoly α β u v (-c) 1).rootMultiplicity x₀,
        MvPolynomial.homogeneousComponent d G = 0) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∃ ζ : Fin ((curvePoly α β u v (-c) 1).rootMultiplicity x₀) → ℝ,
        StrictMono ζ ∧
          MvPolynomial.homogeneousComponent
              ((curvePoly α β u v (-c) 1).rootMultiplicity x₀) G =
            MvPolynomial.C κ *
              ∏ ℓ, (MvPolynomial.X 0 - MvPolynomial.C (ζ ℓ) * MvPolynomial.X 1)
```

The constant is `tangentConst` and the slopes `ζ` are the roots of `tangentPoly` (paper
eqs. (70)–(71), `Tangent/Convolution.lean`), for the colliding pair Fujie's atom theorem
produces. Its converse says that no smooth point is mistaken for a singular one, so between them
the two account for every real singularity in the chart:

```lean
theorem two_le_rootMultiplicity_of_homogeneousComponent {y₀ x₀ : ℝ}
    {G : MvPolynomial (Fin 2) ℝ} (hG : IsLocalEquation (curvePoly α β u v) x₀ y₀ G)
    (h0 : MvPolynomial.homogeneousComponent 0 G = 0)
    (h1 : MvPolynomial.homogeneousComponent 1 G = 0) :
    2 ≤ (curvePoly α β u v y₀ 1).rootMultiplicity x₀
```

Second, they all lie in at most one fiber of `[x : y : t] ↦ [y : t]` — in the chart `t = 1`, two
repeated output roots occur at the same parameter, whatever their fibers:

```lean
theorem eq_of_two_le_rootMultiplicity (hα : Function.Injective α) (hβ : Function.Injective β)
    {y₁ y₂ x₁ x₂ : ℝ} (h₁ : 2 ≤ (curvePoly α β u v y₁ 1).rootMultiplicity x₁)
    (h₂ : 2 ≤ (curvePoly α β u v y₂ 1).rootMultiplicity x₂) : y₁ = y₂
```

Third, eq. (16): the velocities whose curve carries a real point of multiplicity at least `r`
form the arrangement `Σ_r = ⋃_{|S| = n-r} (L_{α,β} + ℝ^S)`, where `coordSubspace S` is `ℝ^S`, the
velocities supported on the input labels of `S`:

```lean
theorem collisionLocus_eq (hα : Function.Injective α) {r : ℕ} (h2 : 2 ≤ r) (hrn : r ≤ n) :
    collisionLocus α β r =
      ⋃ S ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).powersetCard (n - r),
        ((splitLocus α β ⊔ coordSubspace S : Submodule ℝ _) : Set _)
```

All four are unconditional, and none of them carries the paper's `2 ≤ n`.

---

## The assumption that was the one `sorry`

From `records/20260917_180012` to G6 of `records/20260922_013530` the package's single `sorry`
was Hanselka's Theorem 4.1 in its geometric form, and it is now the theorem

```lean
/-- **The Jacobian of a curve over an algebraically closed field of characteristic zero is
divisible** (Hanselka, Theorem 4.1, in its geometric form): for a function field `F` of one
variable over `k` algebraically closed of characteristic zero, every divisor class of degree
zero is `n` times a divisor class, for every `n ≠ 0`. -/
theorem FunctionField.isPicZeroDivisible (k F : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.IsFunctionField k F] :
    FunctionField.IsPicZeroDivisible k F
```

in [`ToMathlib/NumberTheory/FunctionField/Divisible.lean`](ToMathlib/NumberTheory/FunctionField/Divisible.lean).
Hanselka deduces it from the surjectivity of multiplication by `n` on the Jacobian of the
projective model; Mathlib has no Jacobians, no Picard group of a scheme and no symmetric powers,
and the proof here uses none of them. It is a dimension count on the curve `Proj ⨁ₘ L(mA)` and
its fibre powers, built in `ToMathlib/` from the places, divisors and Riemann–Roch theorem of a
function field of one variable: for `n ≥ 2` the incidence `nB + R ∼ A ∼ R + D` of tuples of
places is closed, by semicontinuity, and dominant, by a first-order rigidity at one good point,
so it projects onto every `ng`-tuple `D`; the book's chapters 22–24 give the proof. Everything else
in the Helton–Vinnikov chain was proved before it — Sylvester's law for trace forms, Bender's
lemma, Harder–Djoković, Newton–Puiseux over power and Laurent series, the classification of the
finite extensions of `K⸨X⸩`, Dedekind's different theorem applied at real points, the assembly,
and the passage from the Jacobian to the class group of an affine chart.

Everything *deduced* from a determinantal pencil is unconditional, because the deduction needs
only a **Hermitian** pencil, and the Hermitian Helton–Vinnikov theorem

```lean
theorem FiniteFree.heltonVinnikovHermitian {n : ℕ} {h : ℝ → ℝ → ℝ[X]}
    (hform : IsMonicTernaryForm n h) (hhyp : ∀ y t, RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧ RepresentsOver ℂ A B h
```

is **proved** ([`HeltonVinnikov/HermitianStatement.lean`](HeltonVinnikov/HermitianStatement.lean)):
for `k = ℂ` the involution of `B[i]` over `B` is nontrivial, so the codifferent is automatically
a Hermitian square and Theorem 4.1 is never needed. What is *not* available that way is the
**real symmetric** pencil, which is a strictly stronger statement and is what the paper's
eq. (9) asserts.

`#print axioms` therefore separated the conditional results from the unconditional ones exactly,
and the conditional side, which had shrunk to two declarations, is now empty:

| | |
|---|---|
| **Reached `sorryAx`** | `exists_symm_pencil` and its packaging `exists_represents_and_eigenbasis` — paper eq. (9), the assertion that a *real symmetric* pencil exists — until G6; now `[propext, Classical.choice, Quot.sound]`, like everything else |
| **Unconditional** | everything: `exists_symm_pencil` (Theorem 1.1's pencil); `defect_eq_offDiagEnergy`, `defect_nonneg`, `defect_eq_zero_iff` (Theorem 1.1); `sum_sq_jacobian_le`, `stam` (Corollary 3.2); `sum_sq_jacobian_eq_iff` (Corollary 1.3); `splitsIntoLines_curvePoly_iff` (Theorem 1.2); every inequality and equality case of chapter 8 (Theorem 1.5); the four `optimalDirection` theorems (Theorem 1.6 and chapter 11); and all of `Contraction/`, `Tangent/` and `Outlook/` |

Walsh's theorem (`RealRooted.conv`) and Fujie's atom theorem
(`exists_atom_of_two_le_rootMultiplicity_conv`) are proved outright as well.

How the last gap was closed is recorded in `records/20260922_013530` and in the previous
edition of the book (`papers/old/`, §15.1.3): what exactly was needed, the
three routes through the literature that were read and found to lead back to the Jacobian
(Frey 1979; Knebusch 1976; Gross–Harris 1981), the feasibility audit that judged the geometry a
different project, and the chain G0–G6 that built it anyway — with no Jacobian and no symmetric
power.

---

## Checking the proofs with Comparator

`#print axioms` is checked by the same elaborator that produced the proofs, so it is not much of
an independent witness. [`comparator/`](comparator/) therefore applies
[Comparator](https://github.com/leanprover/comparator), the Lean FRO's trustworthy judge for Lean
proofs, to the twenty-one theorems of `comparator.json`: Walsh's theorem, Fujie's atom theorem,
the Hermitian Helton–Vinnikov theorem, and every Lean declaration of the table
[Where the paper's main results live](#where-the-papers-main-results-live), under the name in its
last column.
[`Challenge.lean`](comparator/Challenge.lean) states them and leaves every proof `sorry`,
importing only Mathlib (as the [Palomar](https://github.com/PalomarRegistry/PalomarPolicy)
registry requires), with the definitions they mention copied verbatim from
[`FiniteFreeCurves/Vocabulary.lean`](FiniteFreeCurves/Vocabulary.lean);
[`Solution.lean`](comparator/Solution.lean) states the same theorems and proves each by one
application of the library, and Comparator then verifies that

1. every statement in the solution is character-for-character the challenge's, and every constant
   either mentions is the same declaration in both environments — the copied definitions
   included, term for term, which is why they are a copy of one library module (see
   `comparator/README.md`);
2. the whole proof-term closure uses no axiom outside the configuration's permitted list;
3. the Lean kernel accepts that closure, replayed from a text export by a separate, sandboxed
   process, which never reads an `.olean`.

Comparator is built into Lake since Lean 4.35.0; it needs only
[bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) for its sandbox, and on a system
without `/run/user` the wrapper `comparator/bwrap-compat.sh` (see `comparator/README.md`).

```bash
lake comparator              # the 21 headline results, comparator.json
lake comparator --paranoid   # and five more checkers, four of them independent kernels
```

`comparator.json` permits `propext`, `Quot.sound` and `Classical.choice` only, so its
success *is* the claim that none of these twenty-one statements rests on anything else. For
each headline result they are all the Lean statements the table gives: for Theorem 1.1, the
pencil (real symmetric as well as Hermitian), the identity and the splitting criterion; for
Theorem 1.2, the classification, the split locus and its dimension; for Corollary 1.3, the bound,
its attainment at the radial direction and the simplicity of the singular value `1`; for
Theorem 1.5, both halves and their agreement; for Theorem 1.6, the ordinary singularities with
their converse, the single fiber and the arrangement (16). What the library leaves out of a
result is recorded in the `alignment` of [`formalization.yaml`](formalization.yaml) — for
Theorem 1.6, that the subspaces of (16) are the components of `Σ_r`. Every other declaration
this README names — `FunctionField.isPicZeroDivisible`,
`defect_nonneg`, `jacobian_balance`, the modules of `Contraction/`, `Tangent/` and `Outlook/`,
and so on — is a result of the wider Lean development: `lake check` below replays it through the
kernel and lists its axioms, but no challenge states it, so nothing but a reader checks that its
statement says what it is described as saying.
Until G7 of `records/20260922_013530` the real symmetric form of eq. (9) had a configuration of
its own, `config-assumption.json`, permitting `sorryAx` as well, which pinned down how far the
assumption reached; G6 of that record proved the assumption and G7 deleted the configuration.

`lake check` covers the whole package instead of twenty-one theorems, with no challenge to compare
against: it builds the five libraries, exports them with everything they use, replays the export
through the kernel and lists the axioms it meets — `propext`, `Quot.sound` and
`Classical.choice`, nothing else (about twenty minutes; the `/run/user` wrapper of
`comparator/README.md` applies here too).

What this does **not** certify is the definitions: the challenge is phrased in the project's own
vocabulary, so `defect` and `curvePoly` are trusted input (readable in the challenge itself), and justifying them against the paper
is the book's job. `comparator/README.md` says exactly what is and is not covered.

---

## `formalization.yaml`

[`formalization.yaml`](formalization.yaml) reports on the project in the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) standard (v0.4). It
covers the sources formalized and how faithfully, the `sorry` count and axioms, the headline
results with their Comparator theorems, how the formalization was produced and reviewed, and a
map from every numbered statement of the paper to its Lean declarations. Everything in it that
the repository can confirm is checked:

```bash
python3 tools/check-formalization-yaml.py          # the schema, the counts, the names
python3 tools/check-formalization-yaml.py --lean   # also asks Lean where each declaration lives
                                                   # and which axioms it uses (after lake build)
```

The schema is vendored in `tools/formalization-yaml/`, so the check needs no network. The
project is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)).

---

## Building

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib pinned at `v4.36.0` in `lakefile.toml`.

```bash
lake exe cache get      # fetch Mathlib .oleans (only needed after a fresh clone)
lake build              # build every library
```

`lake build` prints no warning.

Single modules and single files:

```bash
lake build FiniteFreeCurves.Curve.Defect     # one module
lake env lean FiniteFreeCurves/Curve/Defect.lean   # typecheck one file
```

Note that `lake env lean` does **not** apply `lakefile.toml`'s `leanOptions`, so the Mathlib
style linters and `relaxedAutoImplicit = false` are not in force there; verify with `lake build`.

[Loogle](https://loogle.lean-lang.org/) is a workspace dependency, for searching Mathlib:

```bash
lake exe loogle 'Polynomial.roots'
lake exe loogle '⊢ Polynomial.natDegree (_ * _) = _'
```

The book:

```bash
cd papers && make        # builds main.pdf with LuaLaTeX + biber
```

`make` also runs guards that fail the build, because each catches an otherwise silent failure:
a quoted Lean excerpt that is no longer verbatim in the library, a file path that does not exist,
prose narrating the project's history instead of the mathematics, Unicode characters `listings`
cannot place, characters the mono font has no glyph for, and content that runs off the page.
After `lake build`, `make check-lean` also resolves every Lean name the book mentions and
compiles its Lean examples. `make old` builds the previous edition.

---

## Repository layout

```
FiniteFreeCurves.lean, FiniteFreeCurves/   the paper itself (Sections 2–8), 60 modules
ToMathlib.lean,        ToMathlib/          general lemmas destined for Mathlib, 163 modules
Walsh.lean,            Walsh/              Walsh's theorem: ⊞ₙ preserves real-rootedness (proved)
Fujie.lean,            Fujie/              Fujie's atom theorem (proved)
HeltonVinnikov.lean,   HeltonVinnikov/     the Helton–Vinnikov theorem, 19 modules
comparator/                                the Comparator challenge/solution check
comparator.json                            the Comparator config (21 headline results)
papers/                                    the book
records/                                   session records
tools/                                     the checker of formalization.yaml; the Comparator mismatch lister
formalization.yaml                         the project's self-report
```

The main library follows the paper's sections, one paper concept per file:

| Directory | Paper | Book | Content |
|---|---|---|---|
| `Polynomial/` | §2 | ch. 3 | `RealRooted`, `SimpleRooted`, root vectors, statistics, smooth roots |
| `Convolution/` | §2 | ch. 4 | `⊞[n]`, the coefficient formula, moments, multiplicities, the symbol |
| `Score/` | §2, §4 | ch. 7–9, 17 | score, Fisher information, entropy, Hermite polynomials, the root map `Ω` and its Jacobian, Gauss–Hermite quadrature |
| `Curve/` | §3 | ch. 10–12 | ternary forms, `curvePoly`, symmetric pencils, the defect, the split locus |
| `Equality/` | §4 | ch. 13 | the Hermite equality case, de Bruijn, entropy concavity, entropy power |
| `Contraction/` | §5 | ch. 14 | strict contraction of scores and of centered root distance |
| `Tangent/` | §6 | ch. 15 | the tangent convolution at a collision, branches, discriminant |
| `Geometry/` | §7 | ch. 16 | local equations, ordinary singularities, the arrangement, the real covering |
| `Outlook/` | §8, App. A–B | ch. 17 | the stability conjecture, the Hermite coupling spectrum, local convergence |

The definitions the headline statements mention (29, from `RealRooted` to `collisionLocus`) are made
together in `FiniteFreeCurves/Vocabulary.lean`, which the Comparator challenge copies verbatim, and
developed in the directories above.

**Three subprojects.** Walsh's theorem, Fujie's atom theorem and the Helton–Vinnikov theorem are
external results with substantial proofs, so each is its own Lean library with one named
interface statement (`Walsh/Statement.lean`, `Fujie/Statement.lean`,
`HeltonVinnikov/Statement.lean`) and its own chapters of the book. Exactly one module of the main library
imports each interface and restates it in the vocabulary the rest of the library uses, so
finishing a subproject changes nothing downstream.

**`ToMathlib/`.** A lemma that is about Mathlib's own objects and nothing else does not live in
this project's mathematics: it goes in `ToMathlib/`, in Mathlib's namespace, over the weakest
typeclass the proof supports, in a file mirroring Mathlib's own directory tree — so the path says
where it is to be upstreamed. It imports Mathlib and nothing else. Substantial pieces there
include Newton–Puiseux over power and Laurent series, Harder's theorem on unimodular symmetric
forms over `K[X]`, Sylvester's law of inertia for trace forms, and a quadratic Taylor remainder
for `C²` maps.

---

## The vocabulary

Mathlib's definition is used whenever one exists (so translation is `Polynomial.taylor`, dilation
is `Polynomial.scaleRoots`, the mean is `Finset.expect`, centering is `Fintype.balance`), and
hypotheses are kept minimal — Lean's `x/0 = 0` and the empty-`Finset` conventions usually make the
degenerate cases come out right on their own. Root vectors are bare `Fin n → ℝ`; roots are
Mathlib multisets; the Jacobian is an `fderiv`; ternary forms are families `ℝ → ℝ → ℝ[X]`.

| Notion | Lean | Defined in |
|---|---|---|
| `P_α = ∏ᵢ (X − αᵢ)` | `rootPoly α` | `Polynomial/RootVector.lean` |
| increasing roots of `p` | `sortedRoots n p` | `Polynomial/RootVector.lean` |
| `p` splits over `ℝ` / has simple real roots | `RealRooted p` / `SimpleRooted p` | `Polynomial/RealRooted.lean` |
| finite free convolution `p ⊞ₙ q` | `p ⊞[n] q`, i.e. `conv n p q` | `Convolution/Def.lean` |
| score `s(α)ᵢ = ∑_{j≠i} (αᵢ−αⱼ)⁻¹` | `score α` | `Score/Def.lean` |
| `Φₙ`, `1/Φₙ`, `χₙ`, `𝒩ₙ` | `fisherInfo`, `invFisher`, `entropy`, `entropyPower` | `Score/Information.lean` |
| Hermite `H_{n,τ}`, heat operator | `heatPoly n τ`, `heatOp n σ` | `Score/Hermite.lean` |
| root map `Ω(α,β)`, Jacobian `DΩ` | `rootMap α β`, `jacobian α β` | `Score/RootMap.lean` |
| separately centered space `𝒱` | `separatelyCentered n` | `Score/Transport.lean` |
| `h_w(·, y, t)` | `curvePoly α β u v y t` | `Curve/Form.lean` |
| `h = det(xI − yA − tB)` | `Represents A B h` | `Curve/TernaryForm.lean` |
| `h` is a product of `n` real lines | `SplitsIntoLines n h` | `Curve/TernaryForm.lean` |
| the defect and the split locus | `defect`, `splitLocus` | `Curve/Defect.lean`, `Curve/Split.lean` |

---

## Conventions

* **`lia`, never `omega`**, for `ℕ`/`ℤ` side goals — a narrow tactic documents the step as *only*
  arithmetic and fails loudly if a later edit changes the goal's character. `grind` is reached for
  only when a solver `lia` lacks is needed, with a comment saying which.
* Mathlib's style linters run on this project (`weak.linter.mathlibStandardSet = true`), and
  `relaxedAutoImplicit = false`. Linter warnings are treated as errors.
* Every `theorem`/`def` corresponding to a numbered statement of the paper carries a docstring
  naming it (`/-- Paper Lemma 3.4: common collapse time. -/`). That docstring is what ties the
  Lean code, the book and the records together.
* There is no test suite. A file compiling with no `sorry` warning is the test; `#check`/`example`
  blocks are used while developing and removed before finishing.
* `sorry` is allowed only as an explicit, documented stub for a planned milestone, and every open
  one is listed in the session record.

## Reading further

* The book's Chapter 1 has the dependency graph of its chapters; Appendix A maps every numbered
  paper statement to a Lean name, Appendix B lists every formalization note and correction to
  the literature, and Appendix C lists every module.
* `records/` is the first place to look for a Mathlib name already confirmed or found missing;
  `CLAUDE.md` collects the pitfalls found at this Mathlib version.
