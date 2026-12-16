---
paths:
  - "FiniteFreeCurves/**"
  - "FiniteFreeCurves.lean"
  - "Walsh/**"
  - "Walsh.lean"
  - "Fujie/**"
  - "Fujie.lean"
  - "papers/**"
---
# What is proved where: Walsh, Fujie, the paper's §§2–8, Appendices A–B

All done. **The whole library is unconditional** since G6 of `records/20260922_013530`:
`#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. Per chapter: modules,
routes that differ from the paper or the book's plan, hypotheses dropped or kept, what is
deliberately not formalized, and review findings **declined on the record** (do not re-raise them
without new evidence). `Convolution/` is in `.claude/mathematics.md`; Helton–Vinnikov in
`.claude/rules/helton-vinnikov/`. Chapter numbers are the current book's; "the book" in the notes
below is the previous edition (`papers/old/`), whose plans they record.

**Where the definitions are.** The 29 definitions the headline statements mention (`RealRooted`,
`SimpleRooted`, `rootPoly`, `sortedRoots`, `convWeight`, `conv`, `score`, `fisherInfo`, `invFisher`,
`gapDisc`, `entropyPower`, `heatOp`, `heatPoly`, `rootMap`, `jacobian`, `separatelyCentered`,
`IsMonicTernaryForm`, `SplitsIntoLines`, `Represents`, `RepresentsOver`, `curvePoly`,
`offDiagEnergy`, `defect`, `splitLocus`, `IsHermiteRoots`, `IsLocalEquation`, `coordFun`,
`coordSubspace`, `collisionLocus`) are *made* in `FiniteFreeCurves/Vocabulary.lean`, copied verbatim
into the Comparator challenge (`.claude/comparator.md`); the notes below name each in the module
that *develops* it.

## Walsh (`Walsh/`, book ch. 5; `records/20260914_055709`)
`FiniteFree.RealRooted.conv (hp : RealRooted p) (hq : RealRooted q) (hpn : p.natDegree = n)
(hqn : q.natDegree = n) : RealRooted (p ⊞[n] q)` — no `Monic` (the book had it). Laguerre for
half-planes (`Laguerre.lean`), polarization `pair n g P` and Grace–Walsh–Szegő for open
half-planes (`Polarization.lean`), the coincidence theorem (`Coincidence.lean`); no permutation
formula, no `MvPolynomial`. `Walsh/Easy.lean` postponed by the user. The consumer
`Convolution/RealRooted.lean` derives from `RealRooted.conv`, not `Walsh.realRooted_rootPoly_conv`.

## Fujie (`Fujie/`, book ch. 6; `records/20260914_150828`)
(ii) `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv` (`hc : 2 ≤ (p ⊞[n] q).rootMultiplicity c`
⊢ `∃ a b, a + b = c ∧ p.IsRoot a ∧ q.IsRoot b ∧ p.rootMultiplicity a + q.rootMultiplicity b =
n + (p ⊞[n] q).rootMultiplicity c`), no `Monic`. (i) `rootMultiplicity_conv_add` is in the main
library (`Convolution/Multiplicity.lean`), from the coefficient formula, not via Theorem 6.1.
(ii) follows Fujie (arXiv 2505.15575, App. A) with Laguerre's inequality `FF'' ≤ F'²`
(`Laguerre.lean`) instead of continuity of roots: induction on `n`, multiplicity ≥ 3 by
`derivative_conv`, exactly 2 by descent on the number of distinct roots of `p` (`Pencil.lean`,
`Descent.lean`, `DoubleRoot.lean`; Lemma A.1 is `Span.lean`, via `Lagrange.interpolate`).
`Fujie/Easy.lean` postponed. Consumer `Convolution/Atoms.lean`: `SimpleRooted.conv_of_left/right`,
`exists_collision_blocks_of_not_nodup`.

## `Score/` (book ch. 7–9)
`Def.lean` (score, radial pairing), `Information.lean` (`fisherInfo`, `invFisher`, `gapDisc`,
`entropy`, `entropyPower`; ordered-pair sums `∑ i, ∑ j ∈ univ.erase i`), `Hermite.lean` (`heatOp`,
`heatPoly`, uniqueness for the Hermite equation, `conv_heatPoly`, `scaleRoots_heatPoly`; any
`[Field K] [CharZero K]`), `HermiteRoots.lean` (over `ℝ`), `RootMap.lean` (`rootMap`, `jacobian :=
fderiv …`, swap and permutation covariance), `Transport.lean` (`heatFlow`,
`hasDerivAt_heatFlow(_of_simpleRooted)`, `heatFlow_heatFlow`, `simpleRooted_heatOp_rootPoly`,
`separatelyCentered`, `jacobian_score`). Smooth roots: `Polynomial/SmoothRoots.lean`.

## `Curve/` forms and pencils (book ch. 10)
`TernaryForm.lean`: `IsMonicTernaryForm`, `HyperbolicFamily`, `SplitsIntoLines n h` (moved down
from the planned `Defect.lean`), `Represents A B h := ∀ y t, (y • A + t • B).charpoly = h y t`
(also the Helton–Vinnikov conclusion); the layer `HeltonVinnikov/` imports, no convolution
theory (only `Vocabulary.lean`'s definitions, `conv` among them).
`Form.lean`: `curvePoly α β u v y t := rootPoly (y • α + t • u) ⊞[n] rootPoly (y • β + t • v)`,
`curvePoly_smul` (every `c`, via `scaleRoots`), `isMonicTernaryForm_curvePoly`,
`hyperbolicFamily_curvePoly`, `curve` in `Projectivization ℝ (Fin 3 → ℝ)` tested on `P.rep`.
`Pencil.lean`: `hyperbolicFamily_of_represents`, the velocity theorem
`hasDerivAt_sortedRoots_charpoly_add_smul` (orthonormal `U` diagonalising `A`, `StrictMono γ`, no
symmetry hypotheses; `StrictMono` is an extra assumption, since the ordered diagonalisation
`Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` gives only `Monotone`),
`sum_sq_sortedRoots_charpoly`, `offDiagEnergy`. Since H6 `Pencil.lean` and `Defect.lean` are
Hermitian over `RCLike`, the real statements kept as the case `𝕜 = ℝ`.

## `Curve/Defect.lean`, `Curve/Stam.lean` (book ch. 11; `records/20260919_091713`)
`Defect.lean` (Thm. 1.1, Ex. 3.1) is the one module of `FiniteFreeCurves/` importing
`HeltonVinnikov.Statement` (and `HermitianStatement`): `exists_symm_pencil`,
`exists_represents_and_eigenbasis` (eq. (9)); the identity needs only a Hermitian pencil. No
hypothesis on `n` (`n ≤ 1`: defect `0`, `invFisher = 4/0 = 0`); `defect_eq_offDiagEnergy` does not
assume `A.IsSymm` (`Matrix.isSymm_of_transpose_mul_mul_eq_diagonal`). Shorter routes: eq. (31)'s
`t²`-coefficient as the second difference `f(1) + f(-1) - 2f(0)`; "split ⟹ defect 0" by
`represents_diagonal_of_splitsIntoLines` (with `Monotone γ`) and `U = 1`, no ε-argument.
`splitsIntoLines_iff_isProductOfLinearForms` matches the paper's unnormalised conclusion. Ex. 3.1
is two named theorems, `curvePoly_quadratic`, `represents_quadratic`.

## `Curve/` split classification (book ch. 12; `records/20260919_154912`)
`Collision.lean` (Lemma 3.3 `collision_param_unique`, `collision_time_unique`), `Rigidity.lean`
(Lemma 3.4 `exists_common_collapse`, `variance_velocity_add`), `Split.lean` (`splitLocus`, eq. (46)
`curvePoly_smul_one_add_smul_balance`, Thm. 1.2 `splitsIntoLines_curvePoly_iff`,
`finrank_splitLocus`), `SingularDirection.lean` (Cor. 1.3 `sum_sq_jacobian_eq_iff`,
`jacobian_balance`, `splitLocus_inf_separatelyCentered`). Only `finrank_splitLocus` needs `2 ≤ n`.
Dropped: `(y,t) ≠ 0` (Lemma 3.3), `hγ` (Lemma 3.4), `hβ` (`finrank_splitLocus`). Eq. (42), the
shear, is not formalized; the paper's use of Thm. 1.1 is replaced by `variance_velocity_add`.
Lemma 3.4 and below are in convolution vocabulary (via `curvePoly_one`).

## `Equality/` (book ch. 13; `records/20260921_003521`)
`Hermite.lean`: `IsHermiteRoots α τ := ∃ m, rootPoly α = taylor m (heatPoly n τ)` with
`isHermiteRoots_iff_exists`, `score_eq_smul` and converse, `isHermiteRoots_smul_iff`,
`isHermiteRoots_rootMap`, `isHermiteRoots_heatFlow`, `IsHermiteRoots.of_heatFlow`.
`WeightedScore.lean` (Prop. 4.1), `Stam.lean` (`stam_eq_iff`), `WeightedFisher.lean` (Cor. 4.2),
`DeBruijn.lean` (eq. (55) in heat time `σ`), `EntropyConcavity.lean` (Thm. 4.3),
`EntropyPower.lean` (Thm. 4.4; Thm. 1.5 as `invFisher_eq_iff_entropyPower_eq`). The paper's `λ,
1-λ` are `a, b` with `a + b = 1`. **Thm. 4.3 goes along the heat flow, not the book's `√t`
interpolation**: with `t = 1/(1+(n-1)σ)` (heat time `σ`; `1/(1+σ)` in the paper's de Bruijn time) the `log √t` cancel, `G σ = χ[L_σ ρ] - aχ[L_σ α] - bχ[L_σ β]`
on `[0,∞)`, `G σ → 0` because `Ω(0,ȟ) = ȟ` is simple; the equality case needs no limit `t ↑ 1`
(`G ≡ 0` ⟹ `G' = 0`, heat operator invertible). `entropy_concave` has no hypothesis on `n`;
`entropyPower_add_le` needs `2 ≤ n`.

## `Contraction/` (book ch. 14; `records/20260921_020638`)
`Frozen.lean` (`pencilConst`, `pencilSlope`, eqs. (65)–(66), Wronskian positivity), `Jacobian.lean`
(Thm. 5.1: `jacobianLeft`, `jacobianLeft_eq_div`, `_pos`, `_mem_doublyStochastic`), `Score.lean`
(Thm. 5.2, `sum_abs_score_rootMap_rpow_eq_iff`), `Transport.lean` (Thm. 5.3, `centeredDist`,
`centeredDist_rootMap_lt_iff`), `Mixing.lean` (Ex. 5.4, eq. (69)). Nothing imports `Curve/`. **The
planned Hermite–Kakeya–Obreschkoff milestone was dropped**: `W = wronskian b_j a_j` is monic,
rootless, so `W > 0` (`zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`) and `E_ij =
W(γ_i)/r'(γ_i)²`. `b.roots.Nodup` is needed (`a = X³ - X`, `b = X²`). Thm. 5.3 pairs the path
with `e = Ω(α̃°,β) - Ω(α°,β)` and uses `strictMonoOn_of_deriv_pos` (no mean-value bound in the
sup norm, no compactness). No hypothesis on `n` (`Fintype.two_le_card_of_not_const`); Thm. 5.1
needs only `Injective α`. The book's `score_rootMap_const` is **false** for unsorted `α`
(`exists_perm_score_rootMap_const`).

## `Tangent/`, `Convolution/Smooth.lean` (book ch. 15; `records/20260921_033602`)
`Convolution.lean` (eqs. (70)–(72): `block`, `tangentPoly`, `tangentConst`, `outerPoly`,
`rescaledPoly`, `eval_conv_eq`, `isRoot_conv_iff`), `Simplicity.lean` (Lemma 6.2), `Branches.lean`
(`IsBranchData`, `exists_isBranchData(_of_simpleRooted)`), `Discriminant.lean` (Prop. 6.3),
`Information.lean` (Cor. 6.4), `Example.lean` (Ex. 6.5). No `curvePolyAffine`. **Thm. 6.1 is not
the paper's double counting**: `conv_eq_smul_normIterDeriv_conv` (`Convolution/Derivative.lean`)
and `comp_C_mul_X_conv` (`Convolution/Covariance.lean`); no permutations, `MvPolynomial` or
rederivation of Fujie (i). Lemma 6.2 needs no discriminant, only one simple fiber. Branches are
continued one root at a time (`rescaledPoly` drops degree at `ε = 0`), by
`ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`. `IsBranchData` carries no `z i`
(Hadamard's lemma). The atom pair is a function of the root value (the paper's uniqueness argument
is unused; indices matched by rank, `sortedRoots_mk_eq`). No `CollisionData`: `collisionPairs`,
`collisionConst`, `collisionScore`, `collisionFisher`; statements are `Tendsto … (𝓝[≠] 0)`, and
`Even (collisionPairs γ)` gives both `|ε|^M` and `ε^M`. Eq. (80)'s cluster form is not stated.

## `Geometry/` (book ch. 16; `records/20260921_043053`)
`LocalEquation.lean` (develops `IsLocalEquation h x₀ y₀ G`: `homogeneousComponent_eq_of_tendsto`,
`coeff_taylor`), `Singularities.lean` (Thm. 7.1), `Arrangement.lean` (Thm. 7.2, Ex. 7.3),
`Covering.lean` (§7.2), `Discriminant.lean` (Cor. 7.7's core), `EntropyCriterion.lean` (eqs.
(93)–(97), Cor. 7.8). All of it is chapter 10 through `curvePoly_sub_smul` (chart `t = 1`); the
simple fiber comes from Lemma 3.3. Mathlib's `Composition` replaces the planned `Composition'`.
Thm. 7.4 is restated as its local facts `sortedRoots_curvePoly_neg` and
`IsBranchData.eventually_lt_iff_pos/_neg` (continuation along a path through a singular fiber is
a covering-space argument not available). Cor. 7.6 gives the rotation and its order, not the
cycle count (`monodromy_twoBlocks`, `orderOf_monodromy_twoBlocks`). `ϑ` is a supremum over nonzero
parameters of `collisionRate`, attained (`collisionPairs_sortedRoots_scaleRoots`). Cor. 7.7's core
is for root vectors (`collisionPairs_eq_iff`), no `3 ≤ n`. Dropped: `hβ` from `collisionLocus_eq`
and eqs. (95)–(97), `3 ≤ n` from (95)–(97). Kept: `StrictMono b` in Cor. 7.5, load-bearing through
`sortedRoots n (curvePoly α β u v (-1) 1) = b ∘ c.index`. Not formalized: the global layer of Thm.
7.4, Thm. 7.2's subspaces as components, the zero count of `Disc_x h_w`, the rationality half of
Cor. 7.7. **Declined**: unifying `eventually_lt_iff_pos`/`_neg` (measured, not shorter); factoring
the skeleton of `scaleRoots_conv` and `comp_C_mul_X_conv` (chapter-3 module, the owner's call).

## `Outlook/`, paper Appendices A and B (book ch. 17; `records/20260921_070719`)
**`Stability.lean`**: Conj. 8.1 (`IsStabilityConstant n c`, `StabilityConjecture n`), eq. (102).
The book's `Metric.infDist` was wrong (the bare product has the sup metric; root vectors are bare
`Fin n → ℝ` by design): `sqDistSplitLocus`, `sqDistSplitLocus_eq` (no hypothesis). Needs the third
central moment adding (`sum_cube_sortedRoots_conv`, `Convolution/Moments.lean`; the fourth does
not), its polarizations (`sum_pow_mul_balance_jacobian`, `Score/RootMap.lean`) and `Fin 3`
identities (`ToMathlib/Algebra/BigOperators/Fin.lean`). `c₃ = 1/2` is optimal
(`isGreatest_isStabilityConstant_three`) via `sum_sq_jacobian_three`, `R(R³-6T²)‖Jw‖² =
6(RP-TS)² + S²(R³-6T²)`, at `α = β = (-1,0,1)`, `u = v = (1,-2,1)`; `6T² < R³` by
`Fin.cube_sub_six_sq_of_sum_eq_zero`. **Declined**: the five `![…] 2 = … := rfl` workarounds of
`Contraction/Mixing.lean`; binding example literals with `set` (example files keep literals inline
for `norm_num`).
**Appendix A** (`Coupling.lean`, `Score/Quadrature.lean`): `hermiteCoupling`, `hermiteMode`. Two
independent halves: `hermiteCoupling_hermiteMode` (`H + t∂ᵐH` is monic of degree `n` for every
`t`; `⊞ H_σ` is the heat operator) and `pow_smul_hermiteMode` (`iterate_derivative_heatPoly`);
eigenvalue `√(τ/(τ+σ)) ^ (m-1)`, no `rpow`. Orthogonality by **algebraic Gauss–Hermite
quadrature**, no measure: `gaussExpect τ p = (heatOp _ (-τ) p).eval 0`, orthogonality by induction
on `a`, Christoffel–Darboux by induction on `n`, hand-made Lagrange (`eq_zero_of_natDegree_lt_card_of_eval_eq_zero`). Spectrum stated elementarily
(`∃ u ≠ 0, E u = μ • u ↔ ∃ k : Fin n, μ = √(τ/(τ+σ))^k`);
contraction `sum_sq_hermiteCoupling_le_pow`. Not formalized: eqs. (113)–(114) (`Matrix.exp`),
Example A.2 (checked numerically); Appendix C unscheduled.
**Appendix B** (`Convergence.lean`): `IsNormalizedRoots` (a structure, not a manifold),
`selfConvMap r := 2^{-1/2} • rootMap r r`. Prop. B.1 from `jacobian_diag` and Appendix A (eq. (121)
as `IsGreatest`, attained at the third mode, `n ≥ 3`). Thm. B.2 and Cor. B.3 from one inequality,
eq. (125) (quadratic Taylor plus the constraint `2⟨h,d⟩ + ‖d‖² = 0`), iterated by
`iterate_selfConvMap_of_forall`. `euclidNorm` (`Polynomial/Statistics.lean`) with
`norm_le_euclidNorm`, `euclidNorm_le_sqrt_card_mul_norm`. Not formalized: eqs. (118)–(119).
