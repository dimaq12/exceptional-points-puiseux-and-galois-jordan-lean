# Exceptional points versus diabolic coalescences: adjugate transversality, regular Puiseux polygons, discriminant ambiguity and Galois invariance of Jordan type over quadratic fields

This repository holds a Lean 4 formalization (Lean v4.36.0, Mathlib v4.36.0) and a paper by Dmitry Serikov. The paper is `paper/exceptional_points_puiseux_and_galois_jordan.pdf`.

The library has 204 public declarations in four modules. `AxiomAudit.lean` prints the axioms of each one, and every declaration depends at most on `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, no `native_decide` and no extra axioms.

Throughout, `A(μ) = A₀ + μ A₁` is an affine matrix pencil over a field, `P(λ, μ) = det(λI − A(μ))`, `ν_k = dim ker (A − λ)^k`, and the algebraic multiplicity is `ν_n` (the dimension of the generalized kernel).

## Main results

### 1. Adjugate transversality and Puiseux polygons (`KeldyshTransversalityAndPuiseuxSplitting`)

- **Jacobi.** `∂_μ P(λ, μ) = −tr(adj(λI − A(μ)) A₁)` (`dmuP_eq_neg_trace`).
- **Diabolic signature.** If `dim ker(λI − A(μ)) ≥ 2`, then `adj(λI − A(μ)) = 0` and `∂_μ P = 0` for every `A₁` (`adjugate_eq_zero_of_two_le`, `dmuP_eq_zero_of_two_le`).
- **Keldysh–Lidskii transversality.** If the kernel is one-dimensional with right and left null vectors `v`, `w`, then `adj = c·v wᵀ` with `c ≠ 0`, and `∂_μ P ≠ 0 ↔ wᵀ A₁ v ≠ 0` (`adjugate_eq_smul_vecMulVec`, `dmuP_ne_zero_iff`).
- **Regular Puiseux polygon.** `det(λI − J_q(λ*) − ε E_{q1}) = (λ − λ*)^q − ε`. For `ε = r e^{iθ}` the roots are exactly `λ* + r^{1/q} e^{iθ/q} ζ_q^k`, `k < q`. They are pairwise distinct, lie at distance `r^{1/q}` from `λ*`, and have centroid `λ*` (`charpoly_jordanCorner`, `eigen_jordanCorner_iff`, `puiseuxRoot_injOn`, `sum_puiseuxRoot`).
- **Sensitivity.** `|λ_k − λ*|/|ε| = |ε|^{1/q−1} → ∞` for `q ≥ 2` (`tendsto_sensitivity`). Under a semisimple perturbation `c·v + D v = λ̃ v`, the shift is `|λ̃ − c| ≤ ‖D‖` (`norm_eigen_sub_le`).

### 2. Kernel ladders and discriminant ambiguity (`DiscriminantAmbiguityAndWeyrNilpotentClassifier`)

- **Kernel ladder.**
  - `ν_k` is monotone and stabilises at its first repetition.
  - The Weyr increments are nonincreasing.
  - `ν₁ = 1` forces `ν_k = k` up to the algebraic multiplicity (`ep_classify`).
  - `ν₁ = ν₂` forces semisimplicity (`algMult_eq_of_nu_one_eq_nu_two`).
- **Block sums.** For block-diagonal matrices the ladders add (`nu_fromBlocks`).
- **Discriminant lemma.** `disc((X − a)g) = g(a)² disc g` for monic `g` (`discr_X_sub_C_mul`).
- **Discriminant ambiguity.** A rational `4 × 4` pencil has discriminant `108 μ²(μ−1)(μ−2)²(μ²−13μ+32)²`. It has a double root at `μ = 0` and another at `μ = 2`.
  - At `μ = 0`, `λ = 0` there is an `EP₃`: the ladder is `(1, 2, 3)` and `∂_μ P = −8`.
  - At `μ = 2`, `λ = −2` there is a `DP₂`: the ladder is `(2, 2)` and `∂_μ P = 0` (`discriminant_ambiguity`).

### 3. Galois invariance (`GaloisJordanInvarianceOverQuadraticFields`)

- **Galois invariance.** For a polynomial family with coefficients in `F` and an `F`-automorphism `σ` of `K`, `ν_k(A(σμ), σλ) = ν_k(A(μ), λ)` for all `k` (`nu_evalFam_conj`, `nu_pencilK_conj`).
- **Rigidity.** If `A₀ + μA₁ = λI` with `μ ∉ F`, then `A₀` and `A₁` are scalar, in every dimension (`scalar_of_pencilK_eq_smul`). In particular there is no isolated irrational `DP₂` for `2 × 2` pencils (`no_isolated_irrational_dp2`).
- **Quadratic certificates.** The pencil `B(μ) = C(μ) ⊕ D(μ)` over `ℚ` has:
  - no coalescence at rational parameters (`algMult_le_one_rational`);
  - `EP₂` at `1 ± √2` (`ep2_sqrt2`, `ep2_sqrt2_conj`);
  - `DP₂` at `(−5 ± √5)/4` (`dp2_sqrt5`, `dp2_sqrt5_conj`).

  Each conjugate point is obtained by Galois transfer.

### 4. Deflation, sign variations, positivity (`OrthogonalSchurDeflationAndPrimitiveSturm`)

- **Eigenvector conditioning.** For `J₂(0) + εE₂₁` the unit-column eigenvector matrix has `‖V‖_F‖V⁻¹‖_F = (1+ε)/√ε → ∞` (`frob_mul_frob`, `tendsto_frob_mul_frob`).
- **Orthonormal block reduction.** If `Q*Q = I` and the range of `Q` is invariant under `A`, then `(Q*(A−λ)Q)^k = Q*(A−λ)^kQ`, `Q*AQ = λI + N`, and `N^q = 0` when `(A−λ)^q` vanishes on the range. Moreover `‖Q‖ ≤ 1` (`orthonormal_block_reduction`, `opNorm_le_one_of_adjoint_comp`).
- **Sign variations.** They are invariant under positive rescaling of entries and under a global sign change (`signVariations_zipWith_mul`, `signVariations_map_neg`).
- **Positivity family.** If `B > 0` on a set, the gains `k` with `B + kA > 0` form a convex initial segment of `[0, ∞)`, which justifies exact bisection (`isShield_convex`, `isShield_of_le`).

## Numerical stand

`scripts/verify_exceptional_points_galois.py` (seed 20261228) writes `scripts/exceptional_points_galois_verification.json`. It contains five check groups C1–C5 and the flag `all_ok`. It uses exact rational arithmetic, exact arithmetic in `ℚ(√d)`, and NumPy/SciPy for the floating-point parts. The output is byte-reproducible.

The checks:
- **C1. Floating-point splitting.** `numpy.linalg.eigvals` splits conjugated Jordan blocks by the following radii:

  | type | radius |
  |------|--------|
  | `EP₂` | `3.9·10⁻⁸` |
  | `EP₃` | `7.1·10⁻⁶` |
  | `EP₄` | `6.1·10⁻⁵` |
  | `DP₂` | `1.6·10⁻¹⁵` |

- **C2. The hidden rational pencil.**
  - The exact discriminant equals the closed form.
  - Yun factorisation gives the simple factor `μ−1` and the double factor `μ(μ−2)(μ²−13μ+32)`.
  - Primitive Sturm isolation reaches width `< 10⁻¹⁰⁰`.
  - The exact kernel ladders classify `μ = 0` as `EP₃`, `μ = 1` as `EP₂`, `μ = 2` as `DP₂`, and `(13 ± √41)/2` as `DP₂`.
- **C3. Exact classification over `ℚ(√2)` and `ℚ(√5)`.**
  - The discriminant is `20(μ²−2μ−1)(4μ²+10μ+5)²`.
  - It has no rational root.
  - The four coalescence points are classified exactly, and conjugates agree.
- **C4. Conditioning.**
  - `κ₂(V_ε)` grows from `10` to `10⁷` as `ε` goes from `10⁻²` to `10⁻¹⁴`.
  - `κ₂(Q)` equals `1` to machine precision.
- **C5. Coefficient growth and exact bisection.**
  - On `W₂₀`, the naive pseudo-remainder Sturm sequence reaches `1.2·10⁸` bits.
  - With content removed it stays within 70 bits.
  - In a near-degenerate eighth-degree positivity test, exact bisection finds `k* = 6.0·10⁻²²`, while a 50000-point grid overestimates it by a factor `3.6·10⁹`.

## Building

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
python3 scripts/declaration_inventory.py
python3 scripts/render_paper_inventory.py
```

## License

Apache 2.0.
