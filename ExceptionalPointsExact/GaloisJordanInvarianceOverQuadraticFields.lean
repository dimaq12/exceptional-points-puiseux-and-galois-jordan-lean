import ExceptionalPointsExact.DiscriminantAmbiguityAndWeyrNilpotentClassifier

/-!
# Galois invariance of Jordan type over quadratic fields

For a matrix family with coefficients in a base field `F` and an `F`-automorphism `σ` of an
extension `K`, the nullity sequences at `(μ, λ)` and `(σ μ, σ λ)` coincide. Conjugate
parameter values therefore carry the same Weyr–Jordan type.

A `2 × 2` affine pencil over `F` that is scalar at a parameter outside `F` is scalar
everywhere, so isolated semisimple double eigenvalues at irrational parameters need
dimension at least three.

An explicit rational `4 × 4` pencil has no coalescence at any rational parameter,
an exceptional point of order two at `μ = 1 ± √2`, and a semisimple double eigenvalue
at `μ = (-5 ± √5)/4`, certified over `ℚ(√2)` and `ℚ(√5)`.
-/

open Polynomial Matrix Module QuadraticAlgebra

namespace ExceptionalPointsExact.GaloisJordanInvarianceOverQuadraticFields

open ExceptionalPointsExact.DiscriminantAmbiguityAndWeyrNilpotentClassifier

section Galois

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : Type*} [Fintype n] [DecidableEq n]

theorem map_mulVec_comp (σ : K ≃ₐ[F] K) (B : Matrix n n K) (v : n → K) :
    B.map σ *ᵥ (σ ∘ v) = σ ∘ (B *ᵥ v) := by
  ext i; simp [mulVec, dotProduct, map_sum, map_mul]

theorem mulVec_map_eq_zero (σ : K ≃ₐ[F] K) (B : Matrix n n K) {v : n → K} (hv : B *ᵥ v = 0) :
    B.map σ *ᵥ (σ ∘ v) = 0 := by
  rw [map_mulVec_comp, hv]; funext i; simp

/-- Applying a field automorphism entrywise preserves kernel dimension. -/
theorem finrank_ker_map (σ : K ≃ₐ[F] K) (B : Matrix n n K) :
    finrank K (LinearMap.ker (B.map σ).mulVecLin) = finrank K (LinearMap.ker B.mulVecLin) := by
  have hBB : (B.map σ).map σ.symm = B := by ext; simp
  let j : LinearMap.ker B.mulVecLin ≃+ LinearMap.ker (B.map σ).mulVecLin :=
    { toFun := fun v => ⟨σ ∘ (v : n → K), mulVec_map_eq_zero σ B v.2⟩
      invFun := fun w => ⟨σ.symm ∘ (w : n → K), by
        have := mulVec_map_eq_zero σ.symm (B.map σ) (v := (w : n → K)) w.2
        rwa [hBB] at this⟩
      left_inv := fun v => by apply Subtype.ext; funext i; simp
      right_inv := fun w => by apply Subtype.ext; funext i; simp
      map_add' := fun v w => by apply Subtype.ext; funext i; simp }
  have h := rank_eq_of_equiv_equiv (σ : K → K) j σ.bijective (fun r v => by
    apply Subtype.ext; funext i
    show σ (r * (v : n → K) i) = σ r * σ ((v : n → K) i)
    exact map_mul σ _ _)
  simp only [Module.finrank]
  rw [h]

theorem map_sub_smul_one (σ : K ≃ₐ[F] K) (M : Matrix n n K) (lam : K) :
    (M - lam • (1 : Matrix n n K)).map σ = M.map σ - σ lam • 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem map_pow' (σ : K ≃ₐ[F] K) (A : Matrix n n K) (k : ℕ) : (A ^ k).map σ = (A.map σ) ^ k := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ k ih => rw [pow_succ, Matrix.map_mul, ih, pow_succ]

/-- **Galois invariance of the nullity sequence.** -/
theorem nu_map (σ : K ≃ₐ[F] K) (M : Matrix n n K) (lam : K) (k : ℕ) :
    nu (M.map σ) (σ lam) k = nu M lam k := by
  rw [nu, nu, ← map_sub_smul_one, ← map_pow', finrank_ker_map]

theorem algMult_map (σ : K ≃ₐ[F] K) (M : Matrix n n K) (lam : K) :
    algMult (M.map σ) (σ lam) = algMult M lam := nu_map σ M lam _

/-- A polynomial matrix family `μ ↦ Σ_{j ≤ d} μ^j A_j` with coefficients in `F`. -/
noncomputable def evalFam (A : ℕ → Matrix n n F) (d : ℕ) (mu : K) : Matrix n n K :=
  ∑ j ∈ Finset.range (d + 1), mu ^ j • (A j).map (algebraMap F K)

theorem evalFam_map (σ : K ≃ₐ[F] K) (A : ℕ → Matrix n n F) (d : ℕ) (mu : K) :
    (evalFam A d mu).map σ = evalFam A d (σ mu) := by
  ext i j
  simp [evalFam, Matrix.sum_apply, map_sum, map_mul, map_pow, AlgEquiv.commutes]

/-- **Theorem 3.1.** `ν_k(A(σ μ), σ λ) = ν_k(A(μ), λ)` for every `F`-automorphism `σ`. -/
theorem nu_evalFam_conj (σ : K ≃ₐ[F] K) (A : ℕ → Matrix n n F) (d : ℕ) (mu lam : K) (k : ℕ) :
    nu (evalFam A d (σ mu)) (σ lam) k = nu (evalFam A d mu) lam k := by
  rw [← evalFam_map, nu_map]

/-- The affine pencil `A₀ + μ A₁` with coefficients in `F`, evaluated in `K`. -/
noncomputable def pencilK (A₀ A₁ : Matrix n n F) (mu : K) : Matrix n n K :=
  A₀.map (algebraMap F K) + mu • A₁.map (algebraMap F K)

theorem pencilK_map (σ : K ≃ₐ[F] K) (A₀ A₁ : Matrix n n F) (mu : K) :
    (pencilK A₀ A₁ mu).map σ = pencilK A₀ A₁ (σ mu) := by
  ext i j; simp [pencilK, AlgEquiv.commutes]

/-- **Conjugate pencil points share their Weyr–Jordan type.** -/
theorem nu_pencilK_conj (σ : K ≃ₐ[F] K) (A₀ A₁ : Matrix n n F) (mu lam : K) (k : ℕ) :
    nu (pencilK A₀ A₁ (σ mu)) (σ lam) k = nu (pencilK A₀ A₁ mu) lam k := by
  rw [← pencilK_map, nu_map]

theorem algMult_pencilK_conj (σ : K ≃ₐ[F] K) (A₀ A₁ : Matrix n n F) (mu lam : K) :
    algMult (pencilK A₀ A₁ (σ mu)) (σ lam) = algMult (pencilK A₀ A₁ mu) lam :=
  nu_pencilK_conj σ A₀ A₁ mu lam _

end Galois

section Scalar

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a parameter outside `F`, `a + μ b = 0` with `a, b ∈ F` forces `a = b = 0`. -/
theorem eq_zero_of_add_mul_eq_zero {mu : K} (hmu : mu ∉ Set.range (algebraMap F K)) {a b : F}
    (h : algebraMap F K a + mu * algebraMap F K b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply hmu
    refine ⟨-a / b, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff ((_root_.map_ne_zero _).2 hb)]
    linear_combination -h
  subst hb
  simp at h
  exact ⟨h, rfl⟩

/-- **Scalar at an irrational parameter means scalar everywhere.** If `A₀ + μ A₁ = λ I`
with `μ ∉ F`, then `A₀` and `A₁` are scalar. -/
theorem scalar_of_pencilK_eq_smul (A₀ A₁ : Matrix n n F) {mu lam : K}
    (hmu : mu ∉ Set.range (algebraMap F K)) (h : pencilK A₀ A₁ mu = lam • 1) (i₀ : n) :
    A₀ = A₀ i₀ i₀ • 1 ∧ A₁ = A₁ i₀ i₀ • 1 := by
  have hent : ∀ i j, algebraMap F K (A₀ i j) + mu * algebraMap F K (A₁ i j) =
      if i = j then lam else 0 := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa [pencilK, Matrix.one_apply, smul_eq_mul, mul_ite] using this
  have hoff : ∀ i j, i ≠ j → A₀ i j = 0 ∧ A₁ i j = 0 := fun i j hij =>
    eq_zero_of_add_mul_eq_zero hmu (by rw [hent, if_neg hij])
  have hdiag : ∀ i, A₀ i i = A₀ i₀ i₀ ∧ A₁ i i = A₁ i₀ i₀ := by
    intro i
    have h1 := hent i i
    have h2 := hent i₀ i₀
    rw [if_pos rfl] at h1 h2
    have := eq_zero_of_add_mul_eq_zero (a := A₀ i i - A₀ i₀ i₀) (b := A₁ i i - A₁ i₀ i₀) hmu
      (by rw [map_sub, map_sub]; linear_combination h1 - h2)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  constructor
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [(hdiag i).1]
    · simp [Matrix.one_apply, hij, (hoff i j hij).1]
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [(hdiag i).2]
    · simp [Matrix.one_apply, hij, (hoff i j hij).2]

/-- A full kernel forces the zero matrix. -/
theorem eq_zero_of_finrank_ker_eq_card {L : Type*} [Field L] (A : Matrix n n L)
    (h : finrank L (LinearMap.ker A.mulVecLin) = Fintype.card n) : A = 0 := by
  have htop : LinearMap.ker A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fintype_fun_eq_card]
  ext i j
  have : A *ᵥ Pi.single j 1 = 0 := by
    have hm : (Pi.single j 1 : n → L) ∈ LinearMap.ker A.mulVecLin := by rw [htop]; trivial
    exact hm
  have := congrFun this i
  simpa [mulVec_single] using this

theorem eq_smul_of_nu_one_eq_card {L : Type*} [Field L] (M : Matrix n n L) (lam : L)
    (h : nu M lam 1 = Fintype.card n) : M = lam • 1 := by
  rw [nu, pow_one] at h
  exact sub_eq_zero.1 (eq_zero_of_finrank_ker_eq_card _ h)

/-- **No isolated irrational `DP₂` in dimension two.** If a `2 × 2` affine pencil over `F`
has a semisimple double eigenvalue at a parameter outside `F`, then `A₀` and `A₁` are
scalar, so the pencil is scalar at every parameter. -/
theorem no_isolated_irrational_dp2 (A₀ A₁ : Matrix (Fin 2) (Fin 2) F) {mu lam : K}
    (hmu : mu ∉ Set.range (algebraMap F K)) (h : nu (pencilK A₀ A₁ mu) lam 1 = 2) :
    A₀ = A₀ 0 0 • 1 ∧ A₁ = A₁ 0 0 • 1 ∧
      ∀ nu' : K, pencilK A₀ A₁ nu' =
        (algebraMap F K (A₀ 0 0) + nu' * algebraMap F K (A₁ 0 0)) • 1 := by
  have hs := eq_smul_of_nu_one_eq_card _ _ (by rw [h, Fintype.card_fin])
  obtain ⟨h0, h1⟩ := scalar_of_pencilK_eq_smul A₀ A₁ hmu hs 0
  refine ⟨h0, h1, fun nu' => ?_⟩
  rw [pencilK]
  conv_lhs => rw [h0, h1]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end Scalar

section TwoByTwo

variable {K : Type*} [Field K]

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem sq_eq_trace_det (N : Matrix (Fin 2) (Fin 2) K) :
    N ^ 2 = Matrix.trace N • N - det N • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, trace_fin_two, Matrix.one_apply] <;> ring

theorem nu_one_of_singular (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (hne : M - lam • 1 ≠ 0) (hdet : det (M - lam • 1) = 0) : nu M lam 1 = 1 := by
  have hle := nu_le_card M lam 1
  rw [Fintype.card_fin] at hle
  have h2 : nu M lam 1 ≠ 2 := fun h => by
    apply hne
    have := eq_smul_of_nu_one_eq_card M lam (by rw [h, Fintype.card_fin])
    rw [this, sub_self]
  have h0 : nu M lam 1 ≠ 0 := by
    intro h
    rw [nu, pow_one] at h
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    have : (⟨v, hv⟩ : LinearMap.ker (M - lam • 1).mulVecLin) ≠ 0 := fun h0 =>
      hv0 (congrArg Subtype.val h0)
    have := Module.finrank_pos_iff_exists_ne_zero (R := K).2 ⟨_, this⟩
    omega
  omega

theorem pow_eq_zero_of_trace_eq_zero (N : Matrix (Fin 2) (Fin 2) K) (hdet : det N = 0)
    (htr : trace N = 0) : N ^ 2 = 0 := by
  rw [sq_eq_trace_det, hdet, htr]; simp

theorem nu_two_of_nilpotent (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (hdet : det (M - lam • 1) = 0) (htr : Matrix.trace (M - lam • 1) = 0) : nu M lam 2 = 2 := by
  rw [nu, pow_eq_zero_of_trace_eq_zero _ hdet htr]
  have : (0 : Matrix (Fin 2) (Fin 2) K).mulVecLin = 0 := by ext; simp
  rw [this, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem nu_stable_of_trace_ne_zero (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (hne : M - lam • 1 ≠ 0) (hdet : det (M - lam • 1) = 0) (htr : Matrix.trace (M - lam • 1) ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) : nu M lam k = 1 := by
  have h1 := nu_one_of_singular M lam hne hdet
  have h12 : nu M lam 1 = nu M lam (1 + 1) := by
    have hker : LinearMap.ker (M - lam • 1).mulVecLin =
        LinearMap.ker ((M - lam • 1) ^ (1 + 1)).mulVecLin := by
      have hsq := sq_eq_trace_det (M - lam • 1)
      rw [hdet, zero_smul, sub_zero] at hsq
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [show (1 + 1 : ℕ) = 2 from rfl, hsq, smul_mulVec]
      constructor
      · intro h; rw [h, smul_zero]
      · intro h; exact (smul_eq_zero.1 h).resolve_left htr
    rw [nu, nu, pow_one, hker]
  have := nu_stable M lam h12 (k - 1)
  rw [Nat.add_sub_cancel' hk] at this
  rw [this, h1]

/-- A nonzero discriminant `tr² - 4 det` caps the algebraic multiplicity at one. -/
theorem algMult_le_one_of_discr (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (hd : trace M ^ 2 - 4 * det M ≠ 0) : algMult M lam ≤ 1 := by
  have hle := nu_le_card M lam 2
  rw [Fintype.card_fin] at hle
  rw [algMult, Fintype.card_fin]
  by_contra hc
  have h2 : nu M lam 2 = 2 := by omega
  have hz : (M - lam • 1) ^ 2 = 0 := by
    rw [nu] at h2; exact eq_zero_of_finrank_ker_eq_card _ (by rw [h2, Fintype.card_fin])
  have hdet : det (M - lam • 1) = 0 := by
    have := congrArg det hz; rw [det_pow, det_zero] at this
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hsq := sq_eq_trace_det (M - lam • 1)
  rw [hz, hdet, zero_smul, sub_zero] at hsq
  have htr : Matrix.trace (M - lam • 1) = 0 := by
    by_contra ht
    have := congrFun (congrFun hsq.symm 0) 0
    have h01 := congrFun (congrFun hsq.symm 0) 1
    have h10 := congrFun (congrFun hsq.symm 1) 0
    have h11 := congrFun (congrFun hsq.symm 1) 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero, ht,
      false_or] at this h01 h10 h11
    apply ht
    rw [trace_fin_two, this, h11, add_zero]
  apply hd
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  rw [trace_fin_two, det_fin_two]
  simp [Matrix.one_apply] at htr hdet
  linear_combination (M 0 0 + M 1 1 - 2 * lam) * htr - 4 * hdet

/-- A positive algebraic multiplicity forces a singular shift. -/
theorem det_eq_zero_of_algMult_pos {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (lam : K) (h : 0 < algMult M lam) : det (M - lam • 1) = 0 := by
  by_contra hd
  rw [algMult, nu_eq_zero_of_det_ne_zero M lam hd] at h
  exact lt_irrefl 0 h

end TwoByTwo

section Example

/-! ### The rational pencil with irrational coalescences -/

/-- The block with an exceptional point where `μ² - 2μ - 1 = 0`. -/
def Cb {R : Type*} [CommRing R] (mu : R) : Matrix (Fin 2) (Fin 2) R :=
  !![mu, 1; -2 * mu - 1, -mu]

/-- The block with constant discriminant `5`. -/
def Db {R : Type*} [CommRing R] (mu : R) : Matrix (Fin 2) (Fin 2) R := !![mu, 1; 1, mu + 1]

/-- Constant part of the rational pencil. -/
def B0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := fromBlocks (Cb 0) 0 0 (Db 0)

/-- Linear part of the rational pencil. -/
def B1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  fromBlocks !![1, 0; -2, -1] 0 0 !![1, 0; 0, 1]

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem pencilK_B (mu : K) : pencilK B0 B1 mu = fromBlocks (Cb mu) 0 0 (Db mu) := by
  rw [pencilK, B0, B1, fromBlocks_map, fromBlocks_map, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Cb] <;> ring
  · ext i j; simp
  · ext i j; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Db] <;> ring

theorem nu_pencilK_B (mu lam : K) (k : ℕ) :
    nu (pencilK B0 B1 mu) lam k = nu (Cb mu) lam k + nu (Db mu) lam k := by
  rw [pencilK_B, nu_fromBlocks]

theorem algMult_pencilK_B (mu lam : K) :
    algMult (pencilK B0 B1 mu) lam = algMult (Cb mu) lam + algMult (Db mu) lam := by
  rw [algMult, nu_pencilK_B, algMult, algMult, nu_eq_nu_card (Cb mu) lam (by simp),
    nu_eq_nu_card (Db mu) lam (by simp)]

theorem Cb_sub_ne_zero (mu lam : K) : Cb mu - lam • 1 ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 1; simp [Cb] at this

theorem Db_sub_ne_zero (mu lam : K) : Db mu - lam • 1 ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 1; simp [Db] at this

theorem det_Cb_sub (mu lam : K) : det (Cb mu - lam • 1) = lam ^ 2 - mu ^ 2 + 2 * mu + 1 := by
  rw [det_fin_two]; simp [Cb, Matrix.one_apply]; ring

theorem det_Db_sub (mu lam : K) :
    det (Db mu - lam • 1) = (lam - mu) ^ 2 - (lam - mu) - 1 := by
  rw [det_fin_two]; simp [Db, Matrix.one_apply]; ring

theorem trace_Cb_sub (mu lam : K) : Matrix.trace (Cb mu - lam • 1) = -2 * lam := by
  rw [trace_fin_two]; simp [Cb, Matrix.one_apply]; ring

theorem trace_Db_sub (mu lam : K) : Matrix.trace (Db mu - lam • 1) = 2 * (mu - lam) + 1 := by
  rw [trace_fin_two]; simp [Db, Matrix.one_apply]; ring

theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast h

theorem rat_sq_ne_five (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  apply Nat.prime_five.irrational_sqrt
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [← Rat.cast_pow, h]; norm_num

/-- **No coalescence at rational parameters.** For every rational `q` and every `λ` in any
field of characteristic zero, the algebraic multiplicity of `λ` in the pencil is at most
one. -/
theorem algMult_le_one_rational {L : Type*} [Field L] [CharZero L] (q : ℚ) (lam : L) :
    algMult (pencilK B0 B1 (q : L)) lam ≤ 1 := by
  rw [algMult_pencilK_B]
  have hC : algMult (Cb (q : L)) lam ≤ 1 := by
    apply algMult_le_one_of_discr
    rw [trace_fin_two, det_fin_two]
    simp only [Cb, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    intro h
    have h' : ((4 * ((q - 1) ^ 2 - 2) : ℚ) : L) = 0 := by push_cast; linear_combination h
    have : (q - 1) ^ 2 = 2 := by
      have := (Rat.cast_eq_zero (α := L)).1 h'; linarith
    exact rat_sq_ne_two _ this
  have hD : algMult (Db (q : L)) lam ≤ 1 := by
    apply algMult_le_one_of_discr
    rw [trace_fin_two, det_fin_two]
    simp only [Db, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring_nf
    norm_num
  by_contra hc
  have hC1 : 0 < algMult (Cb (q : L)) lam := by omega
  have hD1 : 0 < algMult (Db (q : L)) lam := by omega
  have h1 := det_eq_zero_of_algMult_pos _ _ hC1
  have h2 := det_eq_zero_of_algMult_pos _ _ hD1
  rw [det_Cb_sub] at h1
  rw [det_Db_sub] at h2
  set t := lam - (q : L) with ht
  have hlin : (2 * (q : L) + 1) * t + 2 * q + 2 = 0 := by
    rw [ht]; linear_combination h1 - h2
  have hne : (2 * (q : L) + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at hlin
    have : (2 * (q : L) + 1) - (2 * q + 2) = 0 := by rw [h0, hlin, sub_zero]
    ring_nf at this; norm_num at this
  set r : ℚ := -(2 * q + 2) / (2 * q + 1) with hr
  have htq : t = (r : L) := by
    rw [hr]
    push_cast
    field_simp
    linear_combination hlin
  rw [htq] at h2
  have h2' : ((r ^ 2 - r - 1 : ℚ) : L) = 0 := by
    push_cast; exact h2
  have h3 := (Rat.cast_eq_zero (α := L)).1 h2'
  apply rat_sq_ne_five (2 * r - 1)
  linear_combination 4 * h3

end Example

section SqrtTwo

/-- `¬ IsSquare 2` in `ℚ`. -/
instance factNotSqTwo : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ => rat_sq_ne_two r (by rw [sq, ← hr])⟩

/-- The field `ℚ(√2)`. -/
abbrev Q2 := QuadraticAlgebra ℚ 2 0

theorem omega_sq_two : (ω : Q2) * ω = 2 := by
  rw [omega_mul_omega_eq_mk]; ext <;> simp

theorem star_omega_two : (QuadraticAlgebra.starAlgEquiv (ω : Q2)) = -ω := by
  rw [starAlgEquiv_apply]; ext <;> simp

/-- At `μ = 1 + √2`, `λ = 0`, the pencil has nullity sequence `1, 2` and algebraic
multiplicity `2`: an exceptional point of order two. -/
theorem ep2_sqrt2 :
    nu (pencilK B0 B1 (1 + ω : Q2)) 0 1 = 1 ∧ nu (pencilK B0 B1 (1 + ω : Q2)) 0 2 = 2 ∧
      algMult (pencilK B0 B1 (1 + ω : Q2)) 0 = 2 := by
  have hdC : det (Cb (1 + ω : Q2) - (0 : Q2) • 1) = 0 := by
    rw [det_Cb_sub]; linear_combination (-1 : Q2) * omega_sq_two
  have htC : Matrix.trace (Cb (1 + ω : Q2) - (0 : Q2) • 1) = 0 := by rw [trace_Cb_sub]; ring
  have hdD : det (Db (1 + ω : Q2) - (0 : Q2) • 1) ≠ 0 := by
    rw [det_Db_sub]
    intro h
    have hw : (ω : Q2) = -1 := by
      have : (3 : Q2) * (ω + 1) = 0 := by linear_combination h - omega_sq_two
      have h3 : (3 : Q2) ≠ 0 := by
        intro h3; have := congrArg QuadraticAlgebra.re h3; simp at this
      have := (mul_eq_zero.1 this).resolve_left h3
      linear_combination this
    have := omega_sq_two
    rw [hw] at this
    have := congrArg QuadraticAlgebra.re this; norm_num at this
  have hD : ∀ k, nu (Db (1 + ω : Q2)) 0 k = 0 := nu_eq_zero_of_det_ne_zero _ _ hdD
  have hC1 : nu (Cb (1 + ω : Q2)) 0 1 = 1 := nu_one_of_singular _ _ (Cb_sub_ne_zero _ _) hdC
  have hC2 : nu (Cb (1 + ω : Q2)) 0 2 = 2 := nu_two_of_nilpotent _ _ hdC htC
  refine ⟨by rw [nu_pencilK_B, hC1, hD], by rw [nu_pencilK_B, hC2, hD], ?_⟩
  rw [algMult_pencilK_B, algMult, algMult, Fintype.card_fin, hC2, hD]

/-- **Galois transfer.** The conjugate point `μ = 1 - √2` has the same Jordan type. -/
theorem ep2_sqrt2_conj :
    nu (pencilK B0 B1 (1 - ω : Q2)) 0 1 = 1 ∧ nu (pencilK B0 B1 (1 - ω : Q2)) 0 2 = 2 ∧
      algMult (pencilK B0 B1 (1 - ω : Q2)) 0 = 2 := by
  have hσ : QuadraticAlgebra.starAlgEquiv (1 + ω : Q2) = 1 - ω := by
    rw [map_add, map_one, star_omega_two, sub_eq_add_neg]
  have h0 : QuadraticAlgebra.starAlgEquiv (0 : Q2) = 0 := map_zero _
  obtain ⟨a, b, c⟩ := ep2_sqrt2
  rw [← hσ]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, nu_pencilK_conj]; exact a
  · rw [← h0, nu_pencilK_conj]; exact b
  · rw [← h0, algMult_pencilK_conj]; exact c

theorem one_add_omega_irrational : (1 + ω : Q2) ∉ Set.range (algebraMap ℚ Q2) := by
  rintro ⟨r, hr⟩
  have := congrArg QuadraticAlgebra.im hr
  simp at this

end SqrtTwo

section SqrtFive

instance factNotSqFive : Fact (¬ IsSquare (5 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ => rat_sq_ne_five r (by rw [sq, ← hr])⟩

/-- The field `ℚ(√5)`. -/
abbrev Q5 := QuadraticAlgebra ℚ 5 0

theorem omega_sq_five : (ω : Q5) * ω = 5 := by
  rw [omega_mul_omega_eq_mk]; ext <;> simp

theorem star_omega_five : (QuadraticAlgebra.starAlgEquiv (ω : Q5)) = -ω := by
  rw [starAlgEquiv_apply]; ext <;> simp

instance : CharZero Q5 := charZero_of_injective_algebraMap (algebraMap ℚ Q5).injective

/-- The parameter `μ = (-5 + √5)/4`. -/
noncomputable def mu5 : Q5 := -5 / 4 + ω / 4

/-- The shared eigenvalue `λ = (-3 + 3√5)/4`. -/
noncomputable def lam5 : Q5 := -3 / 4 + 3 * ω / 4

/-- At `μ = (-5 + √5)/4`, `λ = (-3 + 3√5)/4`, the pencil has `ν₁ = ν₂ = 2` and algebraic
multiplicity `2`: a semisimple double eigenvalue. -/
theorem dp2_sqrt5 :
    nu (pencilK B0 B1 mu5) lam5 1 = 2 ∧ nu (pencilK B0 B1 mu5) lam5 2 = 2 ∧
      algMult (pencilK B0 B1 mu5) lam5 = 2 := by
  have hdC : det (Cb mu5 - lam5 • 1) = 0 := by
    rw [det_Cb_sub, mu5, lam5]; linear_combination (1 / 2 : Q5) * omega_sq_five
  have hdD : det (Db mu5 - lam5 • 1) = 0 := by
    rw [det_Db_sub, mu5, lam5]; linear_combination (1 / 4 : Q5) * omega_sq_five
  have hw0 : (ω : Q5) ≠ 0 := by
    intro h; have := omega_sq_five; rw [h, mul_zero] at this; norm_num at this
  have htC : Matrix.trace (Cb mu5 - lam5 • 1) ≠ 0 := by
    rw [trace_Cb_sub]; simp only [lam5]
    intro h
    have hw : (ω : Q5) = 1 := by linear_combination (-2 / 3 : Q5) * h
    have := omega_sq_five; rw [hw] at this; norm_num at this
  have htD : Matrix.trace (Db mu5 - lam5 • 1) ≠ 0 := by
    rw [trace_Db_sub]; simp only [mu5, lam5]
    intro h; apply hw0; linear_combination -h
  have hC : ∀ k, 1 ≤ k → nu (Cb mu5) lam5 k = 1 := fun k hk =>
    nu_stable_of_trace_ne_zero _ _ (Cb_sub_ne_zero _ _) hdC htC hk
  have hD : ∀ k, 1 ≤ k → nu (Db mu5) lam5 k = 1 := fun k hk =>
    nu_stable_of_trace_ne_zero _ _ (Db_sub_ne_zero _ _) hdD htD hk
  refine ⟨by rw [nu_pencilK_B, hC 1 le_rfl, hD 1 le_rfl],
    by rw [nu_pencilK_B, hC 2 (by norm_num), hD 2 (by norm_num)], ?_⟩
  rw [algMult_pencilK_B, algMult, algMult, Fintype.card_fin, hC 2 (by norm_num),
    hD 2 (by norm_num)]

theorem star_mu5 : QuadraticAlgebra.starAlgEquiv mu5 = -5 / 4 - ω / 4 := by
  rw [mu5]; simp only [map_add, map_div₀, map_neg, map_mul, star_omega_five, map_ofNat]; ring

theorem star_lam5 : QuadraticAlgebra.starAlgEquiv lam5 = -3 / 4 - 3 * ω / 4 := by
  rw [lam5]; simp only [map_add, map_div₀, map_neg, map_mul, star_omega_five, map_ofNat]; ring

/-- **Galois transfer.** The conjugate point `μ = (-5 - √5)/4` is also a semisimple double
eigenvalue, at `λ = (-3 - 3√5)/4`. -/
theorem dp2_sqrt5_conj :
    nu (pencilK B0 B1 (-5 / 4 - ω / 4 : Q5)) (-3 / 4 - 3 * ω / 4) 1 = 2 ∧
      nu (pencilK B0 B1 (-5 / 4 - ω / 4 : Q5)) (-3 / 4 - 3 * ω / 4) 2 = 2 ∧
      algMult (pencilK B0 B1 (-5 / 4 - ω / 4 : Q5)) (-3 / 4 - 3 * ω / 4) = 2 := by
  obtain ⟨a, b, c⟩ := dp2_sqrt5
  rw [← star_mu5, ← star_lam5]
  exact ⟨by rw [nu_pencilK_conj]; exact a, by rw [nu_pencilK_conj]; exact b,
    by rw [algMult_pencilK_conj]; exact c⟩

theorem mu5_irrational : mu5 ∉ Set.range (algebraMap ℚ Q5) := by
  rintro ⟨r, hr⟩
  have h : (ω : Q5) = 4 * (algebraMap ℚ Q5 r + 5 / 4) := by
    rw [hr, mu5]; ring
  have := congrArg QuadraticAlgebra.im h
  simp at this

end SqrtFive

end ExceptionalPointsExact.GaloisJordanInvarianceOverQuadraticFields
