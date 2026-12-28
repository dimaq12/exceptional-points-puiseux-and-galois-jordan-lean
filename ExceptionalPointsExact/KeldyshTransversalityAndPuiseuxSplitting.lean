import Mathlib

/-!
# Keldysh transversality and Puiseux splitting

For an affine pencil `A(μ) = A₀ + μ A₁` we prove the adjugate formula
`∂_μ det(λ I - A(μ)) = - tr(adj(λ I - A(μ)) A₁)`. When the kernel of
`λ I - A(μ)` has dimension at least two the adjugate vanishes, so the derivative
is zero for every `A₁`. When the kernel is a line, the adjugate is a nonzero
multiple of `v₀ w₀ᵀ` and the derivative is nonzero exactly when `w₀ᵀ A₁ v₀ ≠ 0`.

For a Jordan block with a corner perturbation the characteristic polynomial is
`(X - λ)^q - ε`, and its roots form a regular `q`-gon of radius `|ε|^{1/q}`.
-/

open Polynomial Matrix

namespace ExceptionalPointsExact.KeldyshTransversalityAndPuiseuxSplitting

variable {n : Type*} [Fintype n] [DecidableEq n]

section Jacobi

variable {R : Type*} [CommRing R]

/-- Each entry of `B + X M` is `C b + X * C m`. -/
theorem map_add_X_smul_apply (B M : Matrix n n R) (i j : n) :
    (B.map C + (X : R[X]) • M.map C) i j = C (B i j) + X * C (M i j) := by
  simp [Matrix.add_apply, Matrix.smul_apply]

/-- The linear coefficient of `det (B + X M)`, written column by column. -/
theorem eval_zero_derivative_det_add_X_smul (B M : Matrix n n R) :
    (derivative (det (B.map C + (X : R[X]) • M.map C))).eval 0 =
      ∑ i, det (updateCol B i (fun k => M k i)) := by
  have lhs : (derivative (det (B.map C + (X : R[X]) • M.map C))).eval 0 =
      ∑ σ : Equiv.Perm n, ∑ i, (Equiv.Perm.sign σ : ℤ) •
        ((∏ a ∈ Finset.univ.erase i, B (σ a) a) * M (σ i) i) := by
    rw [det_apply, derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, eval_smul, derivative_prod_finset,
      eval_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add_X_smul_apply, eval_mul, eval_prod, derivative_add, derivative_C,
      derivative_mul, derivative_X, one_mul, zero_add, mul_zero, add_zero, eval_add, eval_C,
      eval_X, zero_mul]
  have rhs : ∀ i, det (updateCol B i (fun k => M k i)) =
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℤ) •
        ((∏ a ∈ Finset.univ.erase i, B (σ a) a) * M (σ i) i) := by
    intro i
    rw [det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [updateCol_apply, if_neg (Finset.ne_of_mem_erase ha)]
    · simp [updateCol_apply]
  rw [lhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (rhs i).symm

/-- Column-by-column expansion equals the trace against the adjugate. -/
theorem sum_det_updateCol_eq_trace (B M : Matrix n n R) :
    ∑ i, det (updateCol B i (fun k => M k i)) = trace (adjugate B * M) := by
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp only [mulVec, dotProduct]
  rfl

/-- Jacobi's formula for the linear coefficient. -/
theorem eval_zero_derivative_det_add_X_smul_eq_trace (B M : Matrix n n R) :
    (derivative (det (B.map C + (X : R[X]) • M.map C))).eval 0 = trace (adjugate B * M) := by
  rw [eval_zero_derivative_det_add_X_smul, sum_det_updateCol_eq_trace]

/-- The characteristic function of the pencil at fixed `λ`, as a polynomial in `μ`:
`μ ↦ det (λ I - A₀ - μ A₁)`. -/
noncomputable def muPoly (A₀ A₁ : Matrix n n R) (lam : R) : R[X] :=
  det ((lam • (1 : Matrix n n R) - A₀).map C - (X : R[X]) • A₁.map C)

/-- The partial derivative `∂_μ det (λ I - A₀ - μ A₁)`. -/
noncomputable def dmuP (A₀ A₁ : Matrix n n R) (lam mu : R) : R :=
  (derivative (muPoly A₀ A₁ lam)).eval mu

/-- Evaluating `muPoly` gives the characteristic function of the pencil. -/
theorem eval_muPoly (A₀ A₁ : Matrix n n R) (lam mu : R) :
    (muPoly A₀ A₁ lam).eval mu = det (lam • (1 : Matrix n n R) - (A₀ + mu • A₁)) := by
  rw [muPoly, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, sub_sub]
  ring

/-- Shifting `μ` by `μ*` turns the pencil polynomial into `det (B + X (-A₁))`. -/
theorem muPoly_comp (A₀ A₁ : Matrix n n R) (lam mu : R) :
    (muPoly A₀ A₁ lam).comp (X + C mu) =
      det ((lam • (1 : Matrix n n R) - (A₀ + mu • A₁)).map C + (X : R[X]) • (-A₁).map C) := by
  rw [muPoly, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.neg_apply, coe_compRingHom_apply, sub_comp, C_comp, smul_eq_mul,
    mul_comp, X_comp, map_sub, map_add, map_mul, map_neg]
  ring

/-- **Jacobi–adjugate formula** for the pencil: `∂_μ P(λ, μ) = - tr(adj(λ I - A(μ)) A₁)`. -/
theorem dmuP_eq_neg_trace (A₀ A₁ : Matrix n n R) (lam mu : R) :
    dmuP A₀ A₁ lam mu =
      -trace (adjugate (lam • (1 : Matrix n n R) - (A₀ + mu • A₁)) * A₁) := by
  have h := eval_zero_derivative_det_add_X_smul_eq_trace
    (lam • (1 : Matrix n n R) - (A₀ + mu • A₁)) (-A₁)
  rw [← muPoly_comp, derivative_comp] at h
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C, zero_add, derivative_add,
    derivative_X, derivative_C, add_zero, eval_one, mul_one] at h
  rw [one_mul] at h
  rw [dmuP, h, Matrix.mul_neg, trace_neg]

end Jacobi

section Field

variable {K : Type*} [Field K]

/-- If the kernel of `B` has dimension at least two, every column replacement of `B`
is singular. -/
theorem det_updateCol_eq_zero_of_two_le (B : Matrix n n K)
    (h : 2 ≤ Module.finrank K (LinearMap.ker B.mulVecLin)) (i : n) (b : n → K) :
    det (updateCol B i b) = 0 := by
  obtain ⟨x, hx0⟩ : ∃ x : LinearMap.ker B.mulVecLin, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.1 (lt_of_lt_of_le two_pos h)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := K) (lt_of_lt_of_le one_lt_two h) hx0
  have hx : B *ᵥ (x : n → K) = 0 := x.2
  have hy : B *ᵥ (y : n → K) = 0 := y.2
  have hind := LinearIndependent.pair_iff.1 hxy
  -- a kernel vector with vanishing `i`-th coordinate
  obtain ⟨z, hz0, hzk, hzi⟩ : ∃ z : n → K, z ≠ 0 ∧ B *ᵥ z = 0 ∧ z i = 0 := by
    by_cases hxi : (x : n → K) i = 0
    · refine ⟨x, fun h0 => hx0 (Subtype.ext h0), hx, hxi⟩
    · refine ⟨(x : n → K) i • (y : n → K) - (y : n → K) i • (x : n → K), ?_, ?_, ?_⟩
      · intro h0
        have := hind (-((y : n → K) i)) ((x : n → K) i) (by
          apply Subtype.ext
          simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero]
          rw [← h0]; module)
        exact hxi this.2
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]; simp
      · simp [mul_comm]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨z, hz0, ?_⟩
  ext r
  have hr := congrFun hzk r
  simp only [mulVec, dotProduct, Pi.zero_apply] at hr ⊢
  rw [← hr]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp [updateCol_apply, hzi]
  · simp [updateCol_apply, hk]

/-- **Diabolic adjugate vanishing.** A kernel of dimension at least two kills the adjugate. -/
theorem adjugate_eq_zero_of_two_le (B : Matrix n n K)
    (h : 2 ≤ Module.finrank K (LinearMap.ker B.mulVecLin)) : adjugate B = 0 := by
  ext i j
  have := congrFun (cramer_eq_adjugate_mulVec B (Pi.single j 1)) i
  rw [cramer_apply, det_updateCol_eq_zero_of_two_le B h] at this
  simpa [mulVec_single] using this.symm

/-- **Diabolic signature.** If `λ I - A(μ)` has a kernel of dimension at least two, then
`∂_μ P(λ, μ) = 0` for every direction `A₁`. -/
theorem dmuP_eq_zero_of_two_le (A₀ A₁ : Matrix n n K) (lam mu : K)
    (h : 2 ≤ Module.finrank K
      (LinearMap.ker (lam • (1 : Matrix n n K) - (A₀ + mu • A₁)).mulVecLin)) :
    dmuP A₀ A₁ lam mu = 0 := by
  rw [dmuP_eq_neg_trace, adjugate_eq_zero_of_two_le _ h]; simp

/-- Kernel dimension and rank add up to the size. -/
theorem finrank_ker_add_rank (B : Matrix n n K) :
    Module.finrank K (LinearMap.ker B.mulVecLin) + B.rank = Fintype.card n := by
  rw [Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- A singular matrix has a nonzero kernel vector, so its determinant vanishes. -/
theorem det_eq_zero_of_finrank_ker_pos (B : Matrix n n K)
    (h : 0 < Module.finrank K (LinearMap.ker B.mulVecLin)) : det B = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h
  exact ⟨x, fun h0 => hx (Subtype.ext h0), x.2⟩

/-- A one-dimensional kernel is spanned by any nonzero kernel vector. -/
theorem eq_smul_of_finrank_ker_eq_one (B : Matrix n n K)
    (h : Module.finrank K (LinearMap.ker B.mulVecLin) = 1) {v : n → K} (hv0 : v ≠ 0)
    (hv : B *ᵥ v = 0) {x : n → K} (hx : B *ᵥ x = 0) : ∃ c : K, x = c • v := by
  have hv' : (⟨v, hv⟩ : LinearMap.ker B.mulVecLin) ≠ 0 := fun h0 => hv0 (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv').1 h ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Kernel dimension of the transpose. -/
theorem finrank_ker_transpose (B : Matrix n n K) :
    Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) = Module.finrank K (LinearMap.ker B.mulVecLin) := by
  have h1 := finrank_ker_add_rank B
  have h2 := finrank_ker_add_rank Bᵀ
  rw [rank_transpose] at h2
  omega

/-- With a one-dimensional kernel, the adjugate is not zero. -/
theorem adjugate_ne_zero_of_finrank_eq_one (B : Matrix n n K)
    (h : Module.finrank K (LinearMap.ker B.mulVecLin) = 1) : adjugate B ≠ 0 := by
  intro hadj
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (h ▸ Nat.one_pos)
  have hv0' : v ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  have hv : B *ᵥ v = 0 := hv
  have hninj : ¬ Function.Injective B.mulVecLin := by
    intro hi; exact hv0' (hi (by simp [hv]))
  have hnsurj : ¬ Function.Surjective B.mulVecLin := fun hs =>
    hninj (LinearMap.injective_iff_surjective.2 hs)
  simp only [Function.Surjective, not_forall] at hnsurj
  obtain ⟨u, hu⟩ := hnsurj
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv0' (funext hc)
  set B' := B + vecMulVec ((v p)⁻¹ • u) (Pi.single p 1) with hB'
  have hB'col : B' = updateCol B p (fun k => B k p + (v p)⁻¹ * u k) := by
    ext i j
    by_cases hj : j = p
    · subst hj; simp [hB', updateCol_apply, vecMulVec_apply]
    · simp [hB', updateCol_apply, vecMulVec_apply, hj]
  have hinj : Function.Injective B'.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : B' *ᵥ x = 0 := hx
    have key : B *ᵥ x + (x p * (v p)⁻¹) • u = 0 := by
      rw [← hx']
      ext r
      simp [hB', Matrix.add_mulVec, mulVec, dotProduct, vecMulVec_apply, Pi.single_apply]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    by_cases hxp : x p = 0
    · rw [hxp, zero_mul, zero_smul, add_zero] at key
      obtain ⟨c, hc⟩ := eq_smul_of_finrank_ker_eq_one B h hv0' hv key
      have : c = 0 := by
        have := congrFun hc p
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [hxp] at this
        exact (mul_eq_zero.1 this.symm).resolve_right hp
      rw [hc, this, zero_smul]
    · exfalso
      apply hu
      refine ⟨-(x p * (v p)⁻¹)⁻¹ • x, ?_⟩
      have hne : x p * (v p)⁻¹ ≠ 0 := mul_ne_zero hxp (inv_ne_zero hp)
      change B *ᵥ (-(x p * (v p)⁻¹)⁻¹ • x) = u
      rw [Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left key, smul_neg, smul_smul, neg_mul,
        inv_mul_cancel₀ hne, neg_smul, one_smul, neg_neg]
  have hdet : det B' ≠ 0 := by
    have := (Matrix.mulVec_injective_iff_isUnit (A := B')).1 hinj
    exact (Matrix.isUnit_iff_isUnit_det B').1 this |>.ne_zero
  apply hdet
  rw [hB'col, show (fun k => B k p + (v p)⁻¹ * u k) = (fun k => B k p) + (v p)⁻¹ • u by
      ext k; simp, det_updateCol_add, updateCol_eq_self, ← cramer_apply,
    cramer_eq_adjugate_mulVec, hadj, det_eq_zero_of_finrank_ker_pos B (by omega)]
  simp

/-- **Rank-one adjugate factorization.** If the kernel of `B` is a line spanned by `v₀`
and `w₀` spans the left kernel, then `adj B = c v₀ w₀ᵀ` with `c ≠ 0`. -/
theorem adjugate_eq_smul_vecMulVec (B : Matrix n n K)
    (h : Module.finrank K (LinearMap.ker B.mulVecLin) = 1) {v w : n → K} (hv0 : v ≠ 0)
    (hv : B *ᵥ v = 0) (hw0 : w ≠ 0) (hw : w ᵥ* B = 0) :
    ∃ c : K, c ≠ 0 ∧ adjugate B = c • vecMulVec v w := by
  have hdet : det B = 0 := det_eq_zero_of_finrank_ker_pos B (by omega)
  have hT : Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) = 1 := by
    rw [finrank_ker_transpose, h]
  have hwT : Bᵀ *ᵥ w = 0 := by rw [mulVec_transpose, hw]
  -- columns of the adjugate are kernel vectors
  have hcol : ∀ j, ∃ a : K, (fun k => adjugate B k j) = a • v := fun j => by
    apply eq_smul_of_finrank_ker_eq_one B h hv0 hv
    have := congrArg (fun M => M *ᵥ Pi.single j 1) (mul_adjugate B)
    simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
    convert this using 2
    ext k; simp [mulVec_single]
  -- rows of the adjugate are left kernel vectors
  have hrow : ∀ i, ∃ b : K, (fun k => adjugate B i k) = b • w := fun i => by
    apply eq_smul_of_finrank_ker_eq_one Bᵀ hT hw0 hwT
    have := congrArg (fun M => Pi.single i 1 ᵥ* M) (adjugate_mul B)
    simp only [hdet, zero_smul, vecMul_zero, ← vecMul_vecMul] at this
    rw [mulVec_transpose]
    convert this using 2
    ext k; simp [single_vecMul]
  choose a ha using hcol
  choose b hb using hrow
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv0 (funext hc)
  have hentry : ∀ i j, adjugate B i j = (b p / v p) * (v i * w j) := by
    intro i j
    have e1 := congrFun (ha j) i
    have e2 := congrFun (ha j) p
    have e3 := congrFun (hb p) j
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2 e3
    rw [e1]
    have : a j = b p * w j / v p := by rw [eq_div_iff hp, ← e2, ← e3]
    rw [this]; field_simp
  refine ⟨b p / v p, ?_, ?_⟩
  · intro h0
    apply adjugate_ne_zero_of_finrank_eq_one B h
    ext i j; rw [hentry, h0, zero_mul]; rfl
  · ext i j; rw [hentry]; simp [vecMulVec_apply]

/-- Trace of a rank-one matrix against `A₁`. -/
theorem trace_smul_vecMulVec_mul (c : K) (v w : n → K) (A₁ : Matrix n n K) :
    trace ((c • vecMulVec v w) * A₁) = c * (w ⬝ᵥ (A₁ *ᵥ v)) := by
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  congr 1
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [vecMulVec, Matrix.of_apply]
  ring

/-- **Keldysh–Lidskii formula.** On a one-dimensional kernel, `∂_μ P = - c (w₀ᵀ A₁ v₀)` with
`c ≠ 0`. -/
theorem dmuP_eq_of_finrank_eq_one (A₀ A₁ : Matrix n n K) (lam mu : K)
    (h : Module.finrank K
      (LinearMap.ker (lam • (1 : Matrix n n K) - (A₀ + mu • A₁)).mulVecLin) = 1)
    {v w : n → K} (hv0 : v ≠ 0) (hv : (A₀ + mu • A₁) *ᵥ v = lam • v) (hw0 : w ≠ 0)
    (hw : w ᵥ* (A₀ + mu • A₁) = lam • w) :
    ∃ c : K, c ≠ 0 ∧ dmuP A₀ A₁ lam mu = -c * (w ⬝ᵥ (A₁ *ᵥ v)) := by
  have hv' : (lam • (1 : Matrix n n K) - (A₀ + mu • A₁)) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
  have hw' : w ᵥ* (lam • (1 : Matrix n n K) - (A₀ + mu • A₁)) = 0 := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, hw, sub_self]
  obtain ⟨c, hc, hadj⟩ := adjugate_eq_smul_vecMulVec _ h hv0 hv' hw0 hw'
  refine ⟨c, hc, ?_⟩
  rw [dmuP_eq_neg_trace, hadj, trace_smul_vecMulVec_mul, neg_mul]

/-- **Keldysh–Lidskii transversality.** On a one-dimensional kernel,
`∂_μ P ≠ 0 ↔ w₀ᵀ A₁ v₀ ≠ 0`. -/
theorem dmuP_ne_zero_iff (A₀ A₁ : Matrix n n K) (lam mu : K)
    (h : Module.finrank K
      (LinearMap.ker (lam • (1 : Matrix n n K) - (A₀ + mu • A₁)).mulVecLin) = 1)
    {v w : n → K} (hv0 : v ≠ 0) (hv : (A₀ + mu • A₁) *ᵥ v = lam • v) (hw0 : w ≠ 0)
    (hw : w ᵥ* (A₀ + mu • A₁) = lam • w) :
    dmuP A₀ A₁ lam mu ≠ 0 ↔ w ⬝ᵥ (A₁ *ᵥ v) ≠ 0 := by
  obtain ⟨c, hc, hd⟩ := dmuP_eq_of_finrank_eq_one A₀ A₁ lam mu h hv0 hv hw0 hw
  rw [hd, neg_mul, neg_ne_zero]
  exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 => mul_ne_zero hc h1⟩

end Field

section Puiseux

variable {R : Type*} [CommRing R]

/-- The Jordan block `J_q(λ)` (ones on the superdiagonal) plus `ε` in the bottom-left corner,
for `q = m + 2`. -/
def jordanCorner (m : ℕ) (lam eps : R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  fun i j => if i = j then lam else if (j : ℕ) = i + 1 then 1
    else if i = Fin.last _ ∧ j = 0 then eps else 0

theorem jordanCorner_zero_zero (m : ℕ) (lam eps : R) : jordanCorner m lam eps 0 0 = lam := by
  simp [jordanCorner]

theorem jordanCorner_last_zero (m : ℕ) (lam eps : R) :
    jordanCorner m lam eps (Fin.last _) 0 = eps := by
  have h1 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
  simp [jordanCorner, h1]

theorem jordanCorner_of_ne (m : ℕ) (lam eps : R) {i : Fin (m + 2)} (h0 : i ≠ 0)
    (hl : i ≠ Fin.last _) : jordanCorner m lam eps i 0 = 0 := by
  simp [jordanCorner, h0, hl]

/-- **Corner perturbation of a Jordan block.**
`det (X I - (J_q(λ) + ε E_{q1})) = (X - λ)^q - ε`. -/
theorem charpoly_jordanCorner (m : ℕ) (lam eps : R) :
    (jordanCorner m lam eps).charpoly = (X - C lam) ^ (m + 2) - C eps := by
  rw [charpoly, det_succ_column_zero]
  have hl0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
  rw [Fintype.sum_eq_add 0 (Fin.last _) hl0.symm]
  · -- the two surviving terms
    have hA : (charmatrix (jordanCorner m lam eps)).submatrix (Fin.succAbove 0) Fin.succ =
        (charmatrix (jordanCorner m lam eps)).submatrix Fin.succ Fin.succ := by
      ext a b; simp
    have hup : ((charmatrix (jordanCorner m lam eps)).submatrix Fin.succ Fin.succ).det =
        (X - C lam) ^ (m + 1) := by
      rw [det_of_isUpperTriangular]
      · simp [charmatrix_apply, jordanCorner, Finset.prod_const]
      · intro a b hab
        have hab' : (b : ℕ) < a := hab
        simp only [submatrix_apply, charmatrix_apply, jordanCorner, Fin.succ_inj]
        have h1 : a ≠ b := fun h => by rw [h] at hab'; exact lt_irrefl _ hab'
        have h2 : ¬ ((b.succ : ℕ) = a.succ + 1) := by simp; omega
        have h3 : b.succ ≠ 0 := Fin.succ_ne_zero b
        simp [h1, h2, h3, diagonal_apply_ne _ (Fin.succ_injective _ |>.ne h1)]
        try (intro h; exfalso; omega)
    have hlo : ((charmatrix (jordanCorner m lam eps)).submatrix
        (Fin.last (m + 1)).succAbove Fin.succ).det = (-1) ^ (m + 1) := by
      rw [det_of_isLowerTriangular]
      · rw [show ((-1 : R[X]) ^ (m + 1)) = ∏ _i : Fin (m + 1), (-1 : R[X]) by simp]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp only [submatrix_apply, Fin.succAbove_last, charmatrix_apply, jordanCorner]
        have h1 : (Fin.castSucc a : Fin (m + 2)) ≠ a.succ :=
          (Fin.castSucc_lt_succ : Fin.castSucc a < a.succ).ne
        simp [h1, diagonal_apply_ne _ h1]
      · intro a b hab
        have hab' : (a : ℕ) < b := hab
        simp only [submatrix_apply, Fin.succAbove_last, charmatrix_apply, jordanCorner]
        have h1 : (Fin.castSucc a : Fin (m + 2)) ≠ b.succ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h2 : ¬ ((b.succ : ℕ) = (Fin.castSucc a : ℕ) + 1) := by simp; omega
        have h3 : Fin.castSucc a ≠ Fin.last (m + 1) := Fin.castSucc_ne_last a
        simp [h1, h2, h3, diagonal_apply_ne _ h1]
        try (intro h; exfalso; omega)
    rw [hA, hup, hlo]
    simp only [Fin.val_zero, pow_zero, one_mul, charmatrix_apply, jordanCorner_zero_zero,
      jordanCorner_last_zero, Fin.val_last, diagonal_apply_eq, diagonal_apply_ne _ hl0,
      zero_sub]
    rw [← pow_succ']
    have : ((-1 : R[X]) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← mul_pow]; simp
    calc (X - C lam) ^ (m + 1 + 1) + (-1) ^ (m + 1) * -C eps * (-1) ^ (m + 1)
        = (X - C lam) ^ (m + 2) - ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * C eps := by ring
      _ = _ := by rw [this, one_mul]
  · intro i ⟨h0, hl⟩
    rw [charmatrix_apply, diagonal_apply_ne _ h0, jordanCorner_of_ne m lam eps h0 hl]
    simp

/-- The eigenvalue equation of the corner-perturbed Jordan block. -/
theorem eval_charpoly_jordanCorner (m : ℕ) (lam eps z : R) :
    (jordanCorner m lam eps).charpoly.eval z = (z - lam) ^ (m + 2) - eps := by
  rw [charpoly_jordanCorner]; simp

end Puiseux

section PuiseuxComplex

open Complex Real

/-- The primitive `q`-th root of unity `exp(2πi/q)`. -/
noncomputable def zeta (q : ℕ) : ℂ := Complex.exp (2 * π * I / q)

theorem zeta_isPrimitiveRoot {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq

/-- The `k`-th Puiseux eigenvalue `λ + r^{1/q} e^{iθ/q} ζ^k` for `ε = r e^{iθ}`. -/
noncomputable def puiseuxRoot (q : ℕ) (lam : ℂ) (r θ : ℝ) (k : ℕ) : ℂ :=
  lam + ((r ^ (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.exp ((θ / q : ℝ) * I) * zeta q ^ k

/-- The closed form `λ + |ε|^{1/q} exp(i(θ + 2πk)/q)`. -/
theorem puiseuxRoot_eq (q : ℕ) (lam : ℂ) (r θ : ℝ) (k : ℕ) :
    puiseuxRoot q lam r θ k =
      lam + ((r ^ (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.exp (((θ + 2 * π * k) / q : ℝ) * I) := by
  rw [puiseuxRoot, zeta, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

theorem puiseuxRoot_sub_pow {q : ℕ} (hq : q ≠ 0) (lam : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (k : ℕ) :
    (puiseuxRoot q lam r θ k - lam) ^ q = (r : ℂ) * Complex.exp (θ * I) := by
  rw [puiseuxRoot, add_sub_cancel_left, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
    (zeta_isPrimitiveRoot hq).pow_eq_one, one_pow, mul_one, ← Complex.exp_nat_mul,
    ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [one_div_mul_cancel hq', Real.rpow_one]
  congr 2
  push_cast
  field_simp

/-- **Uniform radial displacement** `|λ_k - λ| = |ε|^{1/q}`. -/
theorem norm_puiseuxRoot_sub (q : ℕ) (lam : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (k : ℕ) (hq : q ≠ 0) :
    ‖puiseuxRoot q lam r θ k - lam‖ = r ^ (1 / (q : ℝ)) := by
  rw [puiseuxRoot, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    norm_pow, (zeta_isPrimitiveRoot hq).norm'_eq_one hq, one_pow, mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr _)]

/-- The `q` Puiseux eigenvalues are distinct. -/
theorem puiseuxRoot_injOn {q : ℕ} (hq : q ≠ 0) (lam : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) {k l : ℕ}
    (hk : k < q) (hl : l < q) (h : puiseuxRoot q lam r θ k = puiseuxRoot q lam r θ l) : k = l := by
  rw [puiseuxRoot, puiseuxRoot, add_right_inj] at h
  have hne : ((r ^ (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.exp ((θ / q : ℝ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hr _).ne') (Complex.exp_ne_zero _)
  exact (zeta_isPrimitiveRoot hq).pow_inj hk hl (mul_left_cancel₀ hne h)

/-- **Every root is a Puiseux eigenvalue**: `(z - λ)^q = r e^{iθ}` with `r > 0` forces
`z = λ_k` for some `k < q`. -/
theorem exists_puiseuxRoot_eq {q : ℕ} (hq : q ≠ 0) (lam : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) {z : ℂ}
    (hz : (z - lam) ^ q = (r : ℂ) * Complex.exp (θ * I)) :
    ∃ k < q, z = puiseuxRoot q lam r θ k := by
  have : NeZero q := ⟨hq⟩
  set w := ((r ^ (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.exp ((θ / q : ℝ) * I) with hw
  have hw0 : w ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hr _).ne') (Complex.exp_ne_zero _)
  have hwq : w ^ q = (r : ℂ) * Complex.exp (θ * I) := by
    have := puiseuxRoot_sub_pow hq lam hr.le θ 0
    rwa [puiseuxRoot, pow_zero, mul_one, add_sub_cancel_left] at this
  have h1 : ((z - lam) / w) ^ q = 1 := by
    rw [div_pow, hz, hwq, div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  obtain ⟨k, hk, hzk⟩ := (zeta_isPrimitiveRoot hq).eq_pow_of_pow_eq_one h1
  refine ⟨k, hk, ?_⟩
  rw [puiseuxRoot, ← hw, hzk, mul_div_cancel₀ _ hw0, add_sub_cancel]

/-- The eigenvalues of the corner-perturbed block are exactly the Puiseux eigenvalues. -/
theorem eigen_jordanCorner_iff (m : ℕ) (lam : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : ℂ) :
    (jordanCorner m lam ((r : ℂ) * Complex.exp (θ * I))).charpoly.eval z = 0 ↔
      ∃ k < m + 2, z = puiseuxRoot (m + 2) lam r θ k := by
  rw [eval_charpoly_jordanCorner, sub_eq_zero]
  constructor
  · exact exists_puiseuxRoot_eq (by omega) lam hr θ
  · rintro ⟨k, -, rfl⟩
    exact puiseuxRoot_sub_pow (by omega) lam hr.le θ k

/-- **Centroid invariance.** The Puiseux eigenvalues average to `λ`. -/
theorem sum_puiseuxRoot {q : ℕ} (hq : 1 < q) (lam : ℂ) (r θ : ℝ) :
    ∑ k ∈ Finset.range q, puiseuxRoot q lam r θ k = q * lam := by
  simp only [puiseuxRoot, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, (zeta_isPrimitiveRoot (by omega)).geom_sum_eq_zero hq,
    mul_zero, add_zero]

/-- The sensitivity ratio `|λ_k - λ| / |ε| = |ε|^{1/q - 1}`. -/
theorem sensitivity_eq {q : ℕ} (hq : q ≠ 0) (lam : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (k : ℕ) :
    ‖puiseuxRoot q lam r θ k - lam‖ / r = r ^ (1 / (q : ℝ) - 1) := by
  rw [norm_puiseuxRoot_sub q lam hr.le θ k hq, Real.rpow_sub_one hr.ne']

/-- **Diverging sensitivity.** For `q ≥ 2` the ratio `|ε|^{1/q - 1}` tends to `+∞`
as `|ε| → 0⁺`. -/
theorem tendsto_sensitivity {q : ℕ} (hq : 2 ≤ q) :
    Filter.Tendsto (fun r : ℝ => r ^ (1 / (q : ℝ) - 1)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hexp : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h := (tendsto_rpow_atTop hexp).comp tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply]
  rw [Real.inv_rpow (le_of_lt hr), ← Real.rpow_neg (le_of_lt hr), neg_sub]

end PuiseuxComplex

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Lipschitz contrast at a scalar block.** If `λ̃` is an eigenvalue of `c I + D`, then
`|λ̃ - c| ≤ ‖D‖`. -/
theorem norm_eigen_sub_le (c lamt : ℂ) (D : E →L[ℂ] E) {v : E} (hv0 : v ≠ 0)
    (hv : c • v + D v = lamt • v) : ‖lamt - c‖ ≤ ‖D‖ := by
  have h : D v = (lamt - c) • v := by rw [sub_smul, ← hv]; abel
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have := D.le_opNorm v
  rw [h, norm_smul] at this
  exact le_of_mul_le_mul_right this hpos

end Lipschitz

end ExceptionalPointsExact.KeldyshTransversalityAndPuiseuxSplitting
