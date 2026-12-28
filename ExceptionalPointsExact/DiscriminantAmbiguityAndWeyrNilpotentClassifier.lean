import ExceptionalPointsExact.KeldyshTransversalityAndPuiseuxSplitting

/-!
# Discriminant ambiguity and the Weyr nullity classifier

The nullity sequence `ν_k = dim ker (M - λ)^k` starts at `0`, increases, stabilises as
soon as two consecutive values agree, and its differences (the Weyr characteristic) do not
increase. A single Jordan block of size `q` is recognised by `ν_1 = 1`, and a semisimple
eigenvalue of multiplicity `m` by `ν_1 = ν_2 = m`.

For the rational pencil with characteristic polynomial
`(λ - μ + 4)(λ³ - 3μλ - 2μ)` the discriminant in `λ` is
`108 μ² (μ - 1)(μ - 2)² (μ² - 13μ + 32)²`. Both `μ = 0` and `μ = 2` are double roots,
yet `μ = 0` carries a third-order exceptional point and `μ = 2` a semisimple double
eigenvalue.
-/

open Polynomial Matrix Module

namespace ExceptionalPointsExact.DiscriminantAmbiguityAndWeyrNilpotentClassifier

open ExceptionalPointsExact.KeldyshTransversalityAndPuiseuxSplitting

section Weyr

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The nullity sequence `ν_k(M, λ) = dim ker (M - λ)^k`. -/
noncomputable def nu (M : Matrix n n K) (lam : K) (k : ℕ) : ℕ :=
  finrank K (LinearMap.ker ((M - lam • (1 : Matrix n n K)) ^ k).mulVecLin)

/-- The shifted operator `M - λ` on `Kⁿ`. -/
noncomputable def shiftOp (M : Matrix n n K) (lam : K) : Module.End K (n → K) :=
  (M - lam • (1 : Matrix n n K)).mulVecLin

theorem mulVecLin_pow (A : Matrix n n K) (k : ℕ) : (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
  | succ k ih => rw [pow_succ, Matrix.mulVecLin_mul, ih, pow_succ, Module.End.mul_eq_comp]

theorem nu_eq (M : Matrix n n K) (lam : K) (k : ℕ) :
    nu M lam k = finrank K (LinearMap.ker (shiftOp M lam ^ k)) := by
  rw [nu, mulVecLin_pow]; rfl

/-- `ν_0 = 0`. -/
theorem nu_zero (M : Matrix n n K) (lam : K) : nu M lam 0 = 0 := by
  rw [nu_eq, pow_zero, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]

theorem ker_pow_mono (f : Module.End K (n → K)) {k l : ℕ} (h : k ≤ l) :
    LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ l) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [← pow_sub_mul_pow f h, Module.End.mul_apply, hv, map_zero]

/-- The nullity sequence is monotone. -/
theorem nu_mono (M : Matrix n n K) (lam : K) {k l : ℕ} (h : k ≤ l) : nu M lam k ≤ nu M lam l := by
  rw [nu_eq, nu_eq]
  exact Submodule.finrank_mono (ker_pow_mono _ h)

/-- The nullity sequence is bounded by the size. -/
theorem nu_le_card (M : Matrix n n K) (lam : K) (k : ℕ) : nu M lam k ≤ Fintype.card n := by
  rw [nu, ← Module.finrank_fintype_fun_eq_card (R := K)]
  exact Submodule.finrank_le _

/-- **Stabilisation.** Once two consecutive nullities agree, the sequence is constant. -/
theorem nu_stable (M : Matrix n n K) (lam : K) {k : ℕ} (h : nu M lam k = nu M lam (k + 1))
    (m : ℕ) : nu M lam (k + m) = nu M lam k := by
  rw [nu_eq, nu_eq] at h
  have hk : LinearMap.ker (shiftOp M lam ^ k) = LinearMap.ker (shiftOp M lam ^ k.succ) :=
    Submodule.eq_of_le_of_finrank_eq (ker_pow_mono _ (Nat.le_succ k)) h
  rw [nu_eq, nu_eq, ← Module.End.ker_pow_constant hk m]

/-- From the size on, the nullity sequence is constant. -/
theorem nu_eq_nu_card (M : Matrix n n K) (lam : K) {k : ℕ} (hk : Fintype.card n ≤ k) :
    nu M lam k = nu M lam (Fintype.card n) := by
  have := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := shiftOp M lam) (m := k)
    (by rwa [Module.finrank_fintype_fun_eq_card])
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [nu_eq, nu_eq, this]

/-- The algebraic multiplicity: the dimension of the generalised eigenspace,
`ν_n` for `n` the size. -/
noncomputable def algMult (M : Matrix n n K) (lam : K) : ℕ := nu M lam (Fintype.card n)

theorem nu_le_algMult (M : Matrix n n K) (lam : K) (k : ℕ) : nu M lam k ≤ algMult M lam := by
  rcases le_total k (Fintype.card n) with h | h
  · exact nu_mono M lam h
  · exact (nu_eq_nu_card M lam h).le

/-- Rank drop under one more application of `f`: `rk f^j = rk f^{j+1} + dim (ker f ⊓ ran f^j)`. -/
theorem finrank_range_pow_eq (f : Module.End K (n → K)) (j : ℕ) :
    finrank K (LinearMap.range (f ^ j)) =
      finrank K (LinearMap.range (f ^ (j + 1))) +
        finrank K (LinearMap.ker f ⊓ LinearMap.range (f ^ j) : Submodule K (n → K)) := by
  set p := LinearMap.range (f ^ j)
  set g := f.comp p.subtype
  have hr : LinearMap.range g = LinearMap.range (f ^ (j + 1)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, pow_succ', Module.End.mul_eq_comp,
      LinearMap.range_comp]
  have hk : LinearMap.ker g = Submodule.comap p.subtype (LinearMap.ker f ⊓ p) := by
    rw [LinearMap.ker_comp]
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.subtype_apply]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
  have e := Submodule.comapSubtypeEquivOfLe (inf_le_right : LinearMap.ker f ⊓ p ≤ p)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, hk, e.finrank_eq] at h1
  omega

/-- Kernel and range of a power add up to the size. -/
theorem nu_add_finrank_range (M : Matrix n n K) (lam : K) (k : ℕ) :
    nu M lam k + finrank K (LinearMap.range (shiftOp M lam ^ k)) = Fintype.card n := by
  rw [nu_eq, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- **Weyr increment.** `ν_{k+1} = ν_k + dim (ker (M - λ) ⊓ ran (M - λ)^k)`. -/
theorem nu_succ_eq (M : Matrix n n K) (lam : K) (k : ℕ) :
    nu M lam (k + 1) = nu M lam k + finrank K
      (LinearMap.ker (shiftOp M lam) ⊓ LinearMap.range (shiftOp M lam ^ k) : Submodule K _) := by
  have h1 := nu_add_finrank_range M lam k
  have h2 := nu_add_finrank_range M lam (k + 1)
  have h3 := finrank_range_pow_eq (shiftOp M lam) k
  omega

/-- The Weyr characteristic `w_k = ν_{k+1} - ν_k`. -/
noncomputable def weyr (M : Matrix n n K) (lam : K) (k : ℕ) : ℕ := nu M lam (k + 1) - nu M lam k

/-- **Concavity of the nullity staircase.** The Weyr characteristic does not increase. -/
theorem weyr_succ_le (M : Matrix n n K) (lam : K) (k : ℕ) :
    weyr M lam (k + 1) ≤ weyr M lam k := by
  have h1 := nu_succ_eq M lam k
  have h2 := nu_succ_eq M lam (k + 1)
  have hle : (LinearMap.ker (shiftOp M lam) ⊓ LinearMap.range (shiftOp M lam ^ (k + 1)) :
      Submodule K _) ≤ LinearMap.ker (shiftOp M lam) ⊓ LinearMap.range (shiftOp M lam ^ k) := by
    refine inf_le_inf_left _ ?_
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  have h3 := Submodule.finrank_mono hle
  unfold weyr
  omega

theorem weyr_le_weyr_zero (M : Matrix n n K) (lam : K) (k : ℕ) : weyr M lam k ≤ weyr M lam 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (weyr_succ_le M lam k).trans ih

theorem weyr_zero (M : Matrix n n K) (lam : K) : weyr M lam 0 = nu M lam 1 := by
  simp [weyr, nu_zero]

/-- With a one-dimensional eigenspace, each step raises the nullity by at most one. -/
theorem nu_succ_le_of_nu_one (M : Matrix n n K) (lam : K) (h1 : nu M lam 1 = 1) (k : ℕ) :
    nu M lam (k + 1) ≤ nu M lam k + 1 := by
  have := weyr_le_weyr_zero M lam k
  rw [weyr_zero, h1] at this
  unfold weyr at this
  omega

/-- **Pure exceptional point `EP_q`.** With algebraic multiplicity `q ≥ 1`,
`ν_1 = 1 ↔ ν_k = k` for all `k ≤ q`: a single `q × q` Jordan block. -/
theorem ep_classify (M : Matrix n n K) (lam : K) {q : ℕ} (hq : 1 ≤ q) (halg : algMult M lam = q) :
    nu M lam 1 = 1 ↔ ∀ k ≤ q, nu M lam k = k := by
  constructor
  · intro h1 k hk
    induction k with
    | zero => exact nu_zero M lam
    | succ k ih =>
      have ihk := ih (by omega)
      have hle := nu_succ_le_of_nu_one M lam h1 k
      have hge := nu_mono M lam (by omega : k ≤ k + 1)
      by_contra hne
      have heq : nu M lam k = nu M lam (k + 1) := by omega
      rcases le_total k (Fintype.card n) with hc | hc
      · have := nu_stable M lam heq (Fintype.card n - k)
        rw [Nat.add_sub_cancel' hc] at this
        unfold algMult at halg
        omega
      · have := nu_le_card M lam k
        have := nu_le_algMult M lam (k + 1)
        unfold algMult at halg
        have := nu_le_card M lam (Fintype.card n)
        omega
  · intro h; exact h 1 hq

/-- **Semisimple eigenvalue `DP_m`.** With algebraic multiplicity `m`,
`ν_1 = m ↔ ν_1 = ν_2 = m`. -/
theorem dp_classify (M : Matrix n n K) (lam : K) {m : ℕ} (halg : algMult M lam = m) :
    nu M lam 1 = m ↔ nu M lam 1 = m ∧ nu M lam 2 = m := by
  constructor
  · intro h1
    refine ⟨h1, ?_⟩
    have := nu_mono M lam (by norm_num : 1 ≤ 2)
    have := nu_le_algMult M lam 2
    omega
  · exact fun h => h.1

/-- `ν_1 = ν_2` forces the generalised eigenspace to equal the eigenspace. -/
theorem algMult_eq_of_nu_one_eq_nu_two (M : Matrix n n K) (lam : K)
    (h : nu M lam 1 = nu M lam 2) : algMult M lam = nu M lam 1 := by
  rcases le_total 1 (Fintype.card n) with hc | hc
  · have := nu_stable M lam h (Fintype.card n - 1)
    rw [Nat.add_sub_cancel' hc] at this
    exact this
  · rw [algMult]
    have h0 : Fintype.card n = 0 ∨ Fintype.card n = 1 := by omega
    rcases h0 with h0 | h0
    · have := nu_le_card M lam 1; rw [h0] at this ⊢; rw [nu_zero]; omega
    · rw [h0]

/-- An exceptional point of order `q ≥ 2` is never semisimple. -/
theorem ep_not_semisimple (M : Matrix n n K) (lam : K) {q : ℕ} (hq : 2 ≤ q)
    (halg : algMult M lam = q) (h1 : nu M lam 1 = 1) : nu M lam 1 ≠ nu M lam 2 := by
  have := (ep_classify M lam (by omega) halg).1 h1 2 hq
  omega

/-- Nonsingular shift: all nullities vanish. -/
theorem nu_eq_zero_of_det_ne_zero (M : Matrix n n K) (lam : K)
    (h : det (M - lam • (1 : Matrix n n K)) ≠ 0) (k : ℕ) : nu M lam k = 0 := by
  rw [nu, Submodule.finrank_eq_zero (R := K)]
  have hu : IsUnit ((M - lam • (1 : Matrix n n K)) ^ k) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_pow]; exact (isUnit_iff_ne_zero.2 h).pow k
  rw [LinearMap.ker_eq_bot]
  exact Matrix.mulVec_injective_iff_isUnit.2 hu

/-- A vanishing shift: the nullity is the full size from `k = 1` on. -/
theorem nu_eq_card_of_eq_smul (M : Matrix n n K) (lam : K) (h : M = lam • (1 : Matrix n n K))
    {k : ℕ} (hk : 1 ≤ k) : nu M lam k = Fintype.card n := by
  rw [nu, h, sub_self, zero_pow (by omega)]
  have : (0 : Matrix n n K).mulVecLin = 0 := by ext; simp
  rw [this, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- The kernel of `λ - M` is the eigenspace `ν_1`. -/
theorem nu_one_eq (M : Matrix n n K) (lam : K) :
    finrank K (LinearMap.ker (lam • (1 : Matrix n n K) - M).mulVecLin) = nu M lam 1 := by
  rw [nu, pow_one, show lam • (1 : Matrix n n K) - M = -(M - lam • 1) by abel]
  have : (-(M - lam • (1 : Matrix n n K))).mulVecLin = -(M - lam • (1 : Matrix n n K)).mulVecLin :=
    LinearMap.ext fun v => by simp [Matrix.neg_mulVec]
  rw [this, LinearMap.ker_neg]

/-- A line as kernel: certify `dim ker A = 1` from an explicit spanning vector. -/
theorem finrank_ker_eq_one_of (A : Matrix n n K) {u : n → K} (hu : u ≠ 0) (hAu : A *ᵥ u = 0)
    (hall : ∀ v, A *ᵥ v = 0 → ∃ c : K, v = c • u) :
    finrank K (LinearMap.ker A.mulVecLin) = 1 := by
  have : LinearMap.ker A.mulVecLin = K ∙ u := by
    apply le_antisymm
    · intro v hv
      obtain ⟨c, rfl⟩ := hall v hv
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hAu
  rw [this, finrank_span_singleton hu]

end Weyr

section Blocks

variable {K : Type*} [Field K] {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
  [DecidableEq p]

theorem mulVec_fromBlocks_eq_zero_iff (X : Matrix m m K) (Y : Matrix p p K) (v : m ⊕ p → K) :
    fromBlocks X 0 0 Y *ᵥ v = 0 ↔ X *ᵥ (v ∘ Sum.inl) = 0 ∧ Y *ᵥ (v ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    funext i
    cases i with
    | inl i => simpa using congrFun h1 i
    | inr i => simpa using congrFun h2 i

/-- Kernels of block-diagonal matrices add up. -/
theorem finrank_ker_fromBlocks (X : Matrix m m K) (Y : Matrix p p K) :
    finrank K (LinearMap.ker (fromBlocks X 0 0 Y).mulVecLin) =
      finrank K (LinearMap.ker X.mulVecLin) + finrank K (LinearMap.ker Y.mulVecLin) := by
  have hmem : ∀ v : LinearMap.ker (fromBlocks X 0 0 Y).mulVecLin,
      X *ᵥ ((v : m ⊕ p → K) ∘ Sum.inl) = 0 ∧ Y *ᵥ ((v : m ⊕ p → K) ∘ Sum.inr) = 0 :=
    fun v => (mulVec_fromBlocks_eq_zero_iff X Y _).1 v.2
  let e : LinearMap.ker (fromBlocks X 0 0 Y).mulVecLin ≃ₗ[K]
      LinearMap.ker X.mulVecLin × LinearMap.ker Y.mulVecLin :=
    { toFun := fun v => (⟨(v : m ⊕ p → K) ∘ Sum.inl, (hmem v).1⟩,
        ⟨(v : m ⊕ p → K) ∘ Sum.inr, (hmem v).2⟩)
      invFun := fun w => ⟨Sum.elim (w.1 : m → K) (w.2 : p → K),
        (mulVec_fromBlocks_eq_zero_iff X Y _).2 ⟨w.1.2, w.2.2⟩⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        cases i <;> rfl
      right_inv := fun w => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

theorem fromBlocks_sub_smul_one (X : Matrix m m K) (Y : Matrix p p K) (lam : K) :
    fromBlocks X 0 0 Y - lam • (1 : Matrix (m ⊕ p) (m ⊕ p) K) =
      fromBlocks (X - lam • 1) 0 0 (Y - lam • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul]
  ext (i | i) (j | j) <;> simp

theorem fromBlocks_pow (X : Matrix m m K) (Y : Matrix p p K) (k : ℕ) :
    fromBlocks X 0 0 Y ^ k = fromBlocks (X ^ k) 0 0 (Y ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

/-- **Block additivity of nullities.** -/
theorem nu_fromBlocks (X : Matrix m m K) (Y : Matrix p p K) (lam : K) (k : ℕ) :
    nu (fromBlocks X 0 0 Y) lam k = nu X lam k + nu Y lam k := by
  rw [nu, fromBlocks_sub_smul_one, fromBlocks_pow, finrank_ker_fromBlocks]; rfl

end Blocks

section Discriminant

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem natDegree_derivative_of_monic {g : R[X]} (hg : g.Monic) (hd : 0 < g.natDegree) :
    (derivative g).natDegree = g.natDegree - 1 := by
  apply le_antisymm (natDegree_derivative_le g)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hd, hg.coeff_natDegree, one_mul]
  have : (g.natDegree : R) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [show ((g.natDegree - 1 : ℕ) : R) + 1 = (g.natDegree : R) by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]]
  exact this

theorem two_mul_div_two_aux (d : ℕ) (hd : 0 < d) : (d + 1) * d / 2 = d * (d - 1) / 2 + d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [show (e + 1 + 1) * (e + 1) = (e + 1) * e + 2 * (e + 1) by ring, Nat.add_mul_div_left _ _
    two_pos, Nat.add_sub_cancel]

/-- **Discriminant of a product with a linear factor.**
`disc ((X - a) g) = g(a)² disc g` for monic `g` of positive degree. -/
theorem discr_X_sub_C_mul (a : R) {g : R[X]} (hg : g.Monic) (hd : 0 < g.natDegree) :
    Polynomial.discr ((X - C a) * g) = g.eval a ^ 2 * Polynomial.discr g := by
  set d := g.natDegree with hdd
  set f := (X - C a) * g with hf
  have hfm : f.Monic := (monic_X_sub_C a).mul hg
  have hfd : f.natDegree = d + 1 := by
    rw [hf, natDegree_mul (X_sub_C_ne_zero a) hg.ne_zero, natDegree_X_sub_C, add_comm]
  have hder : derivative f = (X - C a) * derivative g + g * 1 := by
    rw [hf, derivative_mul]; simp; ring
  have hg'd := natDegree_derivative_of_monic hg hd
  have hf'le : (derivative f).natDegree ≤ d := by
    have := natDegree_derivative_le f; rw [hfd] at this; omega
  -- resultant of `f` with its derivative
  have h1 := resultant_deriv (f := f) (by rw [degree_eq_natDegree hfm.ne_zero, hfd]; exact_mod_cast Nat.succ_pos d)
  rw [hfd, hfm.leadingCoeff, mul_one, Nat.add_sub_cancel] at h1
  have h2 := resultant_mul_left (X - C a) g (derivative f) d hf'le
  rw [natDegree_X_sub_C, ← hdd, add_comm 1 d] at h2
  have h3 : resultant (X - C a) (derivative f) 1 d = g.eval a := by
    rw [resultant_X_sub_C_left _ _ _ hf'le, hder]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add, mul_one]
  have h4 : resultant g (derivative f) d d = resultant g ((X - C a) * derivative g) d d := by
    rw [hder]
    exact resultant_add_mul_right g ((X - C a) * derivative g) 1 d d (by simp) le_rfl
  have h5 := resultant_mul_right g (X - C a) (derivative g) d le_rfl
  rw [natDegree_X_sub_C, hg'd, ← hdd, show 1 + (d - 1) = d by omega] at h5
  have h6 : resultant g (X - C a) d 1 = (-1) ^ d * g.eval a := resultant_X_sub_C_right g d a le_rfl
  have h7 := resultant_deriv (f := g) (by rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hd)
  rw [hg.leadingCoeff, mul_one, ← hdd] at h7
  have key : (-1 : R) ^ ((d + 1) * d / 2) * Polynomial.discr f =
      (-1) ^ ((d + 1) * d / 2) * (g.eval a ^ 2 * Polynomial.discr g) := by
    rw [← h1, h2, h3, h4, h5, h6, h7, two_mul_div_two_aux d hd, pow_add]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) key

end Discriminant

section Example

/-! ### The rational pencil -/

variable {R : Type*} [CommRing R]

/-- The companion block of `λ³ - 3μλ - 2μ`. -/
def comp3 (mu : R) : Matrix (Fin 3) (Fin 3) R := !![0, 0, 2 * mu; 1, 0, 3 * mu; 0, 1, 0]

/-- The constant part `A₀` of the pencil. -/
def A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R := fromBlocks (comp3 0) 0 0 !![-4]

/-- The linear part `A₁` of the pencil. -/
def A1 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R :=
  fromBlocks !![0, 0, 2; 0, 0, 3; 0, 0, 0] 0 0 !![1]

theorem A0_add_smul_A1 (mu : R) :
    A0 + mu • A1 = fromBlocks (comp3 mu) 0 0 !![mu - 4] := by
  rw [A0, A1, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [comp3] <;> ring
  · simp
  · simp
  · ext i j; fin_cases i; fin_cases j; simp; ring

theorem charpoly_comp3 (mu : R) :
    (comp3 mu).charpoly = X ^ 3 - C (3 * mu) * X - C (2 * mu) := by
  rw [charpoly, det_fin_three]
  simp [charmatrix_apply, comp3, diagonal]
  ring

theorem charpoly_one (a : R) : (!![a] : Matrix (Fin 1) (Fin 1) R).charpoly = X - C a := by
  rw [charpoly, det_fin_one]; simp [charmatrix_apply]

/-- The cubic factor `λ³ - 3μλ - 2μ` over `ℚ[μ]`. -/
noncomputable def cubicG : ℚ[X][X] := X ^ 3 - C (3 * X) * X - C (2 * X)

/-- The characteristic polynomial of the pencil over `ℚ[μ]`. -/
noncomputable def charP : ℚ[X][X] := (X - C (X - 4)) * cubicG

/-- The pencil over `ℚ[μ]` has characteristic polynomial `(λ - μ + 4)(λ³ - 3μλ - 2μ)`. -/
theorem charpoly_pencil :
    (fromBlocks (comp3 (X : ℚ[X])) 0 0 !![X - 4]).charpoly = charP := by
  rw [charpoly_fromBlocks_zero₁₂, charpoly_comp3, charpoly_one, charP, cubicG, mul_comm]

theorem cubicG_monic : cubicG.Monic := by
  unfold cubicG; monicity!

theorem cubicG_natDegree : cubicG.natDegree = 3 := by
  unfold cubicG; compute_degree!

theorem discr_cubicG : Polynomial.discr cubicG = 108 * X ^ 3 - 108 * X ^ 2 := by
  rw [discr_of_degree_eq_three (by unfold cubicG; compute_degree!)]
  simp [cubicG, coeff_X, coeff_C, coeff_X_pow, coeff_C_mul_X]
  ring

/-- **The discriminant.** `Δ(μ) = 108 μ² (μ - 1)(μ - 2)² (μ² - 13μ + 32)²`. -/
theorem discr_charP :
    Polynomial.discr charP = 108 * X ^ 2 * (X - 1) * (X - 2) ^ 2 * (X ^ 2 - 13 * X + 32) ^ 2 := by
  rw [charP, discr_X_sub_C_mul _ cubicG_monic (by rw [cubicG_natDegree]; norm_num),
    discr_cubicG]
  simp [cubicG]
  ring

theorem discr_charP_ne_zero : Polynomial.discr charP ≠ 0 := by
  rw [discr_charP]
  intro h
  have := congrArg (eval 3) h
  norm_num at this

/-- `μ = 0` is a double root of the discriminant. -/
theorem rootMultiplicity_zero_discr : rootMultiplicity 0 (Polynomial.discr charP) = 2 := by
  have h : Polynomial.discr charP = (108 * (X - 1) * (X - 2) ^ 2 * (X ^ 2 - 13 * X + 32) ^ 2) *
      (X - C 0) ^ 2 := by rw [discr_charP]; simp; ring
  have hq : (108 * (X - 1) * (X - 2) ^ 2 * (X ^ 2 - 13 * X + 32) ^ 2 : ℚ[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; norm_num at this
  rw [h, rootMultiplicity_mul_X_sub_C_pow hq, rootMultiplicity_eq_zero]
  norm_num [IsRoot]

/-- `μ = 2` is a double root of the discriminant. -/
theorem rootMultiplicity_two_discr : rootMultiplicity 2 (Polynomial.discr charP) = 2 := by
  have h : Polynomial.discr charP = (108 * X ^ 2 * (X - 1) * (X ^ 2 - 13 * X + 32) ^ 2) *
      (X - C 2) ^ 2 := by rw [discr_charP, map_ofNat C 2]; ring
  have hq : (108 * X ^ 2 * (X - 1) * (X ^ 2 - 13 * X + 32) ^ 2 : ℚ[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 3) h0; norm_num at this
  rw [h, rootMultiplicity_mul_X_sub_C_pow hq, rootMultiplicity_eq_zero]
  simp [IsRoot]; norm_num

/-- The characteristic function of the rational pencil. -/
theorem det_pencil (lam mu : ℚ) :
    det (lam • (1 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) - (A0 + mu • A1)) =
      (lam - mu + 4) * (lam ^ 3 - 3 * mu * lam - 2 * mu) := by
  rw [A0_add_smul_A1, ← fromBlocks_one, fromBlocks_smul]
  rw [show fromBlocks (lam • (1 : Matrix (Fin 3) (Fin 3) ℚ)) (lam • 0) (lam • 0)
      (lam • (1 : Matrix (Fin 1) (Fin 1) ℚ)) - fromBlocks (comp3 mu) 0 0 !![mu - 4] =
      fromBlocks (lam • 1 - comp3 mu) 0 0 (lam • 1 - !![mu - 4]) by
    ext (i | i) (j | j) <;> simp]
  rw [det_fromBlocks_zero₁₂, det_fin_three, det_fin_one]
  simp [comp3, one_apply]
  ring

/-- The pencil polynomial in `μ` at fixed `λ`. -/
theorem muPoly_pencil (lam : ℚ) :
    muPoly (A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) A1 lam =
      (C (lam + 4) - X) * (C (lam ^ 3) - C (3 * lam) * X - 2 * X) := by
  apply Polynomial.funext
  intro mu
  rw [eval_muPoly, det_pencil]
  simp
  ring

/-- `∂_μ P(0, 0) = -8`. -/
theorem dmuP_zero_zero : dmuP (A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) A1 0 0 = -8 := by
  rw [dmuP, muPoly_pencil]
  simp [derivative_mul]
  norm_num

/-- The nilpotent companion block at `μ = 0`. -/
theorem comp3_zero_pow_three : (comp3 (0 : ℚ) - (0 : ℚ) • 1) ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comp3, pow_succ, mul_apply, Fin.sum_univ_three]

theorem nu_comp3_zero_one : nu (comp3 (0 : ℚ)) 0 1 = 1 := by
  rw [nu, pow_one]
  apply finrank_ker_eq_one_of _ (u := ![0, 0, 1])
  · intro h; have := congrFun h 2; simp at this
  · ext i; fin_cases i <;> simp [comp3, mulVec, dotProduct, Fin.sum_univ_three]
  · intro v hv
    have h0 := congrFun hv 1
    have h1 := congrFun hv 2
    simp [comp3, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i <;> simp [h0, h1]

theorem algMult_comp3_zero : algMult (comp3 (0 : ℚ)) 0 = 3 := by
  rw [algMult, Fintype.card_fin, nu, comp3_zero_pow_three]
  have : (0 : Matrix (Fin 3) (Fin 3) ℚ).mulVecLin = 0 := by ext; simp
  rw [this, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem nu_comp3_zero (k : ℕ) (hk : k ≤ 3) : nu (comp3 (0 : ℚ)) 0 k = k :=
  (ep_classify _ _ (by norm_num) algMult_comp3_zero).1 nu_comp3_zero_one k hk

theorem nu_minus_four (k : ℕ) : nu (!![-4] : Matrix (Fin 1) (Fin 1) ℚ) 0 k = 0 := by
  apply nu_eq_zero_of_det_ne_zero
  rw [det_fin_one]; simp

/-- The nullity sequence of the pencil at `(μ, λ) = (0, 0)`: `1, 2, 3`. -/
theorem nu_pencil_zero (k : ℕ) (hk : k ≤ 3) :
    nu ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (0 : ℚ) • A1) 0 k = k := by
  rw [A0_add_smul_A1, nu_fromBlocks, nu_comp3_zero k hk, show ((0 : ℚ) - 4) = -4 by norm_num,
    nu_minus_four, add_zero]

/-- At `(0, 0)` the eigenvalue has algebraic multiplicity three. -/
theorem algMult_pencil_zero :
    algMult ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (0 : ℚ) • A1) 0 = 3 := by
  rw [algMult, A0_add_smul_A1, nu_fromBlocks, show ((0 : ℚ) - 4) = -4 by norm_num,
    nu_minus_four, add_zero, nu_eq_nu_card _ _ (by simp), Fintype.card_fin, nu_comp3_zero 3 le_rfl]

/-- The shifted companion block at `(μ, λ) = (2, -2)`. -/
theorem comp3_two_shift :
    comp3 (2 : ℚ) - (-2 : ℚ) • 1 = !![2, 0, 4; 1, 2, 6; 0, 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [comp3, one_apply] <;> norm_num

theorem nu_comp3_two_one : nu (comp3 (2 : ℚ)) (-2) 1 = 1 := by
  rw [nu, pow_one, comp3_two_shift]
  apply finrank_ker_eq_one_of _ (u := ![-2, -2, 1])
  · intro h; have := congrFun h 2; simp at this
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro v hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith

theorem nu_comp3_two_two : nu (comp3 (2 : ℚ)) (-2) 2 = 1 := by
  rw [nu, comp3_two_shift]
  have hsq : (!![2, 0, 4; 1, 2, 6; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℚ) ^ 2 =
      !![4, 4, 16; 4, 10, 28; 1, 4, 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [hsq]
  apply finrank_ker_eq_one_of _ (u := ![-2, -2, 1])
  · intro h; have := congrFun h 2; simp at this
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro v hv
    have h0 := congrFun hv 0
    have h2 := congrFun hv 2
    simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith

theorem nu_minus_two {k : ℕ} (hk : 1 ≤ k) :
    nu (!![(2 : ℚ) - 4] : Matrix (Fin 1) (Fin 1) ℚ) (-2) k = 1 := by
  rw [nu_eq_card_of_eq_smul _ _ ?_ hk, Fintype.card_fin]
  ext i j; fin_cases i; fin_cases j; simp; norm_num

/-- The nullity sequence of the pencil at `(μ, λ) = (2, -2)`: `2, 2`. -/
theorem nu_pencil_two_one :
    nu ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (2 : ℚ) • A1) (-2) 1 = 2 := by
  rw [A0_add_smul_A1, nu_fromBlocks, nu_comp3_two_one, nu_minus_two le_rfl]

theorem nu_pencil_two_two :
    nu ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (2 : ℚ) • A1) (-2) 2 = 2 := by
  rw [A0_add_smul_A1, nu_fromBlocks, nu_comp3_two_two, nu_minus_two (by norm_num)]

theorem algMult_pencil_two :
    algMult ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (2 : ℚ) • A1) (-2) = 2 := by
  rw [algMult_eq_of_nu_one_eq_nu_two _ _ (by rw [nu_pencil_two_one, nu_pencil_two_two]),
    nu_pencil_two_one]

/-- `∂_μ P(-2, 2) = 0`, as forced by the two-dimensional eigenspace. -/
theorem dmuP_two : dmuP (A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) A1 (-2) 2 = 0 := by
  apply dmuP_eq_zero_of_two_le
  rw [nu_one_eq, nu_pencil_two_one]

/-- **Discriminant multiplicity non-identifiability.** `μ = 0` and `μ = 2` are both double
roots of `Δ`, but `(0, 0)` is a third-order exceptional point (`ν = 1, 2, 3`,
`∂_μ P = -8`) while `(2, -2)` is a semisimple double eigenvalue (`ν_1 = ν_2 = 2`,
`∂_μ P = 0`). -/
theorem discriminant_ambiguity :
    rootMultiplicity 0 (Polynomial.discr charP) = 2 ∧ rootMultiplicity 2 (Polynomial.discr charP) = 2 ∧
    (nu ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (0 : ℚ) • A1) 0 1 = 1 ∧
      algMult ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (0 : ℚ) • A1) 0 = 3 ∧
      dmuP (A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) A1 0 0 = -8) ∧
    (nu ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (2 : ℚ) • A1) (-2) 1 = 2 ∧
      algMult ((A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) + (2 : ℚ) • A1) (-2) = 2 ∧
      dmuP (A0 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℚ) A1 (-2) 2 = 0) :=
  ⟨rootMultiplicity_zero_discr, rootMultiplicity_two_discr,
    ⟨nu_pencil_zero 1 (by norm_num), algMult_pencil_zero, dmuP_zero_zero⟩,
    ⟨nu_pencil_two_one, algMult_pencil_two, dmuP_two⟩⟩

end Example

end ExceptionalPointsExact.DiscriminantAmbiguityAndWeyrNilpotentClassifier
