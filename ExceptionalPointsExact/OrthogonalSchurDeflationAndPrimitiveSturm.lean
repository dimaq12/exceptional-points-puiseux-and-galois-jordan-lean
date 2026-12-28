import Mathlib

/-!
# Orthonormal deflation and positive-scale invariance of sign variations

The unit-column eigenvector matrix of `J₂(0) + ε E₂₁` has Frobenius condition number
`(1 + ε)/√ε`, which tends to infinity as `ε → 0⁺`. An isometry `Q` onto an invariant
subspace on which `A - λ` is nilpotent represents `A` as `λ I + N` with `N` nilpotent and
`Q* Q = I`.

Sign variations of a list are unchanged by positive rescaling of its entries and by a
global sign change, and the set of gains `k` for which `B + k A` stays positive on a set
is convex and downward closed when `B` itself is positive.
-/

open Matrix Filter Topology

namespace ExceptionalPointsExact.OrthogonalSchurDeflationAndPrimitiveSturm

section Eigenbasis

/-- The Frobenius norm of a real `2 × 2` matrix. -/
noncomputable def frob (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, M i j ^ 2)

/-- The perturbed Jordan block `J₂(0) + ε E₂₁`. -/
def Jeps (eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; eps, 0]

/-- The unit-column eigenvector matrix. -/
noncomputable def Veps (eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt (1 + eps)) • !![1, 1; Real.sqrt eps, -Real.sqrt eps]

/-- Its inverse. -/
noncomputable def VepsInv (eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (1 + eps) / (2 * Real.sqrt eps)) • !![Real.sqrt eps, 1; Real.sqrt eps, -1]

/-- The columns of `V_ε` are eigenvectors for `±√ε`. -/
theorem Jeps_mul_Veps {eps : ℝ} (he : 0 ≤ eps) :
    Jeps eps * Veps eps = Veps eps * !![Real.sqrt eps, 0; 0, -Real.sqrt eps] := by
  have hs := Real.sq_sqrt he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jeps, Veps, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals (ring_nf; try simp only [hs]; try ring_nf)

theorem Veps_mul_VepsInv {eps : ℝ} (he : 0 < eps) : Veps eps * VepsInv eps = 1 := by
  have hs := Real.sq_sqrt he.le
  have hs0 : 0 < Real.sqrt eps := Real.sqrt_pos.2 he
  have h1 : 0 < Real.sqrt (1 + eps) := Real.sqrt_pos.2 (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Veps, VepsInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> nlinarith [hs]

theorem sum_sq_Veps {eps : ℝ} (he : 0 ≤ eps) : ∑ i, ∑ j, Veps eps i j ^ 2 = 2 := by
  have hs := Real.sq_sqrt he
  have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + eps)
  have h1' : 0 < Real.sqrt (1 + eps) := Real.sqrt_pos.2 (by linarith)
  simp [Veps, Fin.sum_univ_two, mul_pow, div_pow, hs, h1]
  field_simp
  ring

theorem sum_sq_VepsInv {eps : ℝ} (he : 0 < eps) :
    ∑ i, ∑ j, VepsInv eps i j ^ 2 = (1 + eps) ^ 2 / (2 * eps) := by
  have hs := Real.sq_sqrt he.le
  have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + eps)
  have hs0 : 0 < Real.sqrt eps := Real.sqrt_pos.2 he
  simp [VepsInv, Fin.sum_univ_two, mul_pow, div_pow, hs, h1]
  field_simp
  ring

/-- `‖V_ε‖_F = √2`. -/
theorem frob_Veps {eps : ℝ} (he : 0 ≤ eps) : frob (Veps eps) = Real.sqrt 2 := by
  rw [frob, sum_sq_Veps he]

/-- **Eigenvector condition blow-up.** `‖V_ε‖_F ‖V_ε⁻¹‖_F = (1 + ε)/√ε`. -/
theorem frob_mul_frob {eps : ℝ} (he : 0 < eps) :
    frob (Veps eps) * frob (VepsInv eps) = (1 + eps) / Real.sqrt eps := by
  rw [frob, frob, sum_sq_Veps he.le, sum_sq_VepsInv he, ← Real.sqrt_mul (by norm_num)]
  rw [show (2 : ℝ) * ((1 + eps) ^ 2 / (2 * eps)) = (1 + eps) ^ 2 / eps by field_simp,
    Real.sqrt_div' _ he.le, Real.sqrt_sq (by linarith)]

theorem frob_mul_frob_ge {eps : ℝ} (he : 0 < eps) :
    1 / Real.sqrt eps ≤ frob (Veps eps) * frob (VepsInv eps) := by
  rw [frob_mul_frob he]
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem tendsto_inv_sqrt :
    Tendsto (fun eps : ℝ => 1 / Real.sqrt eps) (𝓝[>] 0) atTop := by
  have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.2 hx
  have := tendsto_inv_nhdsGT_zero.comp h1
  simp only [one_div]
  exact this

/-- **Diverging eigenvector conditioning** as `ε → 0⁺`. -/
theorem tendsto_frob_mul_frob :
    Tendsto (fun eps : ℝ => frob (Veps eps) * frob (VepsInv eps)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_inv_sqrt
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact frob_mul_frob_ge hx

end Eigenbasis

section Deflation

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open ContinuousLinearMap
open scoped InnerProductSpace

/-- A linear isometry satisfies `Q* Q = I`. -/
theorem adjoint_comp_isometry (Q : F →ₗᵢ[𝕜] E) :
    adjoint Q.toContinuousLinearMap ∘L Q.toContinuousLinearMap = 1 := by
  ext x
  apply ext_inner_right 𝕜
  intro y
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_left, ContinuousLinearMap.one_apply]
  exact Q.inner_map_map x y

/-- An operator with `Q* Q = I` preserves norms. -/
theorem norm_apply_of_adjoint_comp (Q : F →L[𝕜] E) (hQ : adjoint Q ∘L Q = 1) (x : F) :
    ‖Q x‖ = ‖x‖ := by
  have h : (⟪Q x, Q x⟫_𝕜) = ⟪x, x⟫_𝕜 := by
    rw [← adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hQ, ContinuousLinearMap.one_apply]
  rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜, h]

/-- **`κ₂(Q) = 1`.** An operator with `Q* Q = I` has norm at most one. -/
theorem opNorm_le_one_of_adjoint_comp (Q : F →L[𝕜] E) (hQ : adjoint Q ∘L Q = 1) : ‖Q‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by rw [norm_apply_of_adjoint_comp Q hQ, one_mul]

/-- Every finite-dimensional subspace has an isometric parametrisation by
`EuclideanSpace 𝕜 (Fin q)`. -/
theorem exists_isometry_onto (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    ∃ Q : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 U)) →ₗᵢ[𝕜] E,
      LinearMap.range Q.toLinearMap = U := by
  refine ⟨U.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 U).repr.symm.toLinearIsometry, ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ((stdOrthonormalBasis 𝕜 U).repr.symm x).2
  · intro u hu
    refine ⟨(stdOrthonormalBasis 𝕜 U).repr ⟨u, hu⟩, ?_⟩
    simp

/-- **Compressed powers.** If `Q* Q = I` and the range of `Q` is invariant under `B`, then
`(Q* B Q)^k = Q* B^k Q`. -/
theorem compress_pow (Q : F →L[𝕜] E) (hQ : adjoint Q ∘L Q = 1) (B : E →L[𝕜] E)
    (hinv : ∀ x, ∃ z, B (Q x) = Q z) (k : ℕ) :
    (adjoint Q ∘L B ∘L Q) ^ k = adjoint Q ∘L (B ^ k) ∘L Q := by
  have hQx : ∀ x, adjoint Q (Q x) = x := fun x => by
    simpa using DFunLike.congr_fun hQ x
  induction k with
  | zero => rw [pow_zero, pow_zero]; ext x; simp [hQx]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    obtain ⟨z, hz⟩ := hinv x
    rw [hz, hQx]

/-- **Orthonormal block reduction.** If `Q* Q = I`, the range of `Q` is invariant under `A`,
and `(A - λ)^q` vanishes on that range, then `Q* A Q = λ I + N` with `N = Q* (A - λ) Q`
nilpotent of index at most `q`. -/
theorem orthonormal_block_reduction (Q : F →L[𝕜] E) (hQ : adjoint Q ∘L Q = 1)
    (A : E →L[𝕜] E) (lam : 𝕜) (hinv : ∀ x, ∃ z, A (Q x) = Q z) (q : ℕ)
    (hnil : ∀ x, ((A - lam • 1) ^ q) (Q x) = 0) :
    adjoint Q ∘L A ∘L Q = lam • 1 + adjoint Q ∘L (A - lam • 1) ∘L Q ∧
      (adjoint Q ∘L (A - lam • 1) ∘L Q) ^ q = 0 := by
  have hQx : ∀ x, adjoint Q (Q x) = x := fun x => by
    simpa using DFunLike.congr_fun hQ x
  constructor
  · ext x; simp [hQx]
  · have hinvB : ∀ x, ∃ z, (A - lam • 1) (Q x) = Q z := fun x => by
      obtain ⟨z, hz⟩ := hinv x
      exact ⟨z - lam • x, by simp [hz, map_sub, map_smul]⟩
    rw [compress_pow Q hQ _ hinvB]
    ext x
    simp [hnil x]

end Deflation

section SignVariations

/-- Sign changes in a list of nonzero signs. -/
def svSigns : List SignType → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = b then 0 else 1) + svSigns (b :: l)

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The number of sign variations of a list, zeros dropped. -/
def signVariations (l : List R) : ℕ := svSigns ((l.map SignType.sign).filter (· ≠ 0))

/-- Sign variations only see the sign pattern. -/
theorem signVariations_congr {l₁ l₂ : List R} (h : l₁.map SignType.sign = l₂.map SignType.sign) :
    signVariations l₁ = signVariations l₂ := by
  rw [signVariations, signVariations, h]

theorem map_sign_zipWith_mul {cs xs : List R} (hlen : cs.length = xs.length)
    (hpos : ∀ c ∈ cs, 0 < c) :
    (List.zipWith (· * ·) cs xs).map SignType.sign = xs.map SignType.sign := by
  induction cs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (by simpa using hlen) (fun c' hc' => hpos c' (List.mem_cons_of_mem _ hc'))⟩
      rw [sign_mul, sign_pos (hpos c (List.mem_cons_self)), one_mul]

/-- **Positive-scale invariance.** `V[c₀x₀, …, c_mx_m] = V[x₀, …, x_m]` for `c_i > 0`. -/
theorem signVariations_zipWith_mul {cs xs : List R} (hlen : cs.length = xs.length)
    (hpos : ∀ c ∈ cs, 0 < c) :
    signVariations (List.zipWith (· * ·) cs xs) = signVariations xs :=
  signVariations_congr (map_sign_zipWith_mul hlen hpos)

/-- Uniform positive scaling, as when positive content is stripped from a remainder. -/
theorem signVariations_map_mul {c : R} (hc : 0 < c) (xs : List R) :
    signVariations (xs.map (c * ·)) = signVariations xs := by
  apply signVariations_congr
  simp [List.map_map, Function.comp_def, sign_mul, sign_pos hc]

theorem svSigns_map_neg (l : List SignType) : svSigns (l.map Neg.neg) = svSigns l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, svSigns] at ih ⊢
      rw [ih]; simp only [neg_inj]

/-- A global sign change does not alter the count. -/
theorem signVariations_map_neg (xs : List R) :
    signVariations (xs.map Neg.neg) = signVariations xs := by
  rw [signVariations, signVariations, List.map_map]
  have : (SignType.sign ∘ Neg.neg : R → SignType) = Neg.neg ∘ SignType.sign := by
    funext x; simp [Left.sign_neg]
  rw [this, ← List.map_map, List.filter_map]
  have hf : ((fun s : SignType => decide (s ≠ 0)) ∘ Neg.neg) = fun s => decide (s ≠ 0) := by
    funext s; simp
  rw [hf, svSigns_map_neg]

theorem svSigns_le (l : List SignType) : svSigns l ≤ l.length - 1 := by
  induction l with
  | nil => simp [svSigns]
  | cons a l ih =>
    cases l with
    | nil => simp [svSigns]
    | cons b l =>
      simp only [svSigns, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- At most `m` variations among `m + 1` entries. -/
theorem signVariations_le (xs : List R) : signVariations xs ≤ xs.length - 1 := by
  rw [signVariations]
  refine (svSigns_le _).trans ?_
  have := List.length_filter_le (fun s : SignType => decide (s ≠ 0)) (xs.map SignType.sign)
  rw [List.length_map] at this
  omega

end SignVariations

section Tsypkin

variable {α : Type*}

/-- `k` keeps `B + k A` positive on `S`. -/
def IsShield (S : Set α) (A B : α → ℝ) (k : ℝ) : Prop := ∀ u ∈ S, 0 < B u + k * A u

/-- **Convexity of the positivity family.** -/
theorem isShield_convex (S : Set α) (A B : α → ℝ) {k₁ k₂ t : ℝ} (h₁ : IsShield S A B k₁)
    (h₂ : IsShield S A B k₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsShield S A B (t * k₁ + (1 - t) * k₂) := by
  intro u hu
  have e : B u + (t * k₁ + (1 - t) * k₂) * A u =
      t * (B u + k₁ * A u) + (1 - t) * (B u + k₂ * A u) := by ring
  rw [e]
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h; simpa using h₂ u hu
  · have := h₁ u hu
    have := h₂ u hu
    nlinarith

/-- **Downward closure.** If `B > 0` on `S` and `k₁` is a shield, every `k ∈ [0, k₁]` is. -/
theorem isShield_of_le (S : Set α) (A B : α → ℝ) (hB : ∀ u ∈ S, 0 < B u) {k k₁ : ℝ}
    (h₁ : IsShield S A B k₁) (hk0 : 0 ≤ k) (hk : k ≤ k₁) : IsShield S A B k := by
  rcases eq_or_lt_of_le (hk0.trans hk) with h | h
  · have : k = 0 := by linarith
    subst this
    intro u hu; simpa using hB u hu
  · have h0 : IsShield S A B 0 := fun u hu => by simpa using hB u hu
    have := isShield_convex S A B h₁ h0 (div_nonneg hk0 h.le) (div_le_one_of_le₀ hk h.le)
    have e : k / k₁ * k₁ + (1 - k / k₁) * 0 = k := by field_simp; ring
    rwa [e] at this

/-- **Exact bisection.** Shields form an initial segment of `[0, ∞)`: if `k_lo` is a shield
and `k_hi` is not, every shield in `[0, ∞)` lies below `k_hi`. -/
theorem lt_of_isShield_not (S : Set α) (A B : α → ℝ) (hB : ∀ u ∈ S, 0 < B u) {k k_hi : ℝ}
    (hk : IsShield S A B k) (hk0 : 0 ≤ k) (hhi : ¬ IsShield S A B k_hi) (hhi0 : 0 ≤ k_hi) :
    k < k_hi := by
  by_contra h
  push_neg at h
  exact hhi (isShield_of_le S A B hB hk hhi0 h)

end Tsypkin

end ExceptionalPointsExact.OrthogonalSchurDeflationAndPrimitiveSturm
