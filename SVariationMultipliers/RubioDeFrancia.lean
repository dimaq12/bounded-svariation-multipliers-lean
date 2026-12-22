import SVariationMultipliers.Packets

/-!
# A Hausdorff-Young type estimate from the vector-valued Rubio de Francia inequality
-/

open scoped ENNReal BigOperators SchwartzMap
open MeasureTheory

namespace SVariationMultipliers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The frequency restriction to the set `I`. -/
noncomputable def freqProj (I : Set ℝ) (f : 𝓢(ℝ, X)) : ℝ → X :=
  mulOp (I.indicator fun _ => ContinuousLinearMap.id ℂ X) f

/-- The vector-valued Littlewood-Paley-Rubio de Francia inequality with exponents `P` and `q` for
finite families of disjoint intervals. -/
def RubioDeFranciaBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (P q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, (I i).OrdConnected) →
    Pairwise (Function.onFun Disjoint I) → ∀ f : 𝓢(ℝ, X),
      (∫⁻ x, (∑ i, ‖freqProj (I i) f x‖ₑ ^ q) ^ (P / q)) ^ (1 / P) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ P) ^ (1 / P)

theorem exists_profile_bound {P : ℝ} (hP : 1 ≤ P) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, ‖profile x‖ ^ P ≤ A * (1 + x ^ 2)⁻¹ := by
  obtain ⟨C0, h0⟩ := profile.decay 0 0
  obtain ⟨C2, h2⟩ := profile.decay 2 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h0 h2
  have hP0 : 0 < P := by linarith
  set B := max (C0 + C2) 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨B ^ P, by positivity, fun x => ?_⟩
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h3 : ‖profile x‖ ≤ B * (1 + x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx]
    have h4 := h2.2 x
    rw [Real.norm_eq_abs, sq_abs] at h4
    linarith [h0.2 x, le_max_left (C0 + C2) 1]
  refine (Real.rpow_le_rpow (norm_nonneg _) h3 hP0.le).trans ?_
  rw [Real.mul_rpow hB.le (by positivity)]
  gcongr
  have h5 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  calc ((1 + x ^ 2)⁻¹) ^ P ≤ ((1 + x ^ 2)⁻¹) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h5 hP
    _ = _ := Real.rpow_one _

theorem summable_int_inv : Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  by_cases h : k = 0
  · simp [h]
  · have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    simp only [h, if_false, add_zero, one_div]
    gcongr; linarith

/-- The line is the union of the translates of the unit interval. -/
theorem lintegral_eq_tsum_unit (H : ℝ → ℝ≥0∞) :
    ∫⁻ x, H x = ∑' k : ℤ, ∫⁻ t in Set.Ico (0 : ℝ) 1, H (t + k) := by
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
    lintegral_iUnion (fun _ => measurableSet_Ico) (Set.pairwise_disjoint_Ico_intCast ℝ)]
  refine tsum_congr fun k => ?_
  have h := (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (k : ℝ)) H (Set.Ico (k : ℝ) (k + 1))
  have hs : (fun x : ℝ => x + k) ⁻¹' Set.Ico (k : ℝ) (k + 1) = Set.Ico 0 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hs] at h
  exact h.symm

/-- Integration of a periodic function against the profile. -/
theorem exists_periodic_bound {P : ℝ} (hP : 1 ≤ P) :
    ∃ A : ℝ, ∀ G : ℝ → ℝ≥0∞, Measurable G → (∀ t (k : ℤ), G (t + k) = G t) →
      ∫⁻ x, ‖profile x‖ₑ ^ P * G x ≤ ENNReal.ofReal A * ∫⁻ t in Set.Ico (0 : ℝ) 1, G t := by
  obtain ⟨A, hA, h⟩ := exists_profile_bound hP
  have hP0 : 0 < P := by linarith
  refine ⟨∑' k : ℤ, A * 3 * (1 + (k : ℝ) ^ 2)⁻¹, fun G hG hper => ?_⟩
  rw [lintegral_eq_tsum_unit, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_int_inv.mul_left _), ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul _ hG]
  refine setLIntegral_mono (hG.const_mul _) fun t ht => ?_
  rw [hper t k]
  gcongr
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le]
  refine ENNReal.ofReal_le_ofReal ((h _).trans ?_)
  rw [mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2.le
  nlinarith [sq_nonneg (2 * k + 3 * t)]

variable [CompleteSpace X]

/-- The vector-valued Rubio de Francia inequality implies a lower estimate of Hausdorff-Young type
for all trigonometric polynomials: the `ℓ^q`-norm of the coefficients is at most a constant times
the `L^P`-norm on the unit interval. -/
theorem rubioDeFrancia_coefficients {P q : ℝ} (hP : 1 ≤ P) (hq : 0 < q)
    (h : RubioDeFranciaBound X P q) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℤ) (v : Fin n → X), Function.Injective k →
      (∑ i, ‖v i‖ₑ ^ q) ^ (1 / q) ≤ ENNReal.ofReal C *
        (∫⁻ t in Set.Ico (0 : ℝ) 1, ‖∑ i, ex (k i * t) • v i‖ₑ ^ P) ^ (1 / P) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨A, hA⟩ := exists_periodic_bound hP
  have hP0 : 0 < P := by linarith
  set D : ℝ≥0∞ := (∫⁻ x, ‖profile x‖ₑ ^ P) ^ (1 / P) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [hD, ENNReal.rpow_eq_zero_iff_of_pos (by positivity), lintegral_eq_zero_iff
      (profile.continuous.measurable.eNorm.pow_const P)] at h0
    have h1 : (profile : ℝ → ℂ) = fun _ => 0 := by
      refine (Continuous.ae_eq_iff_eq volume profile.continuous continuous_const).1 ?_
      filter_upwards [h0] with x hx
      exact eNorm_eq_zero.1 ((ENNReal.rpow_eq_zero_iff_of_pos hP0).1 hx)
    obtain ⟨x, hx⟩ := profile_ne_zero
    exact hx (congrFun h1 x)
  have hDt : D ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have := hA (fun _ => 1) measurable_const (fun _ _ => rfl)
    simp only [mul_one] at this
    refine ne_top_of_le_ne_top ?_ this
    simp
  refine ⟨(D⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal A ^ (1 / P))).toReal, fun n k v hk => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hD0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))), mul_assoc,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hD0) (.inl hDt)]
  set I : Fin n → Set ℝ := fun i => Set.Ico (k i : ℝ) (k i + 1) with hI
  have hdisj : Pairwise (Function.onFun Disjoint I) := fun i j hij =>
    Set.pairwise_disjoint_Ico_intCast ℝ (hk.ne hij)
  set f : 𝓢(ℝ, X) := packet Finset.univ (fun i => (k i : ℝ)) v
  have h1 := hC n I (fun i => Set.ordConnected_Ico) hdisj f
  have h2 : ∀ i x, freqProj (I i) f x = profile x • (ex (k i * x) • v i) := by
    intro i x
    rw [freqProj, mulOp_packet (M := fun j => if j = i then ContinuousLinearMap.id ℂ X else 0)]
    · congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro j _ ξ hξ
      by_cases hj : j = i
      · subst hj
        rw [Set.indicator_of_mem hξ, if_pos rfl]
      · rw [Set.indicator_of_notMem, if_neg hj]
        exact Set.disjoint_left.1 (hdisj hj) hξ
  have h3 : ∀ x, (∑ i, ‖freqProj (I i) f x‖ₑ ^ q) ^ (P / q) =
      ‖profile x‖ₑ ^ P * ((∑ i, ‖v i‖ₑ ^ q) ^ (1 / q)) ^ P := by
    intro x
    have : ∀ i, ‖freqProj (I i) f x‖ₑ ^ q = ‖profile x‖ₑ ^ q * ‖v i‖ₑ ^ q := by
      intro i
      have h4 : ‖ex (k i * x)‖ₑ = 1 := by rw [← ofReal_norm, norm_ex, ENNReal.ofReal_one]
      rw [h2, eNorm_smul, eNorm_smul, h4, one_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    simp only [this]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show q * (P / q) = P by field_simp, show 1 / q * P = P / q by ring]
  simp only [h3] at h1
  rw [lintegral_mul_const _ (profile.continuous.measurable.eNorm.pow_const P),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul _ P,
    mul_one_div_cancel hP0.ne', ENNReal.rpow_one] at h1
  refine (le_of_eq (mul_comm _ _)).trans (h1.trans ?_)
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr
  set G : ℝ → ℝ≥0∞ := fun t => ‖∑ i, ex (k i * t) • v i‖ₑ ^ P with hG
  have hGm : Measurable G := by
    refine Measurable.pow_const (Continuous.measurable ?_) P
    have : Continuous fun t : ℝ => ∑ i, ex (k i * t) • v i := by unfold ex; fun_prop
    exact this.enorm
  refine le_trans (le_of_eq ?_) (hA G hGm fun t j => ?_)
  · refine lintegral_congr fun x => ?_
    change ‖packet Finset.univ (fun i => (k i : ℝ)) v x‖ₑ ^ P = _
    rw [packet_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
  · simp only [hG]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (k i : ℝ) * (t + j) = k i * t + ((k i * j : ℤ) : ℝ) := by push_cast; ring
    rw [this, ex_add_int]

end SVariationMultipliers
