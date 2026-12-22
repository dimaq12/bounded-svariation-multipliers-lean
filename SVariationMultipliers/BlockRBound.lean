import SVariationMultipliers.Blocks

/-!
# R-boundedness of the sign blocks on `ℓ^p`, `2 < p < ∞`
-/

open scoped ENNReal BigOperators
open MeasureTheory

namespace SVariationMultipliers

/-- Jensen's inequality for the mean over signs. -/
theorem signMean_rpow_le {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ e, 0 ≤ f e) {r : ℝ}
    (hr : 1 ≤ r) : signMean n f ^ r ≤ signMean n fun e => f e ^ r := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := f) hr
    (fun e _ => hf e)
  have hT : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp
  rw [hc] at h
  rw [signMean, signMean, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun e _ => hf e),
    Real.inv_rpow hT.le]
  have h2 : ((2 : ℝ) ^ n) ^ r = (2 ^ n) ^ (r - 1) * 2 ^ n := by
    rw [Real.rpow_sub_one hT.ne']; field_simp
  have h3 : (0 : ℝ) < (2 ^ n) ^ (r - 1) := by positivity
  rw [h2, mul_inv]
  calc _ ≤ (((2 : ℝ) ^ n) ^ (r - 1))⁻¹ * (2 ^ n)⁻¹ * ((2 ^ n) ^ (r - 1) * ∑ e, f e ^ r) := by
        gcongr
    _ = _ := by field_simp

/-- Minkowski's inequality for a finite sum of nonnegative sequences. -/
theorem tsum_sum_rpow_le {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' w, (∑ e ∈ S, g e w) ^ r) ^ (1 / r) ≤ ∑ e ∈ S, (∑' w, g e w ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp [hr0]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (f := g i)
      (g := fun w => ∑ e ∈ S, g e w) (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable hr
    simpa [lintegral_count] using this

theorem ofReal_signMean {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ENNReal.ofReal (signMean n f) =
      ENNReal.ofReal (2 ^ n)⁻¹ * ∑ e, ENNReal.ofReal (f e) := by
  rw [signMean, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun e _ => hf e]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem ofReal_norm_rpow (hp : 0 < p.toReal) (x : Seq p) :
    ENNReal.ofReal (‖x‖ ^ p.toReal) = ∑' w, ENNReal.ofReal (‖x w‖ ^ p.toReal) := by
  have := enorm_rpow_eq_tsum hp x
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] at this
  exact this

theorem ofReal_signMean_norm (hp : 0 < p.toReal) {n : ℕ} (X : (Fin n → Bool) → Seq p) :
    ENNReal.ofReal (signMean n fun e => ‖X e‖ ^ p.toReal) =
      ∑' w, ENNReal.ofReal (signMean n fun e => ‖X e w‖ ^ p.toReal) := by
  rw [ofReal_signMean fun e => by positivity]
  simp only [ofReal_norm_rpow hp]
  have : ∀ w, ENNReal.ofReal (signMean n fun e => ‖X e w‖ ^ p.toReal) =
      ENNReal.ofReal (2 ^ n)⁻¹ * ∑ e, ENNReal.ofReal (‖X e w‖ ^ p.toReal) :=
    fun w => ofReal_signMean fun e => by positivity
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact (Summable.tsum_finsetSum fun e _ => ENNReal.summable).symm

theorem coe_random_sum {n : ℕ} (e : Fin n → Bool) (x : Fin n → Seq p) (w : ℕ) :
    (∑ i, (sgn (e i) : ℂ) • x i) w = ∑ i, (sgn (e i) : ℂ) * x i w := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- The square function of a finite family is controlled by the random sums. -/
theorem square_function_le (hp : 2 ≤ p.toReal) {n : ℕ} (x : Fin n → Seq p) :
    ∑' w, ENNReal.ofReal ((∑ i, ‖x i w‖ ^ 2) ^ (p.toReal / 2)) ≤
      ENNReal.ofReal ((signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • x i‖ ^ 2) ^
        (p.toReal / 2)) := by
  set q := p.toReal
  have hq : 0 < q := by linarith
  have hr : 1 ≤ q / 2 := by linarith
  have hr0 : 0 < q / 2 := by linarith
  set X : (Fin n → Bool) → Seq p := fun e => ∑ i, (sgn (e i) : ℂ) • x i
  set c := ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹
  have h1 : ∀ w, ENNReal.ofReal ((∑ i, ‖x i w‖ ^ 2) ^ (q / 2)) =
      (∑ e, c * ENNReal.ofReal (‖X e w‖ ^ 2)) ^ (q / 2) := by
    intro w
    have := signMean_norm_sq n (fun i => x i w) 0
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    rw [← this, ← ENNReal.ofReal_rpow_of_nonneg (signMean_nonneg fun _ => by positivity) hr0.le,
      ofReal_signMean fun _ => by positivity, Finset.mul_sum]
    simp only [X, coe_random_sum, c]
  have h2 : ∀ e, (∑' w, (c * ENNReal.ofReal (‖X e w‖ ^ 2)) ^ (q / 2)) ^ (1 / (q / 2)) =
      c * ENNReal.ofReal (‖X e‖ ^ 2) := by
    intro e
    have h3 : ∀ w, (c * ENNReal.ofReal (‖X e w‖ ^ 2)) ^ (q / 2) =
        c ^ (q / 2) * ENNReal.ofReal (‖X e w‖ ^ q) := by
      intro w
      have h4 : ENNReal.ofReal (‖X e w‖ ^ 2) ^ (q / 2) = ENNReal.ofReal (‖X e w‖ ^ q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hr0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, h4]
    simp only [h3]
    rw [ENNReal.tsum_mul_left, ← ofReal_norm_rpow hq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    congr 3; push_cast; field_simp
    rfl
  have h := tsum_sum_rpow_le Finset.univ (fun e w => c * ENNReal.ofReal (‖X e w‖ ^ 2)) hr
  simp only [h2, ← h1] at h
  rw [← Finset.mul_sum, ← ofReal_signMean fun _ => by positivity, one_div,
    ENNReal.rpow_inv_le_iff hr0,
    ENNReal.ofReal_rpow_of_nonneg (signMean_nonneg fun _ => by positivity) hr0.le] at h
  exact h

/-- The family of all multiples `c • block n k`, `k < N n`, `|c| ≤ 1`. -/
def blockFamily (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) :
    Set (Seq p →L[ℂ] Seq p) :=
  {T | ∃ (n k : ℕ) (c : ℝ), k < N n ∧ |c| ≤ 1 ∧ T = (c : ℂ) • block hp N hN n k}

/-- The square function of the images under blocks. -/
theorem block_square_function_le (hp : 0 < p.toReal) (hp2 : 2 ≤ p.toReal) (N : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) {m : ℕ} (T : Fin m → Seq p →L[ℂ] Seq p)
    (hT : ∀ i, T i ∈ blockFamily hp N hN) (x : Fin m → Seq p) :
    ∑' w, ENNReal.ofReal ((∑ i, ‖T i (x i) w‖ ^ 2) ^ (p.toReal / 2)) ≤
      ∑' w, ENNReal.ofReal ((∑ i, ‖x i w‖ ^ 2) ^ (p.toReal / 2)) := by
  set q := p.toReal
  have hr : 1 ≤ q / 2 := by linarith
  have hr0 : 0 < q / 2 := by linarith
  choose a k c hk hc hTi using hT
  set A : ℕ → ℝ := fun w => ∑ i, ‖x i w‖ ^ 2 with hA
  have hA0 : ∀ w, 0 ≤ A w := fun w => by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ × ℕ → ℝ≥0∞, F = fun z => if z.2.1 < 2 ^ N z.1 then
      ENNReal.ofReal (2 ^ N z.1)⁻¹ * ∑ j ∈ Finset.range (N z.1),
        ENNReal.ofReal (A (idx (z.1, j, z.2.2)) ^ (q / 2)) else 0 := ⟨_, rfl⟩
  have h1 : ∀ w, ENNReal.ofReal ((∑ i, ‖T i (x i) w‖ ^ 2) ^ (q / 2)) ≤
      F (idx.symm w) := by
    intro w
    obtain ⟨⟨n, e, l⟩, rfl⟩ := idx.surjective w
    simp only [Equiv.symm_apply_apply, hF]
    have hb := blockConst_pos (p := p) (hN n)
    have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN n
    split_ifs with he
    · have h2 : ∑ i, ‖T i (x i) (idx (n, e, l))‖ ^ 2 ≤
          blockConst p (N n) ^ 2 * ∑ j ∈ Finset.range (N n), A (idx (n, j, l)) := by
        simp only [hA]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hTi i]
        have h3 : ((c i : ℂ) • block hp N hN (a i) (k i)) (x i) (idx (n, e, l)) =
            c i * blockFun p N (a i) (k i) (x i) (idx (n, e, l)) := rfl
        rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have h4 : ‖blockFun p N (a i) (k i) (x i) (idx (n, e, l))‖ ^ 2 ≤
            blockConst p (N n) ^ 2 * ∑ j ∈ Finset.range (N n), ‖x i (idx (n, j, l))‖ ^ 2 := by
          simp only [blockFun, Equiv.symm_apply_apply]
          split_ifs with h
          · obtain ⟨h, -⟩ := h
            rw [norm_mul, Complex.ofReal_mul, norm_mul, norm_bitSign, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (blockConst_pos (hN _)).le, mul_pow, ← h]
            gcongr
            exact Finset.single_le_sum (f := fun j => ‖x i (idx (n, j, l))‖ ^ 2)
              (fun j _ => by positivity) (Finset.mem_range.2 (by rw [h]; exact hk i))
          · rw [norm_zero, zero_pow two_ne_zero]
            positivity
        have h5 : |c i| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hc i)
        exact (mul_le_mul h5 h4 (by positivity) zero_le_one).trans_eq (one_mul _)
      have h6 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range (N n))
        (f := fun j => A (idx (n, j, l))) hr (fun j _ => hA0 _)
      rw [Finset.card_range] at h6
      have h7 : (blockConst p (N n) ^ 2) ^ (q / 2) = blockConst p (N n) ^ q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
      have h8 : blockConst p (N n) ^ q * (N n : ℝ) ^ (q / 2 - 1) = (2 ^ N n)⁻¹ := by
        have := blockConst_rpow hp (hN n)
        refine eq_inv_of_mul_eq_one_left ?_; linear_combination this
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg (hA0 _) _,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by positivity) h2 hr0.le).trans ?_)
      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun j _ => hA0 _), h7, ← h8, mul_assoc]
      gcongr
    · have : ∀ i, T i (x i) (idx (n, e, l)) = 0 := by
        intro i
        rw [hTi i]
        have h3 : ((c i : ℂ) • block hp N hN (a i) (k i)) (x i) (idx (n, e, l)) =
            c i * blockFun p N (a i) (k i) (x i) (idx (n, e, l)) := rfl
        rw [h3, blockFun, if_neg, mul_zero]
        rintro ⟨h, h'⟩
        simp only [Equiv.symm_apply_apply] at h h'
        rw [← h] at h'; exact he h'
      simp [this, Real.zero_rpow hr0.ne']
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [tsum_idx F]
  simp only [hF]
  have h9 : ∑' w, ENNReal.ofReal (A w ^ (q / 2)) =
      ∑' n, ∑' j, ∑' l, ENNReal.ofReal (A (idx (n, j, l)) ^ (q / 2)) := by
    rw [← tsum_idx fun z => ENNReal.ofReal (A (idx z) ^ (q / 2))]
    simp
  rw [h9]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [tsum_eq_sum (s := Finset.range (2 ^ N n))]
  swap
  · intro b hb; rw [Finset.mem_range] at hb; simp [hb]
  have h10 : ∀ e ∈ Finset.range (2 ^ N n), (∑' l, if e < 2 ^ N n then
        ENNReal.ofReal (2 ^ N n)⁻¹ * ∑ j ∈ Finset.range (N n),
          ENNReal.ofReal (A (idx (n, j, l)) ^ (q / 2)) else 0) =
      ENNReal.ofReal (2 ^ N n)⁻¹ * ∑' l, ∑ j ∈ Finset.range (N n),
          ENNReal.ofReal (A (idx (n, j, l)) ^ (q / 2)) := by
    intro e he
    rw [← ENNReal.tsum_mul_left]
    simp [Finset.mem_range.1 he]
  rw [Finset.sum_congr rfl h10, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have h11 : ((2 ^ N n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 ^ N n)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [h11, one_mul, ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun l => ENNReal.sum_le_tsum _

/-- The sign blocks form an R-bounded family of operators on `ℓ^p` for `2 ≤ p < ∞`. -/
theorem isRBounded_blockFamily (hp : 0 < p.toReal) (hp2 : 2 ≤ p.toReal) (N : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) : IsRBounded (blockFamily hp N hN) := by
  obtain ⟨K, hK, h⟩ := khintchine p.toReal hp
  set q := p.toReal
  have hr : 1 ≤ q / 2 := by linarith
  have hr0 : 0 < q / 2 := by linarith
  refine ⟨Real.sqrt (K ^ (1 / (q / 2))), fun n T x hT => ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  set U := signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • T i (x i)‖ ^ 2 with hU
  set V := signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • x i‖ ^ 2 with hV
  have hU0 : 0 ≤ U := signMean_nonneg fun _ => by positivity
  have hV0 : 0 ≤ V := signMean_nonneg fun _ => by positivity
  have h1 : U ^ (q / 2) ≤ signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • T i (x i)‖ ^ q := by
    refine (signMean_rpow_le (fun _ => by positivity) hr).trans_eq ?_
    congr 1; ext e
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  have h2 : ENNReal.ofReal (signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • T i (x i)‖ ^ q) ≤
      ENNReal.ofReal (K * V ^ (q / 2)) := by
    rw [ofReal_signMean_norm hp, ENNReal.ofReal_mul hK.le]
    calc _ ≤ ∑' w, ENNReal.ofReal K *
          ENNReal.ofReal ((∑ i, ‖T i (x i) w‖ ^ 2) ^ (q / 2)) := by
          refine ENNReal.tsum_le_tsum fun w => ?_
          rw [← ENNReal.ofReal_mul hK.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcoe : ∀ e : Fin n → Bool, (∑ i, (sgn (e i) : ℂ) • T i (x i)) w =
              ∑ i, (sgn (e i) : ℂ) * T i (x i) w :=
            fun e => coe_random_sum e (fun i => T i (x i)) w
          simp only [hcoe]
          exact h n _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          refine mul_le_mul' le_rfl ?_
          exact (block_square_function_le hp hp2 N hN T hT x).trans (square_function_le hp2 x)
  have h3 := h1.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2)
  have h4 := Real.rpow_le_rpow (by positivity) h3 (show 0 ≤ 1 / (q / 2) by positivity)
  rwa [← Real.rpow_mul hU0, mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hV0, mul_one_div_cancel hr0.ne',
    Real.rpow_one] at h4

end SVariationMultipliers
