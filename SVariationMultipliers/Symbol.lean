import SVariationMultipliers.BlockRBound
import SVariationMultipliers.RudinShapiro
import SVariationMultipliers.Variation

/-!
# The symbol

On the dyadic interval `[2^o, 2^(o+1))` with `o = Nat.pair n k` and `k < 2^(n²)` the symbol is the
block `(n, k)` multiplied by the `2^n` Rudin-Shapiro signs on the first `2^n` unit intervals, and
zero otherwise.
-/

open scoped ENNReal BigOperators Topology
open MeasureTheory Filter

namespace SVariationMultipliers

/-- The number of dyadic intervals which carry the `n`-th group of blocks. -/
def size (n : ℕ) : ℕ := 2 ^ (n ^ 2)

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of the symbol on `[i, i + 1)`. -/
noncomputable def symbolSeq (hp : 0 < p.toReal) (i : ℕ) : Seq p →L[ℂ] Seq p :=
  if 0 < i ∧ (Nat.unpair (Nat.log 2 i)).2 < size (Nat.unpair (Nat.log 2 i)).1 ∧
      i - 2 ^ Nat.log 2 i < 2 ^ (Nat.unpair (Nat.log 2 i)).1 then
    (rsSign (Nat.unpair (Nat.log 2 i)).1 (i - 2 ^ Nat.log 2 i) : ℂ) •
      block hp size size_pos (Nat.unpair (Nat.log 2 i)).1 (Nat.unpair (Nat.log 2 i)).2
  else 0

/-- The operator-valued symbol. -/
noncomputable def symbol (hp : 0 < p.toReal) (ξ : ℝ) : Seq p →L[ℂ] Seq p := symbolSeq hp ⌊ξ⌋₊

theorem symbolSeq_eq (hp : 0 < p.toReal) {n k j : ℕ} (hk : k < size n) (hj : j < 2 ^ n) :
    symbolSeq hp (2 ^ Nat.pair n k + j) = (rsSign n j : ℂ) • block hp size size_pos n k := by
  have h1 : 2 ^ n ≤ 2 ^ Nat.pair n k := Nat.pow_le_pow_right (by norm_num) (Nat.left_le_pair n k)
  have h2 : Nat.log 2 (2 ^ Nat.pair n k + j) = Nat.pair n k :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  have h3 : 0 < 2 ^ Nat.pair n k := by positivity
  rw [symbolSeq, h2]
  simp only [Nat.unpair_pair, Nat.add_sub_cancel_left]
  rw [if_pos ⟨by omega, hk, hj⟩]

theorem symbol_eq (hp : 0 < p.toReal) {n k j : ℕ} (hk : k < size n) (hj : j < 2 ^ n) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ico ((2 : ℝ) ^ Nat.pair n k + j) (2 ^ Nat.pair n k + j + 1)) :
    symbol hp ξ = (rsSign n j : ℂ) • block hp size size_pos n k := by
  rw [symbol, ← symbolSeq_eq hp hk hj]
  congr 1
  rw [Nat.floor_eq_iff (le_trans (by positivity) hξ.1)]
  push_cast
  exact hξ

theorem symbol_of_lt_one (hp : 0 < p.toReal) {ξ : ℝ} (hξ : ξ < 1) : symbol hp ξ = 0 := by
  rw [symbol, Nat.floor_eq_zero.2 hξ, symbolSeq]; simp

theorem stronglyMeasurable_symbol (hp : 0 < p.toReal) :
    StronglyMeasurable (symbol (p := p) hp) :=
  (StronglyMeasurable.of_discrete (f := symbolSeq (p := p) hp)).comp_measurable Nat.measurable_floor

theorem range_symbol_subset (hp : 0 < p.toReal) :
    Set.range (symbol (p := p) hp) ⊆ blockFamily hp size size_pos := by
  rintro _ ⟨ξ, rfl⟩
  rw [symbol, symbolSeq]
  split_ifs with h
  · exact ⟨_, _, _, h.2.1, (abs_rsSign _ _).le, rfl⟩
  · exact ⟨0, 0, 0, size_pos 0, by simp, by simp⟩

/-- A bound for the norms of the symbol, summed over the integers of the `o`-th dyadic
interval. -/
noncomputable def octaveBound (p : ℝ≥0∞) (z : ℕ × ℕ) : ℝ≥0∞ :=
  if z.2 < size z.1 then
    ENNReal.ofReal (2 ^ z.1 * (size z.1 : ℝ) ^ (1 / p.toReal - 1 / 2)) else 0

theorem enorm_symbolSeq_le (hp : 0 < p.toReal) {o i : ℕ} (hi : i ∈ Finset.Ico (2 ^ o) (2 ^ (o + 1))) :
    ‖symbolSeq (p := p) hp i‖ₑ ≤ if (Nat.unpair o).2 < size (Nat.unpair o).1 ∧
      i - 2 ^ o < 2 ^ (Nat.unpair o).1 then
        ENNReal.ofReal ((size (Nat.unpair o).1 : ℝ) ^ (1 / p.toReal - 1 / 2)) else 0 := by
  have hi' := Finset.mem_Ico.1 hi
  rw [symbolSeq, Nat.log_eq_of_pow_le_of_lt_pow hi'.1 hi'.2]
  by_cases h : (Nat.unpair o).2 < size (Nat.unpair o).1 ∧ i - 2 ^ o < 2 ^ (Nat.unpair o).1
  · have h0 : 0 < i := lt_of_lt_of_le (by positivity) hi'.1
    rw [if_pos ⟨h0, h⟩, if_pos h, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_rsSign, one_mul]
    exact norm_block_le hp size size_pos _ _
  · rw [if_neg h]
    split_ifs with h1
    · exact absurd h1.2 h
    · simp

theorem sum_enorm_symbolSeq_le (hp : 0 < p.toReal) (o : ℕ) :
    ∑ i ∈ Finset.Ico (2 ^ o) (2 ^ (o + 1)), ‖symbolSeq (p := p) hp i‖ₑ ≤
      octaveBound p (Nat.unpair o) := by
  refine (Finset.sum_le_sum fun i hi => enorm_symbolSeq_le hp hi).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, octaveBound]
  split_ifs with h
  · simp only [h, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    have h1 : ((Finset.range (2 ^ (o + 1) - 2 ^ o)).filter
        fun j => j < 2 ^ (Nat.unpair o).1).card ≤ 2 ^ (Nat.unpair o).1 := by
      refine (Finset.card_le_card fun j hj => ?_).trans_eq (Finset.card_range _)
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    calc _ ≤ ((2 ^ (Nat.unpair o).1 : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
      _ = _ := by rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  · simp [h]

/-- The variation of the symbol on the positive dyadic intervals `[2^o, 2^(o+1))`, `o ≥ 0`. -/
theorem sVariation_symbol_le (hp : 0 < p.toReal) {s : ℝ} (hs : 1 ≤ s) (o : ℕ) :
    sVariation s (symbol (p := p) hp) (dyadicInterval (true, (o : ℤ))) ≤
      2 * octaveBound p (Nat.unpair o) := by
  refine (sVariation_step_le hs (symbolSeq hp) _ (2 ^ o) (2 ^ (o + 1)) fun x hx => ?_).trans
    (mul_le_mul' le_rfl (sum_enorm_symbolSeq_le hp o))
  have hx' : (2 : ℝ) ^ o ≤ x ∧ x < 2 ^ (o + 1) := by
    simp only [dyadicInterval, if_true, Set.mem_Ico] at hx
    exact_mod_cast hx
  rw [Finset.mem_Ico]
  constructor
  · exact Nat.le_floor (by exact_mod_cast hx'.1)
  · rw [Nat.floor_lt (le_trans (by positivity) hx'.1)]; exact_mod_cast hx'.2

/-- The variation vanishes on all other dyadic intervals. -/
theorem sVariation_symbol_eq_zero (hp : 0 < p.toReal) {s : ℝ} (hs : 1 ≤ s) (J : Bool × ℤ)
    (hJ : J ∉ Set.range fun o : ℕ => (true, (o : ℤ))) :
    sVariation s (symbol (p := p) hp) (dyadicInterval J) = 0 := by
  refine sVariation_zero hs _ _ fun x hx => symbol_of_lt_one hp ?_
  obtain ⟨b, k⟩ := J
  cases b with
  | false =>
    simp only [dyadicInterval, Bool.false_eq_true, if_false, Set.mem_setOf_eq, Set.mem_Ico] at hx
    have : (0 : ℝ) < 2 ^ k := by positivity
    linarith [hx.1]
  | true =>
    have hk : k + 1 ≤ 0 := by
      by_contra h
      exact hJ ⟨k.toNat, Prod.ext rfl (by change ((k.toNat : ℕ) : ℤ) = k; omega)⟩
    simp only [dyadicInterval, if_true, Set.mem_Ico] at hx
    exact hx.2.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) hk)

theorem summable_two_rpow {κ ρ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℕ => (2 : ℝ) ^ (ρ * (n + 2) - κ * (n : ℝ) ^ 2) := by
  have hg : Summable fun n : ℕ => (2 : ℝ) ^ (2 * ρ) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine hg.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop ⌈(ρ + 1) / κ⌉₊] with n hn
  have h1 : (ρ + 1) / κ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hκ] at h1
  have h2 : (1 / 2 : ℝ) ^ n = 2 ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [Real.norm_of_nonneg (by positivity), h2, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

theorem tsum_octaveBound (ρ : ℝ) (hp2 : 2 < p.toReal)
    (hρ : (1 / 2 - 1 / p.toReal)⁻¹ < ρ) :
    ∑' o : ℕ, (2 * octaveBound p (Nat.unpair o)) ^ ρ ≠ ⊤ := by
  set δ := 1 / 2 - 1 / p.toReal with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp2
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hκ : 0 < δ * ρ - 1 := by
    rw [inv_lt_iff_one_lt_mul₀ hδ0] at hρ; linarith
  have h1 : ∑' o : ℕ, (2 * octaveBound p (Nat.unpair o)) ^ ρ =
      ∑' n, ∑' k, (2 * octaveBound p (n, k)) ^ ρ := by
    rw [← ENNReal.tsum_prod' (f := fun z => (2 * octaveBound p z) ^ ρ)]
    exact Nat.pairEquiv.symm.tsum_eq fun z => (2 * octaveBound p z) ^ ρ
  have h2 : ∀ n, ∑' k, (2 * octaveBound p (n, k)) ^ ρ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (ρ * (n + 2) - (δ * ρ - 1) * (n : ℝ) ^ 2)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (size n))]
    swap
    · intro k hk; rw [Finset.mem_range] at hk; simp [octaveBound, hk, hρ0]
    have h3 : ∀ k ∈ Finset.range (size n), (2 * octaveBound p (n, k)) ^ ρ =
        ENNReal.ofReal ((2 * (2 ^ n * (size n : ℝ) ^ (-δ))) ^ ρ) := by
      intro k hk
      have : 1 / p.toReal - 1 / 2 = -δ := by rw [hδ]; ring
      simp only [octaveBound, Finset.mem_range.1 hk, if_true, this]
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hρ0.le,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (size n : ℝ) = 2 ^ ((n : ℝ) ^ 2) := by
      rw [← Nat.cast_pow n 2, Real.rpow_natCast, size, Nat.cast_pow, Nat.cast_ofNat]
    have h5 : (2 * ((2 : ℝ) ^ n * (size n : ℝ) ^ (-δ))) =
        2 ^ (1 + (n + (n : ℝ) ^ 2 * -δ)) := by
      rw [h4, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n,
        ← Real.rpow_add (by norm_num), Real.rpow_add (by norm_num) 1, Real.rpow_one]
    rw [h5, ← Real.rpow_mul (by norm_num), h4, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  rw [h1]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_two_rpow hκ)]
  exact ENNReal.ofReal_ne_top

/-- The dyadic variations of the symbol are `ρ`-summable for every
`ρ > (1/2 - 1/p)⁻¹`. -/
theorem tsum_sVariation_symbol (hp : 0 < p.toReal) (hp2 : 2 < p.toReal) {s : ℝ} (hs : 1 ≤ s)
    {ρ : ℝ} (hρ : (1 / 2 - 1 / p.toReal)⁻¹ < ρ) :
    ∑' J, sVariation s (symbol (p := p) hp) (dyadicInterval J) ^ ρ ≠ ⊤ := by
  have hδ0 : 0 < 1 / 2 - 1 / p.toReal := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp2
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hinj : Function.Injective fun o : ℕ => (true, (o : ℤ)) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun J => sVariation s (symbol (p := p) hp) (dyadicInterval J) ^ ρ)]
  · refine ne_top_of_le_ne_top (tsum_octaveBound ρ hp2 hρ) (ENNReal.tsum_le_tsum fun o => ?_)
    exact ENNReal.rpow_le_rpow (sVariation_symbol_le hp hs o) hρ0.le
  · intro J hJ
    by_contra h
    exact hJ (by simp [sVariation_symbol_eq_zero hp hs J h, hρ0])

theorem enorm_symbol_le (hp : 0 < p.toReal) {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ‖symbol (p := p) hp ξ‖ₑ ≤ octaveBound p (Nat.unpair (Nat.log 2 ⌊ξ⌋₊)) := by
  have h0 : ⌊ξ⌋₊ ≠ 0 := by
    have := Nat.floor_pos.2 hξ; omega
  refine le_trans ?_ (sum_enorm_symbolSeq_le hp _)
  exact Finset.single_le_sum (f := fun i => ‖symbolSeq (p := p) hp i‖ₑ) (fun _ _ => bot_le)
    (Finset.mem_Ico.2 ⟨Nat.pow_log_le_self 2 h0, Nat.lt_pow_succ_log_self (by norm_num) _⟩)

/-- The norm of the symbol tends to zero at infinity. -/
theorem tendsto_symbol (hp : 0 < p.toReal) (hp2 : 2 < p.toReal) :
    Tendsto (fun ξ => ‖symbol (p := p) hp ξ‖) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (1 : ℝ)] with ξ hξ
    rw [symbol_of_lt_one hp hξ, norm_zero]
  · have hδ0 : 0 < 1 / 2 - 1 / p.toReal := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp2
    set ρ := (1 / 2 - 1 / p.toReal)⁻¹ + 1
    have hρ0 : 0 < ρ := by positivity
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (tsum_octaveBound ρ hp2 (lt_add_one _))
    have h2 : Tendsto (fun ξ : ℝ => Nat.log 2 ⌊ξ⌋₊) atTop atTop :=
      (Filter.tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun a ha =>
        Nat.le_log_of_pow_le (by norm_num) ha⟩).comp tendsto_nat_floor_atTop
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / ρ)).tendsto' 0 0
      (ENNReal.zero_rpow_of_pos (by positivity))).comp (h1.comp h2)
    have h4 : Tendsto (fun ξ => ‖symbol (p := p) hp ξ‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      simp only [Function.comp]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ0.ne', ENNReal.rpow_one]
      exact (enorm_symbol_le hp hξ).trans (le_mul_of_one_le_left bot_le one_le_two)
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
    refine h5.congr fun ξ => ?_
    exact toReal_eNorm _

end SVariationMultipliers
