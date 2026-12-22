import SVariationMultipliers.Symbol
import SVariationMultipliers.Packets

/-!
# The multiplier is unbounded on `L^P(ℝ; ℓ^p)` for every `P`
-/

open scoped ENNReal BigOperators Topology SchwartzMap
open MeasureTheory Filter

namespace SVariationMultipliers

/-- Boundedness of the Fourier multiplier with symbol `m` from `L^P(ℝ; X)` to `L^P(ℝ; Y)`, tested
on Schwartz functions. -/
def LpBoundedMultiplier {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (m : ℝ → X →L[ℂ] Y) (P : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, ∀ f : 𝓢(ℝ, X), eLpNorm (mulOp m f) P volume ≤ ENNReal.ofReal C * eLpNorm f P volume

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The unit coordinate vector with label `z`. -/
noncomputable def unitVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℕ × ℕ × ℕ) : Seq p :=
  lp.single p (idx z) (1 : ℂ)

theorem unitVec_apply (z z' : ℕ × ℕ × ℕ) :
    unitVec p z (idx z') = if z = z' then 1 else 0 := by
  rw [unitVec, lp.single_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne]
    exact fun h' => h (idx.injective h').symm

/-- The labels of the test packet of generation `n`. -/
def testLabels (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (size n) ×ˢ Finset.range (4 * 2 ^ n) ×ˢ Finset.range (2 ^ n)

/-- The frequencies of the test packet. -/
noncomputable def testFreq (n : ℕ) (s : ℕ × ℕ × ℕ) : ℝ := (2 : ℝ) ^ Nat.pair n s.1 + s.2.2

/-- The coefficients of the test packet. -/
noncomputable def testCoeff (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (s : ℕ × ℕ × ℕ) : Seq p :=
  ((rsSign n s.2.2 : ℂ) * ex (-(s.2.2 * (s.2.1 / (4 * 2 ^ n : ℕ))))) • unitVec p (n, s.1, s.2.1)

/-- The test function of generation `n`. -/
noncomputable def testFun (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : 𝓢(ℝ, Seq p) :=
  packet (testLabels n) (testFreq n) (testCoeff p n)

/-- The translated Rudin-Shapiro polynomial. -/
noncomputable def rsShift (n l : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ n), (rsSign n j : ℂ) * ex (x - l / (4 * 2 ^ n : ℕ)) ^ j

/-- The translated Dirichlet sum. -/
noncomputable def dirShift (n l : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ n), ex (x - l / (4 * 2 ^ n : ℕ)) ^ j

theorem ex_testFreq (n k l j : ℕ) (x : ℝ) :
    ex (((2 : ℝ) ^ Nat.pair n k + j) * x) * ex (-(j * (l / (4 * 2 ^ n : ℕ)))) =
      ex (2 ^ Nat.pair n k * x) * ex (x - l / (4 * 2 ^ n : ℕ)) ^ j := by
  rw [← ex_natCast_mul, ← ex_add, ← ex_add]; congr 1; ring

/-- The vector factor of the test function. -/
noncomputable def inVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (x : ℝ) : Seq p :=
  ∑ k ∈ Finset.range (size n), ∑ l ∈ Finset.range (4 * 2 ^ n),
    (ex (2 ^ Nat.pair n k * x) * rsShift n l x) • unitVec p (n, k, l)

/-- The vector factor of the image of the test function. -/
noncomputable def outVec (hp : 0 < p.toReal) (n : ℕ) (x : ℝ) : Seq p :=
  ∑ k ∈ Finset.range (size n), ∑ l ∈ Finset.range (4 * 2 ^ n),
    (ex (2 ^ Nat.pair n k * x) * dirShift n l x) •
      block hp size size_pos n k (unitVec p (n, k, l))

theorem smul_testCoeff (n k l j : ℕ) (x : ℝ) :
    ex (testFreq n (k, l, j) * x) • testCoeff p n (k, l, j) =
      (ex (2 ^ Nat.pair n k * x) * ((rsSign n j : ℂ) * ex (x - l / (4 * 2 ^ n : ℕ)) ^ j)) •
        unitVec p (n, k, l) := by
  have h : ex (((2 : ℝ) ^ Nat.pair n k + j) * x) *
      ((rsSign n j : ℂ) * ex (-(j * (l / (4 * 2 ^ n : ℕ))))) =
      ex (2 ^ Nat.pair n k * x) * ((rsSign n j : ℂ) * ex (x - l / (4 * 2 ^ n : ℕ)) ^ j) := by
    rw [mul_left_comm, ex_testFreq, mul_left_comm]
  rw [← h]
  exact smul_smul _ _ _

theorem sum_testCoeff (n : ℕ) (x : ℝ) :
    ∑ s ∈ testLabels n, ex (testFreq n s * x) • testCoeff p n s = inVec p n x := by
  rw [testLabels, inVec, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rsShift, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => smul_testCoeff n k l j x

theorem testFun_apply (n : ℕ) (x : ℝ) : testFun p n x = profile x • inVec p n x :=
  (packet_apply (testLabels n) (testFreq n) (testCoeff p n) x).trans
    (congrArg (fun v => profile x • v) (sum_testCoeff n x))

theorem mulOp_testFun (hp : 0 < p.toReal) (n : ℕ) (x : ℝ) :
    mulOp (symbol hp) (testFun p n) x = profile x • outVec hp n x := by
  rw [testFun, mulOp_packet (M := fun s => (rsSign n s.2.2 : ℂ) • block hp size size_pos n s.1)]
  · rw [testLabels, outVec, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dirShift, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [testCoeff, map_smul, ContinuousLinearMap.smul_apply, smul_smul, smul_smul, testFreq]
    congr 1
    have h : (rsSign n j : ℂ) * rsSign n j = 1 := by exact_mod_cast rsSign_mul_self n j
    have h2 := ex_testFreq n k l j x
    dsimp only
    linear_combination (ex (((2 : ℝ) ^ Nat.pair n k + j) * x) *
      ex (-(j * (l / (4 * 2 ^ n : ℕ))))) * h + h2
  · intro s hs ξ hξ
    simp only [testLabels, Finset.mem_product, Finset.mem_range] at hs
    rw [symbol_eq hp hs.1 hs.2.2 hξ]

theorem inVec_apply (n : ℕ) (x : ℝ) (z : ℕ × ℕ × ℕ) :
    inVec p n x (idx z) = if z.1 = n ∧ z.2.1 < size n ∧ z.2.2 < 4 * 2 ^ n then
      ex (2 ^ Nat.pair n z.2.1 * x) * rsShift n z.2.2 x else 0 := by
  obtain ⟨a, k, l⟩ := z
  have h : inVec p n x (idx (a, k, l)) = ∑ k' ∈ Finset.range (size n),
      ∑ l' ∈ Finset.range (4 * 2 ^ n), (ex (2 ^ Nat.pair n k' * x) * rsShift n l' x) *
        (if (n, k', l') = (a, k, l) then 1 else 0) := by
    simp only [inVec, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [← unitVec_apply (p := p)]
    rfl
  rw [h]
  split_ifs with hz
  · obtain ⟨ha, hk, hl⟩ := hz
    dsimp only at ha hk hl
    subst ha
    rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
    · rw [if_pos rfl, mul_one]
    · intro l' _ hl'
      rw [if_neg, mul_zero]
      exact fun h' => hl' (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h')
    · exact fun h' => absurd (Finset.mem_range.2 hl) h'
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [if_neg, mul_zero]
      exact fun h' => hk' (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h')
    · exact fun h' => absurd (Finset.mem_range.2 hk) h'
  · refine Finset.sum_eq_zero fun k' hk' => Finset.sum_eq_zero fun l' hl' => ?_
    rw [if_neg, mul_zero]
    intro h'
    obtain ⟨h1, h2, h3⟩ : n = a ∧ k' = k ∧ l' = l := by simpa using h'
    exact hz ⟨h1.symm, h2 ▸ Finset.mem_range.1 hk', h3 ▸ Finset.mem_range.1 hl'⟩

theorem norm_rsShift_le (n l : ℕ) (x : ℝ) : ‖rsShift n l x‖ ^ 2 ≤ 2 * 2 ^ n :=
  rs_flat n (norm_ex _)

/-- The upper bound for the input. -/
theorem norm_inVec_le (hp : 0 < p.toReal) (n : ℕ) (x : ℝ) :
    ‖inVec p n x‖ ^ p.toReal ≤
      size n * (4 * 2 ^ n) * (2 * 2 ^ n : ℝ) ^ (p.toReal / 2) := by
  set q := p.toReal
  have hb : ∀ l, ‖rsShift n l x‖ ^ q ≤ (2 * 2 ^ n : ℝ) ^ (q / 2) := by
    intro l
    have := Real.rpow_le_rpow (by positivity) (norm_rsShift_le n l x) (half_pos hp).le
    refine le_trans (le_of_eq ?_) this
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_rpow hp,
    ← idx.tsum_eq fun w => ENNReal.ofReal (‖inVec p n x w‖ ^ q)]
  set S : Finset (ℕ × ℕ × ℕ) :=
    {n} ×ˢ Finset.range (size n) ×ˢ Finset.range (4 * 2 ^ n)
  rw [tsum_eq_sum (s := S)]
  · refine (Finset.sum_le_card_nsmul S _ (ENNReal.ofReal ((2 * 2 ^ n : ℝ) ^ (q / 2)))
      fun z hz => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
    · rw [inVec_apply]
      split_ifs
      · rw [norm_mul, norm_ex, one_mul]; exact hb _
      · rw [norm_zero, Real.zero_rpow hp.ne']; positivity
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have hcard : ((S.card : ℕ) : ℝ) = size n * (4 * 2 ^ n) := by simp [S]
      rw [hcard]
  · intro z hz
    rw [inVec_apply, if_neg, norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    rintro ⟨h1, h2, h3⟩
    exact hz (Finset.mem_product.2 ⟨Finset.mem_singleton.2 h1, Finset.mem_product.2
      ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h3⟩⟩)

theorem outVec_apply (hp : 0 < p.toReal) (n : ℕ) (x : ℝ) {e l : ℕ} (he : e < 2 ^ size n)
    (hl : l < 4 * 2 ^ n) :
    outVec hp n x (idx (n, e, l)) = blockConst p (size n) * dirShift n l x *
      ∑ k ∈ Finset.range (size n), (bitSign e k : ℂ) * ex (2 ^ Nat.pair n k * x) := by
  have h : outVec hp n x (idx (n, e, l)) = ∑ k ∈ Finset.range (size n),
      ∑ l' ∈ Finset.range (4 * 2 ^ n), (ex (2 ^ Nat.pair n k * x) * dirShift n l' x) *
        blockFun p size n k (unitVec p (n, k, l')) (idx (n, e, l)) := by
    simp only [outVec, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single l]
  · simp only [blockFun, Equiv.symm_apply_apply, he, and_self, if_true, unitVec_apply, mul_one,
      Complex.ofReal_mul]
    ring
  · intro l' _ hl'
    have h0 : unitVec p (n, k, l') (idx (n, k, l)) = 0 := by
      rw [unitVec_apply, if_neg]
      exact fun h' => hl' (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h')
    simp [blockFun, h0]
  · exact fun h' => absurd (Finset.mem_range.2 hl) h'

/-- The lower bound for the output. -/
theorem le_norm_outVec (hp : 0 < p.toReal) (hp2 : 2 ≤ p.toReal) (n : ℕ) (x : ℝ) :
    size n * (2 ^ n / 2 : ℝ) ^ p.toReal ≤ ‖outVec hp n x‖ ^ p.toReal := by
  set q := p.toReal
  obtain ⟨l, hl, hd⟩ := exists_shift (2 ^ n) (by positivity) x
  rw [Finset.mem_range] at hl
  have hd' : (2 ^ n / 2 : ℝ) ≤ ‖dirShift n l x‖ := by simpa [dirShift] using hd
  have hN0 : (0 : ℝ) < size n := by exact_mod_cast size_pos n
  have hb := blockConst_pos (p := p) (size_pos n)
  set g : ℕ → ℂ := fun e =>
    ∑ k ∈ Finset.range (size n), (bitSign e k : ℂ) * ex (2 ^ Nat.pair n k * x)
  have h1 := sum_bitSign_rpow (size n) (fun k => ex (2 ^ Nat.pair n k * x)) hp2
  simp only [norm_ex, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
  have hinj : Function.Injective fun e : ℕ => idx (n, e, l) := fun a b h => by simpa using h
  have h2 := lp.sum_rpow_le_norm_rpow hp (outVec hp n x)
    ((Finset.range (2 ^ size n)).map ⟨_, hinj⟩)
  rw [Finset.sum_map] at h2
  refine le_trans ?_ h2
  have h3 : ∀ e ∈ Finset.range (2 ^ size n),
      ‖outVec hp n x (idx (n, e, l))‖ ^ q =
        (blockConst p (size n) ^ q * ‖dirShift n l x‖ ^ q) * ‖g e‖ ^ q := by
    intro e he
    rw [outVec_apply hp n x (Finset.mem_range.1 he) hl, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb.le, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow hb.le (norm_nonneg _)]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  have h4 := blockConst_rpow hp (size_pos n)
  have h5 : (size n : ℝ) ^ (q / 2) = (size n : ℝ) ^ (q / 2 - 1) * size n := by
    rw [Real.rpow_sub_one hN0.ne']; field_simp
  calc size n * (2 ^ n / 2 : ℝ) ^ q
      = (blockConst p (size n) ^ q * (2 ^ n / 2 : ℝ) ^ q) *
          (2 ^ size n * (size n : ℝ) ^ (q / 2)) := by
        rw [h5]; linear_combination (-(size n * (2 ^ n / 2 : ℝ) ^ q)) * h4
    _ ≤ _ := mul_le_mul (by gcongr) h1 (by positivity) (by positivity)

/-- The gain tends to infinity: for every `R` some generation satisfies `R ‖f x‖ ≤ ‖T f x‖` for
all `x`. -/
theorem exists_gain (hp : 0 < p.toReal) (hp2 : 2 < p.toReal) (R : ℝ) (hR : 0 < R) :
    ∃ n : ℕ, ∀ x, R * ‖inVec p n x‖ ≤ ‖outVec hp n x‖ := by
  set q := p.toReal
  have hq : 0 < q / 2 - 1 := by linarith
  have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ (q / 2 - 1)) atTop atTop :=
    (tendsto_rpow_atTop hq).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (h1.eventually_ge_atTop (R ^ q * (4 * 2 ^ (q / 2) * 2 ^ q))).exists
  refine ⟨n, fun x => ?_⟩
  have hN0 : (0 : ℝ) < size n := by exact_mod_cast size_pos n
  have hin := norm_inVec_le hp n x
  have hout := le_norm_outVec hp hp2.le n x
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 ^ n := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  rw [← hL] at hn hin hout
  rw [← Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hp,
    Real.mul_rpow hR.le (norm_nonneg _)]
  refine le_trans ?_ hout
  refine (mul_le_mul_of_nonneg_left hin (by positivity)).trans ?_
  have h2 : L ^ q = L ^ (q / 2 - 1) * L * L ^ (q / 2) := by
    rw [Real.rpow_sub_one hL0.ne', div_mul_cancel₀ _ hL0.ne', ← Real.rpow_add hL0]
    congr 1; ring
  rw [Real.mul_rpow (by norm_num) hL0.le, Real.div_rpow hL0.le (by norm_num), h2]
  have h3 : (0 : ℝ) < 2 ^ q := by positivity
  rw [mul_div_assoc', le_div_iff₀ h3]
  calc _ = (size n * L * L ^ (q / 2)) * (R ^ q * (4 * 2 ^ (q / 2) * 2 ^ q)) := by ring
    _ ≤ (size n * L * L ^ (q / 2)) * L ^ (q / 2 - 1) := by gcongr
    _ = _ := by ring

/-- The test functions are not zero. -/
theorem testFun_ne_zero (hp : 0 < p.toReal) (hp2 : 2 ≤ p.toReal) (n : ℕ) : testFun p n ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := profile_ne_zero
  have h1 := mulOp_testFun hp n x
  have h2 : mulOp (symbol (p := p) hp) 0 x = 0 := by
    have : (fun ξ => symbol (p := p) hp ξ
        (FourierTransform.fourier ((0 : 𝓢(ℝ, Seq p)) : ℝ → Seq p) ξ)) = 0 := by
      ext1 ξ
      rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_zero]
      exact map_zero _
    rw [mulOp, this, fourierInv_apply_ex]
    simp
  rw [h, h2, eq_comm, smul_eq_zero, or_iff_right hx] at h1
  have h3 := le_norm_outVec hp hp2 n x
  have hN0 : (0 : ℝ) < size n := by exact_mod_cast size_pos n
  rw [h1, norm_zero, Real.zero_rpow hp.ne'] at h3
  have : 0 < size n * (2 ^ n / 2 : ℝ) ^ p.toReal := by positivity
  linarith

/-- For every `R` there is a single nonzero Schwartz function `f`, with Fourier transform
compactly supported in `(1, ∞)`, such that `R ‖f x‖ ≤ ‖T f x‖` at every point `x`. -/
theorem exists_pointwise_gain (hp : 0 < p.toReal) (hp2 : 2 < p.toReal) (R : ℝ) :
    ∃ f : 𝓢(ℝ, Seq p), f ≠ 0 ∧
      HasCompactSupport (FourierTransform.fourier (f : ℝ → Seq p)) ∧
      (∀ ξ ≤ 1, FourierTransform.fourier (f : ℝ → Seq p) ξ = 0) ∧
      ∀ x, R * ‖f x‖ ≤ ‖mulOp (symbol hp) f x‖ := by
  obtain ⟨n, hn⟩ := exists_gain hp hp2 (max R 1) (by positivity)
  refine ⟨testFun p n, testFun_ne_zero hp hp2.le n, ?_, fun ξ hξ => ?_, fun x => ?_⟩
  · rw [testFun, fourier_packet]; exact hasCompactSupport_packetHat _ _ _
  · rw [testFun, fourier_packet, packetHat]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h1 : (1 : ℝ) ≤ testFreq n s := by
      have : (1 : ℝ) ≤ 2 ^ Nat.pair n s.1 := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) ≤ s.2.2 := Nat.cast_nonneg _
      rw [testFreq]; linarith
    have : bump (ξ - testFreq n s) = 0 := by
      by_contra h; linarith [(bump_ne_zero h).1]
    rw [this, zero_smul]
  · rw [testFun_apply, mulOp_testFun, norm_smul, norm_smul]
    have h1 := hn x
    have h2 : R * ‖inVec p n x‖ ≤ max R 1 * ‖inVec p n x‖ := by gcongr; exact le_max_left _ _
    nlinarith [norm_nonneg (profile x)]

/-- The multiplier is unbounded on `L^P(ℝ; ℓ^p)` for every `1 ≤ P ≤ ∞`. -/
theorem not_lpBounded_symbol (hp : 0 < p.toReal) (hp2 : 2 < p.toReal) {P : ℝ≥0∞} (hP : 1 ≤ P) :
    ¬ LpBoundedMultiplier (symbol (p := p) hp) P := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, -, -, h⟩ := exists_pointwise_gain (p := p) hp hp2 (max C 0 + 1)
  have hR : (0 : ℝ) < max C 0 + 1 := by positivity
  have h1 : ENNReal.ofReal (max C 0 + 1) * eLpNorm f P volume ≤
      eLpNorm (mulOp (symbol hp) f) P volume := by
    have h2 : ENNReal.ofReal (max C 0 + 1) = ‖((max C 0 + 1 : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [h2, ← eLpNorm_const_smul]
    refine eLpNorm_mono (f.continuous.const_smul _).aestronglyMeasurable fun x => ?_
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact h x
  have h3 : eLpNorm f P volume ≠ ⊤ := (f.memLp P volume).eLpNorm_ne_top
  have h4 : eLpNorm f P volume ≠ 0 := by
    intro h0
    rw [eLpNorm_eq_zero_iff (one_pos.trans_le hP).ne'] at h0
    apply hf
    ext1 x
    exact congrFun (Continuous.ae_eq_iff_eq volume f.continuous continuous_zero |>.1 h0) x
  have h5 := (ENNReal.mul_le_mul_iff_left h4 h3).1 (h1.trans (hC f))
  rw [ENNReal.ofReal_le_ofReal_iff'] at h5
  rcases h5 with h5 | h5
  · linarith [le_max_left C 0]
  · linarith

/-- **The decay condition cannot be omitted, and its exponent cannot be increased.**
Let `2 < p < ∞` and `X = ℓ^p(ℕ)`, and let `1/r = 1/2 - 1/p`.  There is a strongly measurable
symbol `m : ℝ → L(X)` with R-bounded range whose dyadic `s`-variations are uniformly bounded, and
even `ρ`-summable over the dyadic partition for every `ρ > r`, for all `s ≥ 1`; moreover
`m = 0` on `(-∞, 1)` and `‖m ξ‖ → 0` as `|ξ| → ∞`.  Nevertheless the Fourier multiplier with
symbol `m` is not bounded on `L^P(ℝ; X)` for any `1 ≤ P ≤ ∞`. -/
theorem decay_condition_necessary (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : 2 < p) (htop : p ≠ ⊤) :
    ∃ m : ℝ → Seq p →L[ℂ] Seq p,
      StronglyMeasurable m ∧ IsRBounded (Set.range m) ∧
      (∀ s : ℝ, 1 ≤ s → ∃ C : ℝ, ∀ J,
        sVariation s m (dyadicInterval J) ≤ ENNReal.ofReal C) ∧
      (∀ s : ℝ, 1 ≤ s → ∀ ρ : ℝ, (1 / 2 - 1 / p.toReal)⁻¹ < ρ →
        ∑' J, sVariation s m (dyadicInterval J) ^ ρ ≠ ⊤) ∧
      (∀ ξ < 1, m ξ = 0) ∧ Tendsto (fun ξ => ‖m ξ‖) (cocompact ℝ) (𝓝 0) ∧
      ∀ P : ℝ≥0∞, 1 ≤ P → ¬ LpBoundedMultiplier m P := by
  have hp2 : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by norm_num) htop).2 h2
    simpa using this
  have hp : 0 < p.toReal := by linarith
  refine ⟨symbol hp, stronglyMeasurable_symbol hp,
    (isRBounded_blockFamily hp hp2.le size size_pos).subset (range_symbol_subset hp),
    fun s hs => ?_, fun s hs ρ hρ => tsum_sVariation_symbol hp hp2 hs hρ,
    fun ξ hξ => symbol_of_lt_one hp hξ, tendsto_symbol hp hp2,
    fun P hP => not_lpBounded_symbol hp hp2 hP⟩
  have hδ0 : 0 < 1 / 2 - 1 / p.toReal := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp2
  set ρ := (1 / 2 - 1 / p.toReal)⁻¹ + 1
  have hρ0 : 0 < ρ := by positivity
  have h := tsum_sVariation_symbol (p := p) hp hp2 hs (ρ := ρ) (lt_add_one _)
  set S := ∑' J, sVariation s (symbol (p := p) hp) (dyadicInterval J) ^ ρ
  refine ⟨(S ^ (1 / ρ)).toReal, fun J => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) h), one_div,
    ENNReal.le_rpow_inv_iff hρ0]
  exact ENNReal.le_tsum (f := fun J => sVariation s (symbol (p := p) hp) (dyadicInterval J) ^ ρ) J

end SVariationMultipliers
