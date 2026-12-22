import SVariationMultipliers.RandomSigns

/-!
# Sign blocks on the sequence space `ℓ^p`

The coordinates of `ℓ^p(ℕ)` are labelled by triples of natural numbers.  For a sequence of sizes
`N n ≥ 1` and `k < N n` the operator `block N n k` maps the coordinates `(n, k, l)` to the
coordinates `(n, e, l)`, `e < 2 ^ N n`, with signs which are orthogonal for different `k`.
-/

open scoped ENNReal BigOperators

namespace SVariationMultipliers

/-- The complex sequence space `ℓ^p(ℕ)`. -/
abbrev Seq (p : ℝ≥0∞) : Type := lp (fun _ : ℕ => ℂ) p

/-- The real structure of `ℓ^p` is the restriction of its complex structure. -/
noncomputable instance seqRealSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] : NormedSpace ℝ (Seq p) :=
  NormedSpace.complexToReal

/-- An enumeration of the triples of natural numbers. -/
def idx : ℕ × ℕ × ℕ ≃ ℕ := (Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv).trans Nat.pairEquiv

/-- The sign `(-1)^(k-th binary digit of e)`. -/
def bitSign (e k : ℕ) : ℝ := sgn (e.testBit k)

theorem norm_bitSign (e k : ℕ) : ‖(bitSign e k : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sgn _

theorem tsum_idx (F : ℕ × ℕ × ℕ → ℝ≥0∞) :
    ∑' w, F (idx.symm w) = ∑' n, ∑' k, ∑' l, F (n, k, l) := by
  rw [idx.symm.tsum_eq F, ENNReal.tsum_prod']
  exact tsum_congr fun n => ENNReal.tsum_prod' (f := fun z => F (n, z))

theorem sum_bitSign_sq (N : ℕ) (z : ℕ → ℂ) :
    ∑ e ∈ Finset.range (2 ^ N), ‖∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k‖ ^ 2 =
      2 ^ N * ∑ k ∈ Finset.range N, ‖z k‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have h : ∀ e ∈ Finset.range (2 ^ N),
        ‖∑ k ∈ Finset.range (N + 1), (bitSign e k : ℂ) * z k‖ ^ 2 +
          ‖∑ k ∈ Finset.range (N + 1), (bitSign (2 ^ N + e) k : ℂ) * z k‖ ^ 2 =
        2 * ‖∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k‖ ^ 2 + 2 * ‖z N‖ ^ 2 := by
      intro e he
      have he' := Finset.mem_range.1 he
      have h1 : bitSign e N = 1 := by simp [bitSign, sgn, Nat.testBit_lt_two_pow he']
      have h2 : bitSign (2 ^ N + e) N = -1 := by
        simp [bitSign, sgn, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow he']
      have h3 : ∑ k ∈ Finset.range N, (bitSign (2 ^ N + e) k : ℂ) * z k =
          ∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k :=
        Finset.sum_congr rfl fun k hk => by
          simp [bitSign, Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hk)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h1, h2, h3]
      have := parallelogram_law_with_norm ℝ
        (∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k) (z N)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      linarith
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      Finset.sum_range_succ]
    simp
    ring

/-- The orthogonality of the signs bounds the moments of order `q ≥ 2` from below. -/
theorem sum_bitSign_rpow (N : ℕ) (z : ℕ → ℂ) {q : ℝ} (hq : 2 ≤ q) :
    2 ^ N * (∑ k ∈ Finset.range N, ‖z k‖ ^ 2) ^ (q / 2) ≤
      ∑ e ∈ Finset.range (2 ^ N), ‖∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k‖ ^ q := by
  set g : ℕ → ℝ := fun e => ‖∑ k ∈ Finset.range N, (bitSign e k : ℂ) * z k‖ 
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range (2 ^ N))
    (f := fun e => g e ^ 2) (p := q / 2) (by linarith) (fun e _ => by positivity)
  have h2 : ∀ e, (g e ^ 2) ^ (q / 2) = g e ^ q := fun e => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  have hsum : ∑ e ∈ Finset.range (2 ^ N), g e ^ 2 = 2 ^ N * ∑ k ∈ Finset.range N, ‖z k‖ ^ 2 :=
    sum_bitSign_sq N z
  simp only [h2, Finset.card_range, hsum] at h1
  have hT : (0 : ℝ) < 2 ^ N := by positivity
  have hs : (0 : ℝ) ≤ ∑ k ∈ Finset.range N, ‖z k‖ ^ 2 := by positivity
  rw [Real.mul_rpow hT.le hs] at h1
  push_cast at h1
  have h3 : ((2 : ℝ) ^ N) ^ (q / 2) = (2 ^ N) ^ (q / 2 - 1) * 2 ^ N := by
    rw [Real.rpow_sub_one hT.ne']; field_simp
  rw [h3, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem enorm_rpow_eq_tsum (hp : 0 < p.toReal) (x : Seq p) :
    ‖x‖ₑ ^ p.toReal = ∑' i, ‖x i‖ₑ ^ p.toReal := by
  have h := lp.norm_rpow_eq_tsum hp x
  have hs := (lp.memℓp x).summable hp
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, h,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  refine tsum_congr fun i => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

omit [Fact (1 ≤ p)] in
theorem memℓp_of_tsum_enorm (hp : 0 < p.toReal) (f : ℕ → ℂ)
    (h : ∑' i, ‖f i‖ₑ ^ p.toReal ≠ ⊤) : Memℓp f p := by
  rw [memℓp_gen_iff hp]
  have := ENNReal.summable_toReal h
  refine this.congr fun i => ?_
  rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- The normalising constant of the blocks. -/
noncomputable def blockConst (p : ℝ≥0∞) (N : ℕ) : ℝ :=
  ((2 ^ N : ℝ) * (N : ℝ) ^ (p.toReal / 2 - 1)) ^ (-(1 / p.toReal))

omit [Fact (1 ≤ p)] in
theorem blockConst_pos {N : ℕ} (hN : 0 < N) : 0 < blockConst p N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold blockConst; positivity

omit [Fact (1 ≤ p)] in
theorem blockConst_rpow (hp : 0 < p.toReal) {N : ℕ} (hN : 0 < N) :
    blockConst p N ^ p.toReal * (2 ^ N * (N : ℝ) ^ (p.toReal / 2 - 1)) = 1 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < 2 ^ N * (N : ℝ) ^ (p.toReal / 2 - 1) := by positivity
  rw [blockConst, ← Real.rpow_mul h1.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one,
    inv_mul_cancel₀ h1.ne']

/-- The coordinates of the image of `x` under a block. -/
noncomputable def blockFun (p : ℝ≥0∞) (N : ℕ → ℕ) (n k : ℕ) (x : ℕ → ℂ) (w : ℕ) : ℂ :=
  if (idx.symm w).1 = n ∧ (idx.symm w).2.1 < 2 ^ N n then
    ((blockConst p (N n) * bitSign (idx.symm w).2.1 k : ℝ) : ℂ) *
      x (idx (n, k, (idx.symm w).2.2))
  else 0

omit [Fact (1 ≤ p)] in
theorem tsum_blockFun (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ) (x : ℕ → ℂ) :
    ∑' w, ‖blockFun p N n k x w‖ₑ ^ p.toReal =
      ENNReal.ofReal ((N n : ℝ) ^ (1 - p.toReal / 2)) *
        ∑' l, ‖x (idx (n, k, l))‖ₑ ^ p.toReal := by
  set q := p.toReal
  have hc := blockConst_pos (p := p) (hN n)
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ × ℕ → ℝ≥0∞, F = fun z => if z.1 = n ∧ z.2.1 < 2 ^ N n then
      ENNReal.ofReal (blockConst p (N n) ^ q) * ‖x (idx (n, k, z.2.2))‖ₑ ^ q else 0 := ⟨_, rfl⟩
  have h1 : ∀ w, ‖blockFun p N n k x w‖ₑ ^ q = F (idx.symm w) := by
    intro w
    simp only [blockFun, hF]
    split_ifs with h
    · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      congr 1
      rw [← ofReal_norm, Complex.ofReal_mul, norm_mul, norm_bitSign, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hc.le, ENNReal.ofReal_rpow_of_nonneg hc.le hp.le]
    · simp [hp]
  rw [tsum_congr h1, tsum_idx F]
  simp only [hF]
  rw [tsum_eq_single n]
  swap
  · intro b hb; simp [hb]
  rw [tsum_eq_sum (s := Finset.range (2 ^ N n))]
  swap
  · intro b hb; rw [Finset.mem_range] at hb; simp [hb]
  rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (blockConst p (N n) ^ q) *
    ∑' l, ‖x (idx (n, k, l))‖ₑ ^ q)]
  swap
  · intro e he
    rw [← ENNReal.tsum_mul_left]
    simp [Finset.mem_range.1 he]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h2 := blockConst_rpow hp (hN n)
  have h0 : (0 : ℝ) < N n := by exact_mod_cast hN n
  have h3 : ((2 ^ N n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ N n) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : (N n : ℝ) ^ (1 - q / 2) * (N n : ℝ) ^ (q / 2 - 1) = 1 := by
    rw [← Real.rpow_add h0]; simp
  have h5 : (0 : ℝ) < (N n : ℝ) ^ (q / 2 - 1) := by positivity
  apply mul_right_cancel₀ h5.ne'
  rw [h4]; linear_combination h2

omit [Fact (1 ≤ p)] in
theorem tsum_blockFun_le (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ)
    (x : ℕ → ℂ) :
    ∑' w, ‖blockFun p N n k x w‖ₑ ^ p.toReal ≤
      ENNReal.ofReal ((N n : ℝ) ^ (1 - p.toReal / 2)) * ∑' i, ‖x i‖ₑ ^ p.toReal := by
  rw [tsum_blockFun hp N hN]
  refine mul_le_mul' le_rfl ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun l => idx (n, k, l))
    (fun a b h => by simpa using h) fun i => ‖x i‖ₑ ^ p.toReal

/-- The linear map underlying a block. -/
noncomputable def blockLin (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ) :
    Seq p →ₗ[ℂ] Seq p where
  toFun x := ⟨blockFun p N n k x, memℓp_of_tsum_enorm hp _ (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [← enorm_rpow_eq_tsum hp]
      exact ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top))
    (tsum_blockFun_le hp N hN n k x))⟩
  map_add' x y := by
    ext w
    simp only [lp.coeFn_add, Pi.add_apply, blockFun]
    split_ifs <;> ring
  map_smul' c x := by
    ext w
    simp only [lp.coeFn_smul, Pi.smul_apply, blockFun, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem norm_blockLin_le (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ)
    (x : Seq p) :
    ‖blockLin hp N hN n k x‖ ≤ (N n : ℝ) ^ (1 / p.toReal - 1 / 2) * ‖x‖ := by
  have h0 : (0 : ℝ) < N n := by exact_mod_cast hN n
  have h := tsum_blockFun_le hp N hN n k x
  have h1 : ‖blockLin hp N hN n k x‖ₑ ^ p.toReal ≤
      ENNReal.ofReal ((N n : ℝ) ^ (1 - p.toReal / 2)) * ‖x‖ₑ ^ p.toReal := by
    rw [enorm_rpow_eq_tsum hp, enorm_rpow_eq_tsum hp]; exact h
  have h2 : (N n : ℝ) ^ (1 - p.toReal / 2) =
      ((N n : ℝ) ^ (1 / p.toReal - 1 / 2)) ^ p.toReal := by
    rw [← Real.rpow_mul h0.le]; congr 1; field_simp
  rw [h2, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_le_rpow_iff hp, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- The sign block `(n, k)`, an operator on `ℓ^p`. -/
noncomputable def block (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ) :
    Seq p →L[ℂ] Seq p :=
  (blockLin hp N hN n k).mkContinuous _ (norm_blockLin_le hp N hN n k)

theorem block_apply (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ) (x : Seq p)
    (w : ℕ) : block hp N hN n k x w = blockFun p N n k x w := rfl

theorem norm_block_le (hp : 0 < p.toReal) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (n k : ℕ) :
    ‖block hp N hN n k‖ ≤ (N n : ℝ) ^ (1 / p.toReal - 1 / 2) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end

end SVariationMultipliers
