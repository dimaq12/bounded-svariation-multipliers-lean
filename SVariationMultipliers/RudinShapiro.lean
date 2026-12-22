import Mathlib

/-!
# Rudin-Shapiro signs and Dirichlet sums
-/

open scoped BigOperators

namespace SVariationMultipliers

/-- The pair of Rudin-Shapiro sign sequences of length `2 ^ n`. -/
def rsPair : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (1, 1)
  | n + 1, j => if j < 2 ^ n then ((rsPair n j).1, (rsPair n j).1)
      else ((rsPair n (j - 2 ^ n)).2, -(rsPair n (j - 2 ^ n)).2)

theorem rsPair_sq (n j : ℕ) : (rsPair n j).1 ^ 2 = 1 ∧ (rsPair n j).2 ^ 2 = 1 := by
  induction n generalizing j with
  | zero => simp [rsPair]
  | succ n ih =>
    by_cases h : j < 2 ^ n
    · simp [rsPair, h, (ih j).1]
    · simp [rsPair, h, (ih (j - 2 ^ n)).2]

/-- The first Rudin-Shapiro sign sequence of length `2 ^ n`. -/
def rsSign (n j : ℕ) : ℝ := (rsPair n j).1

theorem rsSign_mul_self (n j : ℕ) : rsSign n j * rsSign n j = 1 := by
  rw [← sq]; exact (rsPair_sq n j).1

theorem abs_rsSign (n j : ℕ) : |rsSign n j| = 1 := by
  have := rsSign_mul_self n j
  rw [← abs_mul_abs_self] at this
  nlinarith [abs_nonneg (rsSign n j)]

/-- The identity `|P|² + |Q|² = 2 ^ (n + 1)` on the unit circle. -/
theorem rs_parallelogram (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ Finset.range (2 ^ n), ((rsPair n j).1 : ℂ) * z ^ j‖ ^ 2 +
      ‖∑ j ∈ Finset.range (2 ^ n), ((rsPair n j).2 : ℂ) * z ^ j‖ ^ 2 = 2 * 2 ^ n := by
  induction n with
  | zero => simp [rsPair]; norm_num
  | succ n ih =>
    set P := ∑ j ∈ Finset.range (2 ^ n), ((rsPair n j).1 : ℂ) * z ^ j
    set Q := ∑ j ∈ Finset.range (2 ^ n), ((rsPair n j).2 : ℂ) * z ^ j
    have h1 : ∑ j ∈ Finset.range (2 ^ (n + 1)), ((rsPair (n + 1) j).1 : ℂ) * z ^ j =
        P + z ^ 2 ^ n * Q := by
      rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [rsPair, Finset.mem_range.1 hj]
      · exact Finset.sum_congr rfl fun j _ => by simp [rsPair, pow_add]; ring
    have h2 : ∑ j ∈ Finset.range (2 ^ (n + 1)), ((rsPair (n + 1) j).2 : ℂ) * z ^ j =
        P - z ^ 2 ^ n * Q := by
      rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [rsPair, Finset.mem_range.1 hj]
      · exact Finset.sum_congr rfl fun j _ => by simp [rsPair, pow_add]; ring
    have h3 := parallelogram_law_with_norm ℝ P (z ^ 2 ^ n * Q)
    have h4 : ‖z ^ 2 ^ n * Q‖ = ‖Q‖ := by simp [hz]
    have h5 : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
    rw [h4] at h3
    rw [h1, h2, h5]
    linarith

/-- The Rudin-Shapiro polynomial is bounded by `√2 √L` on the unit circle, `L = 2 ^ n`. -/
theorem rs_flat (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ Finset.range (2 ^ n), (rsSign n j : ℂ) * z ^ j‖ ^ 2 ≤ 2 * 2 ^ n := by
  have := rs_parallelogram n hz
  simp only [rsSign]
  nlinarith [sq_nonneg ‖∑ j ∈ Finset.range (2 ^ n), ((rsPair n j).2 : ℂ) * z ^ j‖]

/-- The unimodular number `exp (2πit)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem norm_ex (t : ℝ) : ‖ex t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_natCast_mul (j : ℕ) (t : ℝ) : ex (j * t) = ex t ^ j := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ex_int (k : ℤ) : ex k = 1 := by
  rw [ex, Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

theorem ex_add_int (t : ℝ) (k : ℤ) : ex (t + k) = ex t := by rw [ex_add, ex_int, mul_one]

theorem ex_re (t : ℝ) : (ex t).re = Real.cos (2 * Real.pi * t) := by
  rw [ex, Complex.exp_ofReal_mul_I_re]

/-- The Dirichlet sum of length `L` is at least `L / 2` at distance at most `1 / (8 L)` from the
integers. -/
theorem dirichlet_lower (L : ℕ) {t : ℝ} (ht : |t| * (8 * L) ≤ 1) :
    (L : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range L, ex t ^ j‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have : ∀ j ∈ Finset.range L, (1 / 2 : ℝ) ≤ (ex t ^ j).re := by
    intro j hj
    rw [← ex_natCast_mul, ex_re]
    have hj' : (j : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h1 : |2 * Real.pi * (j * t)| ≤ 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, Nat.abs_cast]
      have h2 : (j : ℝ) * |t| ≤ 1 / 8 := by nlinarith [abs_nonneg t]
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (j * t))
    have h3 : (2 * Real.pi * (j * t)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    linarith
  have := Finset.sum_le_sum this
  simpa [div_eq_mul_inv] using this

/-- One of the translates by multiples of `1 / (4 L)` is close to an integer. -/
theorem exists_shift (L : ℕ) (hL : 0 < L) (x : ℝ) :
    ∃ l ∈ Finset.range (4 * L), (L : ℝ) / 2 ≤
      ‖∑ j ∈ Finset.range L, ex (x - l / (4 * L : ℕ)) ^ j‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set k : ℤ := round (x * (4 * L))
  have hpos : (0 : ℤ) < 4 * L := by exact_mod_cast (by omega : 0 < 4 * L)
  refine ⟨(k % (4 * L)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos k hpos
    have := Int.emod_nonneg k hpos.ne'
    rw [Finset.mem_range]; omega
  · have h1 : (((k % (4 * L)).toNat : ℕ) : ℝ) = k - 4 * L * ((k / (4 * L) : ℤ) : ℝ) := by
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
      have h3 := Int.emod_add_mul_ediv k (4 * L)
      have h4 : (((k % (4 * L)).toNat : ℕ) : ℤ) = k - 4 * L * (k / (4 * L)) := by
        rw [h2]; linarith
      exact_mod_cast h4
    have h5 : x - (((k % (4 * L)).toNat : ℕ) : ℝ) / (4 * L : ℕ) =
        (x - k / (4 * L)) + ((k / (4 * L) : ℤ) : ℝ) := by
      rw [h1]; push_cast; field_simp; ring
    rw [h5, ex_add_int]
    apply dirichlet_lower
    have h6 := abs_sub_round (x * (4 * L))
    have h7 : |x - k / (4 * L)| * (4 * L) = |x * (4 * L) - k| := by
      rw [← abs_of_pos (show (0 : ℝ) < 4 * L by positivity), ← abs_mul,
        abs_of_pos (show (0 : ℝ) < 4 * L by positivity)]
      congr 1; field_simp
    nlinarith

end SVariationMultipliers
