import Mathlib

/-!
# Random signs, Khintchine's inequality and R-boundedness

The random signs are realised on the finite probability space `Fin n → Bool` with the uniform
distribution.
-/

open scoped BigOperators

namespace SVariationMultipliers

/-- The sign attached to a Boolean value. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The expectation over `n` independent uniformly distributed signs. -/
noncomputable def signMean (n : ℕ) (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ e : Fin n → Bool, g e

theorem signMean_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ e, f e ≤ g e) :
    signMean n f ≤ signMean n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => h e) (by positivity)

theorem signMean_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (h : ∀ e, 0 ≤ f e) :
    0 ≤ signMean n f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => h e)

theorem signMean_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    signMean n (fun e => c * f e) = c * signMean n f := by
  simp only [signMean, ← Finset.mul_sum]; ring

theorem signMean_add (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    signMean n (fun e => f e + g e) = signMean n f + signMean n g := by
  simp only [signMean, Finset.sum_add_distrib]; ring

theorem signMean_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    signMean (n + 1) f =
      signMean n (fun e => (f (Fin.cons false e) + f (Fin.cons true e)) / 2) := by
  have h : ∑ e : Fin (n + 1) → Bool, f e =
      ∑ e : Fin n → Bool, (f (Fin.cons false e) + f (Fin.cons true e)) := by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
    rfl
  rw [signMean, signMean, h, ← Finset.sum_div, pow_succ]
  field_simp

/-- The second moment of a random sum of complex numbers. -/
theorem signMean_norm_sq (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    signMean n (fun e => ‖z + ∑ i, (sgn (e i) : ℂ) * a i‖ ^ 2) =
      ‖z‖ ^ 2 + ∑ i, ‖a i‖ ^ 2 := by
  induction n generalizing z with
  | zero => simp [signMean]
  | succ n ih =>
    rw [signMean_succ]
    have h : ∀ e : Fin n → Bool,
        (‖z + ∑ i, (sgn ((Fin.cons false e : Fin (n + 1) → Bool) i) : ℂ) * a i‖ ^ 2 +
          ‖z + ∑ i, (sgn ((Fin.cons true e : Fin (n + 1) → Bool) i) : ℂ) * a i‖ ^ 2) / 2 =
        ‖z + ∑ i, (sgn (e i) : ℂ) * a i.succ‖ ^ 2 + ‖a 0‖ ^ 2 := by
      intro e
      have h1 : ∑ i, (sgn ((Fin.cons false e : Fin (n + 1) → Bool) i) : ℂ) * a i =
          a 0 + ∑ i, (sgn (e i) : ℂ) * a i.succ := by
        simp [Fin.sum_univ_succ, sgn]
      have h2 : ∑ i, (sgn ((Fin.cons true e : Fin (n + 1) → Bool) i) : ℂ) * a i =
          -a 0 + ∑ i, (sgn (e i) : ℂ) * a i.succ := by
        simp [Fin.sum_univ_succ, sgn]
      set S := ∑ i, (sgn (e i) : ℂ) * a i.succ
      have := parallelogram_law_with_norm ℝ (z + S) (a 0)
      rw [h1, h2, show z + (a 0 + S) = z + S + a 0 by ring,
        show z + (-a 0 + S) = z + S - a 0 by ring]
      linarith
    simp only [h]
    rw [signMean_add, ih (fun i => a i.succ) z, Fin.sum_univ_succ]
    simp [signMean]
    ring

/-- The exponential moment of a random sum of real numbers. -/
theorem signMean_exp_le (n : ℕ) (a : Fin n → ℝ) (z : ℝ) :
    signMean n (fun e => Real.exp (z + ∑ i, sgn (e i) * a i)) ≤
      Real.exp (z + (∑ i, a i ^ 2) / 2) := by
  induction n generalizing z with
  | zero => simp [signMean]
  | succ n ih =>
    rw [signMean_succ]
    have h : ∀ e : Fin n → Bool,
        (Real.exp (z + ∑ i, sgn ((Fin.cons false e : Fin (n + 1) → Bool) i) * a i) +
          Real.exp (z + ∑ i, sgn ((Fin.cons true e : Fin (n + 1) → Bool) i) * a i)) / 2 =
        Real.cosh (a 0) * Real.exp (z + ∑ i, sgn (e i) * a i.succ) := by
      intro e
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.cosh_eq, Real.exp_add]
      simp [sgn]
      ring
    simp only [h]
    rw [signMean_const_mul]
    refine (mul_le_mul (Real.cosh_le_exp_half_sq _) (ih _ z)
      (signMean_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Fin.sum_univ_succ]
    congr 1
    ring

theorem rpow_le_exp (q : ℝ) (hq : 0 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ^ q ≤ K * Real.exp t := by
  refine ⟨1 + (Nat.factorial ⌈q⌉₊ : ℝ), by positivity, fun t ht => ?_⟩
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : t ^ ⌈q⌉₊ ≤ (Nat.factorial ⌈q⌉₊ : ℝ) * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht ⌈q⌉₊
    rwa [div_le_iff₀' (by positivity)] at this
  have h3 : t ^ q ≤ 1 + t ^ ⌈q⌉₊ := by
    rcases le_total t 1 with h | h
    · exact (Real.rpow_le_one ht h hq).trans (by linarith [pow_nonneg ht ⌈q⌉₊])
    · have := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil q)
      rw [Real.rpow_natCast] at this
      linarith
  nlinarith

theorem khintchine_real (q : ℝ) (hq : 0 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 →
      signMean n (fun e => |∑ i, sgn (e i) * a i| ^ q) ≤ K := by
  obtain ⟨K, hK, h⟩ := rpow_le_exp q hq
  refine ⟨K * (2 * Real.exp 1), by positivity, fun n a ha => ?_⟩
  have h1 := signMean_exp_le n a 0
  have h2 := signMean_exp_le n (fun i => -a i) 0
  simp only [zero_add, neg_sq, mul_neg, Finset.sum_neg_distrib] at h1 h2
  have h3 : Real.exp ((∑ i, a i ^ 2) / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  calc signMean n (fun e => |∑ i, sgn (e i) * a i| ^ q)
      ≤ signMean n (fun e => K * (Real.exp (∑ i, sgn (e i) * a i) +
          Real.exp (-∑ i, sgn (e i) * a i))) := by
        refine signMean_mono fun e => (h _ (abs_nonneg _)).trans ?_
        gcongr
        rcases abs_cases (∑ i, sgn (e i) * a i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
          linarith [Real.exp_pos (∑ i, sgn (e i) * a i), Real.exp_pos (-∑ i, sgn (e i) * a i)]
    _ ≤ _ := by
        rw [signMean_const_mul, signMean_add]
        gcongr
        linarith

/-- **Khintchine's inequality** for complex coefficients and exponents `q > 0`. -/
theorem khintchine (q : ℝ) (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (a : Fin n → ℂ),
      signMean n (fun e => ‖∑ i, (sgn (e i) : ℂ) * a i‖ ^ q) ≤
        K * (∑ i, ‖a i‖ ^ 2) ^ (q / 2) := by
  obtain ⟨K, hK, h⟩ := khintchine_real q hq.le
  refine ⟨2 ^ q * (K + K), by positivity, fun n a => ?_⟩
  set S : ℝ := ∑ i, ‖a i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  rcases hS0.eq_or_lt with h0 | h0
  · have ha : ∀ i, a i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖a i‖)).1 h0.symm i
        (Finset.mem_univ i)
      simpa using this
    simp [ha, ← h0, signMean, Real.zero_rpow hq.ne', Real.zero_rpow (half_pos hq).ne']
  · set r : ℝ := Real.sqrt S
    have hr : 0 < r := Real.sqrt_pos.2 h0
    have hrS : r ^ 2 = S := Real.sq_sqrt hS0
    have hrq : r ^ q = S ^ (q / 2) := by
      rw [← hrS, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    have key : ∀ b : Fin n → ℝ, (∀ i, |b i| ≤ ‖a i‖) →
        signMean n (fun e => |∑ i, sgn (e i) * b i| ^ q) ≤ r ^ q * K := by
      intro b hb
      have hb' : ∑ i, (b i / r) ^ 2 ≤ 1 := by
        simp only [div_pow, ← Finset.sum_div]
        rw [hrS, div_le_one h0, hS]
        exact Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (hb i)).1 (abs_le.1 (hb i)).2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h n _ hb')
        (Real.rpow_nonneg hr.le q))
      rw [← signMean_const_mul]
      congr 1; ext e
      rw [← Real.mul_rpow hr.le (abs_nonneg _)]
      congr 1
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by field_simp
    calc signMean n (fun e => ‖∑ i, (sgn (e i) : ℂ) * a i‖ ^ q)
        ≤ signMean n (fun e => 2 ^ q * (|∑ i, sgn (e i) * (a i).re| ^ q +
            |∑ i, sgn (e i) * (a i).im| ^ q)) := by
          refine signMean_mono fun e => ?_
          have h1 := Complex.norm_le_abs_re_add_abs_im (∑ i, (sgn (e i) : ℂ) * a i)
          simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
            Complex.im_ofReal_mul] at h1
          set u := |∑ i, sgn (e i) * (a i).re|
          set v := |∑ i, sgn (e i) * (a i).im|
          have hu : 0 ≤ u := abs_nonneg _
          have hv : 0 ≤ v := abs_nonneg _
          have h2 : u + v ≤ 2 * max u v := by
            linarith [le_max_left u v, le_max_right u v]
          refine (Real.rpow_le_rpow (norm_nonneg _) (h1.trans h2) hq.le).trans ?_
          rw [Real.mul_rpow (by norm_num) (hu.trans (le_max_left _ _))]
          gcongr
          rcases max_cases u v with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
            linarith [Real.rpow_nonneg hu q, Real.rpow_nonneg hv q]
      _ ≤ 2 ^ q * (r ^ q * K + r ^ q * K) := by
          rw [signMean_const_mul, signMean_add]
          gcongr
          · exact key _ fun i => Complex.abs_re_le_norm _
          · exact key _ fun i => Complex.abs_im_le_norm _
      _ = _ := by rw [hrq]; ring

section RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- `RBoundedBy 𝒯 C` states that the family `𝒯` of bounded operators is R-bounded with constant
`C`, where the random sums are measured in `L²`. -/
def RBoundedBy (𝒯 : Set (X →L[ℂ] Y)) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[ℂ] Y) (x : Fin n → X), (∀ i, T i ∈ 𝒯) →
    Real.sqrt (signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • T i (x i)‖ ^ 2) ≤
      C * Real.sqrt (signMean n fun e => ‖∑ i, (sgn (e i) : ℂ) • x i‖ ^ 2)

/-- An R-bounded family of operators. -/
def IsRBounded (𝒯 : Set (X →L[ℂ] Y)) : Prop := ∃ C : ℝ, RBoundedBy 𝒯 C

theorem IsRBounded.subset {𝒯 𝒮 : Set (X →L[ℂ] Y)} (h : IsRBounded 𝒯) (hs : 𝒮 ⊆ 𝒯) :
    IsRBounded 𝒮 := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n T x hT => hC n T x fun i => hs (hT i)⟩

end RBounded

end SVariationMultipliers
