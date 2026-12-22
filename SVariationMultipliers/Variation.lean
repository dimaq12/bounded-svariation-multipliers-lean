import Mathlib

/-!
# Bounded `s`-variation and the dyadic partition of the line
-/

open scoped ENNReal BigOperators

namespace SVariationMultipliers

/-- The homogeneous `s`-variation of `f` on the set `J`: the supremum over finite increasing
sequences `t 0 ≤ ⋯ ≤ t N` in `J` of the `ℓ^s`-norm of the increments. -/
noncomputable def sVariation {E : Type*} [PseudoEMetricSpace E] (s : ℝ) (f : ℝ → E) (J : Set ℝ) :
    ℝ≥0∞ :=
  ⨆ t : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ J },
    (∑ i ∈ Finset.range t.1, edist (f (t.2.1 (i + 1))) (f (t.2.1 i)) ^ s) ^ (1 / s)

/-- The interval `[2^k, 2^(k+1))` for the sign `true`, and its reflection for `false`. -/
noncomputable def dyadicInterval (J : Bool × ℤ) : Set ℝ :=
  if J.1 then Set.Ico ((2 : ℝ) ^ J.2) (2 ^ (J.2 + 1))
  else {x | -x ∈ Set.Ico ((2 : ℝ) ^ J.2) (2 ^ (J.2 + 1))}

/-- For `s = 1` this is the usual variation. -/
theorem sVariation_one {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E) (J : Set ℝ) :
    sVariation 1 f J = eVariationOn f J := by
  simp [sVariation, eVariationOn]

theorem rpow_sum_rpow_le {s : ℝ} (hs : 1 ≤ s) (S : Finset ℕ) (a : ℕ → ℝ≥0∞) :
    (∑ i ∈ S, a i ^ s) ^ (1 / s) ≤ ∑ i ∈ S, a i := by
  have hs0 : 0 < s := by linarith
  rw [one_div, ENNReal.rpow_inv_le_iff hs0]
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hs)

theorem sVariation_le {E : Type*} [PseudoEMetricSpace E] {s : ℝ} (hs : 1 ≤ s) (f : ℝ → E)
    (J : Set ℝ) : sVariation s f J ≤ sVariation 1 f J := by
  refine iSup_mono fun t => (rpow_sum_rpow_le hs _ _).trans ?_
  simp

/-- The variation of a sequence along an increasing sequence of indices. -/
theorem sum_edist_le {E : Type*} [SeminormedAddCommGroup E] (M : ℕ → E) (u : ℕ → ℕ)
    (hu : Monotone u) (m : ℕ) :
    ∑ i ∈ Finset.range m, edist (M (u (i + 1))) (M (u i)) ≤
      ∑ j ∈ Finset.Ico (u 0) (u m), ‖M j‖ₑ + ∑ j ∈ Finset.Ioc (u 0) (u m), ‖M j‖ₑ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases (hu (Nat.le_succ m)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, edist_self, add_zero]; exact ih
    · have h0 : u 0 ≤ u m := hu (Nat.zero_le m)
      rw [Nat.succ_eq_add_one] at h
      have h1 : ∑ j ∈ Finset.Ico (u 0) (u m), ‖M j‖ₑ + ‖M (u m)‖ₑ ≤
          ∑ j ∈ Finset.Ico (u 0) (u (m + 1)), ‖M j‖ₑ := by
        have hn : u m ∉ Finset.Ico (u 0) (u m) := by simp
        rw [add_comm, ← Finset.sum_insert (f := fun j => ‖M j‖ₑ) hn]
        refine Finset.sum_le_sum_of_subset fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_Ico] at hj ⊢; omega
      have h2 : ∑ j ∈ Finset.Ioc (u 0) (u m), ‖M j‖ₑ + ‖M (u (m + 1))‖ₑ ≤
          ∑ j ∈ Finset.Ioc (u 0) (u (m + 1)), ‖M j‖ₑ := by
        have hn : u (m + 1) ∉ Finset.Ioc (u 0) (u m) := by
          rw [Finset.mem_Ioc]; omega
        rw [add_comm, ← Finset.sum_insert (f := fun j => ‖M j‖ₑ) hn]
        refine Finset.sum_le_sum_of_subset fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_Ioc] at hj ⊢; omega
      have h3 : edist (M (u (m + 1))) (M (u m)) ≤ ‖M (u (m + 1))‖ₑ + ‖M (u m)‖ₑ := by
        rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
      calc _ ≤ _ := add_le_add ih h3
        _ = (∑ j ∈ Finset.Ico (u 0) (u m), ‖M j‖ₑ + ‖M (u m)‖ₑ) +
            (∑ j ∈ Finset.Ioc (u 0) (u m), ‖M j‖ₑ + ‖M (u (m + 1))‖ₑ) := by ring
        _ ≤ _ := add_le_add h1 h2

/-- The variation of a function which is constant on the intervals `[i, i + 1)`, on a set whose
points have their integer parts in the finite set `S` of consecutive integers. -/
theorem sVariation_step_le {E : Type*} [SeminormedAddCommGroup E] {s : ℝ} (hs : 1 ≤ s)
    (M : ℕ → E) (J : Set ℝ) (a b : ℕ) (hJ : ∀ x ∈ J, ⌊x⌋₊ ∈ Finset.Ico a b) :
    sVariation s (fun x => M ⌊x⌋₊) J ≤ 2 * ∑ j ∈ Finset.Ico a b, ‖M j‖ₑ := by
  refine (sVariation_le hs _ _).trans (iSup_le fun t => ?_)
  obtain ⟨m, u, hu, huJ⟩ := t
  simp only [ENNReal.rpow_one, div_one]
  refine (sum_edist_le M (fun i => ⌊u i⌋₊) (fun i j h => Nat.floor_mono (hu h)) m).trans ?_
  have h0 := Finset.mem_Ico.1 (hJ _ (huJ 0))
  have h1 := Finset.mem_Ico.1 (hJ _ (huJ m))
  rw [two_mul]
  refine add_le_add (Finset.sum_le_sum_of_subset fun j hj => ?_)
    (Finset.sum_le_sum_of_subset fun j hj => ?_)
  · simp only [Finset.mem_Ico] at hj ⊢; omega
  · simp only [Finset.mem_Ioc, Finset.mem_Ico] at hj ⊢; omega

theorem sVariation_zero {E : Type*} [SeminormedAddCommGroup E] {s : ℝ} (hs : 1 ≤ s) (f : ℝ → E)
    (J : Set ℝ) (h : ∀ x ∈ J, f x = 0) : sVariation s f J = 0 := by
  have hs0 : 0 < s := by linarith
  refine le_antisymm (iSup_le fun t => ?_) bot_le
  simp [h _ (t.2.2.2 _), hs0]

end SVariationMultipliers
