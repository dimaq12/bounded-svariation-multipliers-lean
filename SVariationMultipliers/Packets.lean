import SVariationMultipliers.RudinShapiro

/-!
# Fourier multipliers on Schwartz functions and frequency packets
-/

open MeasureTheory
open scoped FourierTransform SchwartzMap BigOperators ContDiff

namespace SVariationMultipliers

section Multiplier

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- The Fourier multiplier with operator-valued symbol `m`, applied to a Schwartz function: the
inverse Fourier transform of `ξ ↦ m ξ (𝓕 f ξ)`. -/
noncomputable def mulOp (m : ℝ → X →L[ℂ] Y) (f : 𝓢(ℝ, X)) : ℝ → Y :=
  𝓕⁻ (fun ξ => m ξ (𝓕 (f : ℝ → X) ξ))

end Multiplier

/-- A fixed smooth bump supported in the interval `(0, 1)`. -/
noncomputable def cutoff : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The bump as a complex-valued function. -/
noncomputable def bump (ξ : ℝ) : ℂ := (cutoff ξ : ℂ)

theorem bump_ne_zero {ξ : ℝ} (h : bump ξ ≠ 0) : 0 < ξ ∧ ξ < 1 := by
  have h1 : ξ ∈ Function.support cutoff := by
    intro h2; exact h (by simp [bump, h2])
  rw [cutoff.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
  have h2 : cutoff.rOut = 1 / 4 := rfl
  rw [h2] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Complex.ofRealCLM.contDiff.comp cutoff.contDiff

theorem hasCompactSupport_bump : HasCompactSupport bump :=
  cutoff.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

theorem integrable_bump : Integrable bump :=
  contDiff_bump.continuous.integrable_of_hasCompactSupport hasCompactSupport_bump

/-- The inverse Fourier transform of the bump. -/
noncomputable def profile : 𝓢(ℝ, ℂ) := 𝓕⁻ (hasCompactSupport_bump.toSchwartzMap contDiff_bump)

theorem profile_eq : (profile : ℝ → ℂ) = 𝓕⁻ bump := by
  rw [profile, SchwartzMap.fourierInv_coe]; rfl

theorem profile_ne_zero : ∃ x, profile x ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : profile = 0 := by ext x; exact h x
  have h1 : 𝓕 profile = hasCompactSupport_bump.toSchwartzMap contDiff_bump := by
    simp [profile]
  have h2 : bump (1 / 2) = 0 := by
    have := congrArg (fun f : 𝓢(ℝ, ℂ) => f (1 / 2)) h1
    rw [h0, FourierTransform.fourier_zero] at this
    exact this.symm
  have h3 : cutoff (1 / 2) = 1 := cutoff.one_of_mem_closedBall
    (Metric.mem_closedBall_self cutoff.rIn_pos.le)
  rw [bump, h3, Complex.ofReal_one] at h2
  exact one_ne_zero h2

section Convergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

theorem fourierInv_apply_ex (F : ℝ → X) (x : ℝ) : 𝓕⁻ F x = ∫ ξ : ℝ, ex (ξ * x) • F ξ := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [ex, RCLike.inner_apply, conj_trivial]
  congr 3; push_cast; ring

/-- For a bounded and strongly measurable symbol the integral which defines the multiplier
converges absolutely. -/
theorem integrable_symbol_mul [CompleteSpace X] {m : ℝ → X →L[ℂ] Y} (hm : StronglyMeasurable m)
    {A : ℝ} (hA : ∀ ξ, ‖m ξ‖ ≤ A) (f : 𝓢(ℝ, X)) :
    Integrable fun ξ => m ξ (𝓕 (f : ℝ → X) ξ) := by
  have h : Integrable (𝓕 (f : ℝ → X)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
  refine (h.norm.const_mul A).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).aestronglyMeasurable_comp₂
      hm.aestronglyMeasurable h.aestronglyMeasurable
  · exact (m ξ).le_of_opNorm_le (hA ξ) _

/-- For such symbols the image of a Schwartz function is a continuous function. -/
theorem continuous_mulOp [CompleteSpace X] {m : ℝ → X →L[ℂ] Y} (hm : StronglyMeasurable m)
    {A : ℝ} (hA : ∀ ξ, ‖m ξ‖ ≤ A) (f : 𝓢(ℝ, X)) : Continuous (mulOp m f) := by
  have h := integrable_symbol_mul hm hA f
  have he : mulOp m f = fun x => ∫ ξ : ℝ, ex (ξ * x) • m ξ (𝓕 (f : ℝ → X) ξ) :=
    funext fun x => fourierInv_apply_ex _ x
  have hc : ∀ x : ℝ, Continuous fun ξ : ℝ => ex (ξ * x) := fun x => by unfold ex; fun_prop
  rw [he]
  refine continuous_of_dominated (fun x => (hc x).aestronglyMeasurable.smul h.1)
    (fun x => Filter.Eventually.of_forall fun ξ => ?_) h.norm
    (Filter.Eventually.of_forall fun ξ => ?_)
  · rw [norm_smul, norm_ex, one_mul]
  · have : Continuous fun x : ℝ => ex (ξ * x) := by unfold ex; fun_prop
    exact this.smul continuous_const

end Convergence

section Packet

variable {X Y σ : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- The Fourier transform of a packet: translated bumps with vector coefficients. -/
noncomputable def packetHat (S : Finset σ) (a : σ → ℝ) (v : σ → X) (ξ : ℝ) : X :=
  ∑ s ∈ S, bump (ξ - a s) • v s

theorem fourierInv_packetHat [CompleteSpace X] (S : Finset σ) (a : σ → ℝ) (v : σ → X) (x : ℝ) :
    𝓕⁻ (packetHat S a v) x = profile x • ∑ s ∈ S, ex (a s * x) • v s := by
  have hint : ∀ s ∈ S, Integrable fun ξ : ℝ => (ex (ξ * x) * bump (ξ - a s)) • v s := by
    intro s _
    refine Integrable.smul_const ?_ _
    refine (integrable_bump.comp_sub_right (a s)).bdd_mul (c := 1) ?_ ?_
    · exact (by unfold ex; fun_prop : Continuous fun ξ : ℝ => ex (ξ * x)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => (norm_ex _).le
  rw [profile_eq, fourierInv_apply_ex, fourierInv_apply_ex]
  simp only [packetHat, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_const]
  congr 1
  rw [← integral_mul_const,
    ← integral_sub_right_eq_self (fun ξ : ℝ => ex (ξ * x) • bump ξ * ex (a s * x)) (a s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have : ex (ξ * x) = ex ((ξ - a s) * x) * ex (a s * x) := by rw [← ex_add]; congr 1; ring
  simp only [smul_eq_mul, this]; ring

theorem contDiff_packetHat (S : Finset σ) (a : σ → ℝ) (v : σ → X) :
    ContDiff ℝ ∞ (packetHat S a v) := by
  refine ContDiff.sum fun s _ => ContDiff.smul ?_ contDiff_const
  exact contDiff_bump.comp (contDiff_id.sub contDiff_const)

theorem hasCompactSupport_packetHat (S : Finset σ) (a : σ → ℝ) (v : σ → X) :
    HasCompactSupport (packetHat S a v) := by
  classical
  unfold packetHat
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    refine HasCompactSupport.add ?_ ih
    exact (hasCompactSupport_bump.comp_homeomorph (Homeomorph.subRight (a s))).smul_right

/-- The packet with frequencies `a s` and vector coefficients `v s`, a Schwartz function. -/
noncomputable def packet [CompleteSpace X] (S : Finset σ) (a : σ → ℝ) (v : σ → X) : 𝓢(ℝ, X) :=
  𝓕⁻ ((hasCompactSupport_packetHat S a v).toSchwartzMap (contDiff_packetHat S a v))

theorem fourier_packet [CompleteSpace X] (S : Finset σ) (a : σ → ℝ) (v : σ → X) :
    𝓕 (packet S a v : ℝ → X) = packetHat S a v := by
  rw [← SchwartzMap.fourier_coe, packet, FourierTransform.fourier_fourierInv_eq]
  rfl

theorem packet_apply [CompleteSpace X] (S : Finset σ) (a : σ → ℝ) (v : σ → X) (x : ℝ) :
    packet S a v x = profile x • ∑ s ∈ S, ex (a s * x) • v s := by
  rw [← fourierInv_packetHat, packet, SchwartzMap.fourierInv_coe]
  rfl

/-- A multiplier whose symbol is constant on the intervals `[a s, a s + 1)` acts on the
coefficients of a packet. -/
theorem mulOp_packet [CompleteSpace X] [CompleteSpace Y] (S : Finset σ) (a : σ → ℝ) (v : σ → X)
    (m : ℝ → X →L[ℂ] Y) (M : σ → X →L[ℂ] Y)
    (hm : ∀ s ∈ S, ∀ ξ ∈ Set.Ico (a s) (a s + 1), m ξ (v s) = M s (v s)) (x : ℝ) :
    mulOp m (packet S a v) x = profile x • ∑ s ∈ S, ex (a s * x) • M s (v s) := by
  rw [← fourierInv_packetHat, mulOp, fourier_packet]
  refine congrArg (fun F : ℝ → Y => 𝓕⁻ F x) (funext fun ξ => ?_)
  simp only [packetHat, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h : bump (ξ - a s) = 0
  · simp [h]
  · have := bump_ne_zero h
    rw [hm s hs ξ ⟨by linarith [this.1], by linarith [this.2]⟩]

end Packet

end SVariationMultipliers
