import TidalGravity.Reference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The unit cap and the electric quadrupole

We solve only the inner reference branch, through the switch to vacuum.
The exterior response convention is specified by the function `exterior`.
No numerical approximation is an input to the bounds.
-/

noncomputable section

open Set TidalGravity.Reference

namespace TidalGravity.Unit

/-- Projected slope for the constant unit field. -/
def slope (h : ℝ) : ℝ := 2 * h + 3 * Real.sqrt (2 * h)

/-- Flux on the constant-control branch. -/
def profile (h : ℝ) : ℝ := slope h / (8 * h * Real.sqrt h)

/-- Inverting the flux normalization at the matching point. -/
def surfaceSlope (B : ℝ → ℝ) : ℝ := 8 * (3/4) * Real.sqrt (3/4) * B (3/4)

/-- The exterior electric response for the conventional normalization at C = 1/3. -/
def exterior (Y : ℝ) : ℝ :=
  (9/15) * (8 - Y) / (1 - (27 * Real.log 3 - 28) / 16 * (8 - Y))

def unitSlope : ℝ := 3/2 + 3 * Real.sqrt (3/2)

def threshold : ℝ := exterior unitSlope

private theorem fixed_control {h : ℝ} (hh : h ≤ 3/4) : z (1/4) h = 1/4 :=
  min_eq_left (by linarith)

private theorem inner_speed {h : ℝ} (hh : h ∈ Ioo (1/2 : ℝ) (3/4)) :
    0 < speed (1/4) h :=
  speed_pos (by linarith [hh.1]) ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem profile_trace : profile (1/2) = N (1/4) 4 (1/2) := by
  unfold profile slope N m
  rw [fixed_control (by norm_num)]
  norm_num
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  ring

theorem profile_rate (h : ℝ) (hh : h ∈ Ioo (1/2 : ℝ) (3/4)) :
    HasDerivAt profile (flux 4 h (z (1/4) h) (profile h) / speed (1/4) h) h := by
  have hp : 0 < h := by linarith [hh.1]
  have hs := Real.sqrt_pos.mpr hp
  have hd := (hasDerivAt_id' h).const_mul 2
  have hy : HasDerivAt slope (2 * 1 + 3 * (2 * 1 / (2 * Real.sqrt (2 * h)))) h :=
    hd.fun_add ((hd.sqrt (show 2 * h ≠ 0 by positivity)).const_mul 3)
  have he := ((hasDerivAt_id' h).const_mul 8).fun_mul (Real.hasDerivAt_sqrt hp.ne')
  apply (hy.fun_div he (show 8 * h * Real.sqrt h ≠ 0 by positivity)).congr_deriv
  rw [eq_div_iff (inner_speed hh).ne']
  unfold profile slope flux speed
  rw [fixed_control hh.2.le]
  have ht : 0 < Real.sqrt (2*h) := by positivity
  field_simp
  ring_nf
  rw [show Real.sqrt (h * 2) ^ 3 = Real.sqrt (h * 2) ^ 2 * Real.sqrt (h * 2) by ring,
    Real.sq_sqrt hp.le, Real.sq_sqrt (show 0 ≤ h * 2 by positivity)]
  ring

theorem profile_continuous : ContinuousOn profile (Icc (1/2 : ℝ) (3/4)) := by
  have hc : Continuous slope :=
    (continuous_const.mul continuous_id).add (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
  apply hc.continuousOn.div
    ((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn
  intro t ht
  have hp : 0 < t := by linarith [ht.1]
  change 8 * t * Real.sqrt t ≠ 0
  positivity

private theorem profile_scaled (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) (3/4)) :
    1 < t * Real.sqrt t * profile t / z (1/4) t := by
  have hp : 0 < t := by linarith [ht.1]
  have hs : 1 < Real.sqrt (2*t) := (Real.lt_sqrt (by norm_num)).mpr (by linarith [ht.1])
  rw [fixed_control ht.2.le]
  unfold profile slope
  field_simp
  rw [mul_comm (2 : ℝ) t] at hs
  linarith [ht.1]

section Inner

variable {B : ℝ → ℝ}
  (hc : ContinuousOn B (Icc (1/2 : ℝ) (3/4)))
  (htrace : B (1/2) = N (1/4) 4 (1/2))
  (hode : ∀ t ∈ Ioo (1/2 : ℝ) (3/4),
    HasDerivAt B (flux 4 t (z (1/4) t) (B t) / speed (1/4) t) t)

include hc htrace hode

/-- The trace and the scalar equation already force positivity on the inner branch. -/
private theorem inner_positive (x : ℝ) (hx : x ∈ Ioo (1/2 : ℝ) (3/4)) : 0 < B x := by
  let k := fun t => (t * Real.sqrt t * B t / z (1/4) t - 1) / speed (1/4) t
  have hstart : 0 < B (1/2) := by
    rw [htrace]
    exact N_pos (by norm_num) (by norm_num) (by norm_num)
  have hk : ContinuousOn k (Ioo (1/2 : ℝ) (3/4)) := by
    have hnum := (continuous_id.mul Real.continuous_sqrt).continuousOn.mul
      (hc.mono Ioo_subset_Icc_self)
    have hdiv := hnum.div (continuous_z (1/4)).continuousOn
      (fun t ht => (z_pos (by norm_num) (by linarith [ht.2] : t < 1)).ne')
    exact (hdiv.sub continuousOn_const).div (continuous_speed _).continuousOn
      (fun _ ht => (inner_speed ht).ne')
  have sub : Ioo (1/2 : ℝ) x ⊆ Ioo (1/2 : ℝ) (3/4) := Ioo_subset_Ioo le_rfl hx.2.le
  apply positive_at_right hx.1 (hc.mono (Icc_subset_Icc le_rfl hx.2.le)) hstart hk hx.2
    (fun t ht => (hode t (sub ht)).differentiableAt)
  intro t ht
  have hp : 0 < t := by linarith [ht.1]
  have hspeed := inner_speed (sub ht)
  have hz : 0 < z (1/4) t := z_pos (by norm_num) (by linarith [(sub ht).2])
  rw [(hode t (sub ht)).deriv]
  unfold k flux
  convert (div_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hz)
    (Real.sqrt_pos.mpr hp)) hspeed).le using 1
  ring

/-- Uniqueness up to and including the switching point. There is no assumption
on the derivative at the singular trace or on a continuation into vacuum. -/
theorem reference_inner_eq : EqOn B profile (Icc (1/2 : ℝ) (3/4)) := by
  let V := fun t => (B t - profile t) * (B t - profile t)
  have cv : ContinuousOn V (Icc (1/2 : ℝ) (3/4)) :=
    (hc.sub profile_continuous).mul (hc.sub profile_continuous)
  have dv (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) (3/4)) :
      HasDerivAt V
        (2 * V t * (1 - t * Real.sqrt t * (B t + profile t) / z (1/4) t) / speed (1/4) t) t := by
    have d := (hode t ht).fun_sub (profile_rate t ht)
    rw [← sub_div, flux_sub] at d
    unfold V
    apply (d.fun_mul d).congr_deriv
    ring
  have anti : AntitoneOn V (Icc (1/2 : ℝ) (3/4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cv
    · rw [interior_Icc]
      exact fun t ht => (dv t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    have hz : 0 < z (1/4) t := z_pos (by norm_num) (by linarith [ht.2])
    have hsum : profile t < B t + profile t :=
      lt_add_of_pos_left _ (inner_positive hc htrace hode t ht)
    have hbig := (profile_scaled t ht).trans (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hsum (mul_pos hp (Real.sqrt_pos.mpr hp))) hz)
    have hV : 0 ≤ V t := mul_self_nonneg _
    rw [(dv t ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hbig.le))
      (inner_speed ht).le
  intro t ht
  have h := anti (left_mem_Icc.mpr (by norm_num)) ht ht.1
  unfold V at h
  rw [htrace, profile_trace, sub_self, zero_mul] at h
  nlinarith only [h, sq_nonneg (B t - profile t)]

theorem reference_switch :
    B (3/4) = (1/4) * unitSlope / (2 * (3/4) * Real.sqrt (3/4)) := by
  rw [reference_inner_eq hc htrace hode (show (3/4 : ℝ) ∈ Icc (1/2 : ℝ) (3/4) by norm_num)]
  unfold profile slope unitSlope
  rw [show (2 : ℝ) * (3/4) = 3/2 by norm_num]
  ring

theorem surfaceSlope_eq : surfaceSlope B = unitSlope := by
  unfold surfaceSlope
  rw [reference_switch hc htrace hode]
  field_simp
  ring

end Inner

/-- Bound log 3 by expanding at x = 1/2 in log ((1+x)/(1-x)). -/
theorem log_three_bounds :
    1.09861228866810969139 < Real.log 3 ∧ Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le (x := 1/2) (by norm_num) 36
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

theorem threshold_with_denominator :
    0 < 1 - (27 * Real.log 3 - 28) / 16 * (8 - unitSlope) ∧
    2.40020944961962586 < threshold ∧ threshold < 2.40020944961962587 := by
  obtain ⟨l₁, l₂⟩ := log_three_bounds
  have r₁ : 1.22474487139158904909 < Real.sqrt (3/2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have r₂ : Real.sqrt (3/2) < 1.22474487139158904910 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  let d := (27 * Real.log 3 - 28) / 16
  let e := 8 - unitSlope
  have d₁ : 0.10390823712743510421 < d := by unfold d; linarith
  have d₂ : d < 0.10390823712743510425 := by unfold d; linarith
  have e₁ : 2.82576538582523285269 < e := by unfold e unitSlope; linarith
  have e₂ : e < 2.82576538582523285274 := by unfold e unitSlope; linarith
  have lo := mul_lt_mul_of_pos_left e₁ (by linarith : 0 < d)
  have hi := mul_lt_mul_of_pos_left e₂ (by linarith : 0 < d)
  have den : 0 < 1 - d * e := by linarith
  refine ⟨den, ?_⟩
  change _ < 9/15 * e / (1 - d*e) ∧ 9/15 * e / (1 - d*e) < _
  rw [lt_div_iff₀ den, div_lt_iff₀ den]
  constructor <;> linarith

theorem threshold_bounds :
    2.40020944961962586 < threshold ∧ threshold < 2.40020944961962587 :=
  threshold_with_denominator.2

theorem threshold_d8 : 2.40020944 ≤ threshold ∧ threshold < 2.40020945 := by
  obtain ⟨lo, hi⟩ := threshold_bounds
  constructor <;> linarith

/-- Apply the inner uniqueness theorem to the reference used in the full comparison.
The explicit equality of traces is stronger than the lower trace inequality in Solution.
The exterior normalization is the only additional matching input. -/
theorem reference_threshold {B : ℝ → ℝ} {Λ : ℝ}
    (sol : Solution (1/4) 4 (1/2) B)
    (htrace : B (1/2) = N (1/4) 4 (1/2))
    (hmatch : Λ = exterior (surfaceSlope B)) :
    Λ = threshold ∧ 2.40020944961962586 < Λ ∧ Λ < 2.40020944961962587 := by
  have he : surfaceSlope B = unitSlope := by
    refine surfaceSlope_eq (sol.continuous.mono (Icc_subset_Ico_right (by norm_num))) htrace ?_
    exact fun t ht => sol.ode t ⟨ht.1, by linarith [ht.2]⟩
  rw [hmatch, he]
  exact ⟨rfl, threshold_bounds⟩

end TidalGravity.Unit

end
