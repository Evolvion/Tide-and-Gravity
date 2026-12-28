import TidalGravity.Exterior
import TidalGravity.Unit

/-!
# An explicit Schwarzschild exterior at electric order two

The exterior coordinate is h = 1 - v² with v = g / (1 + g). The function H is
the usual quadrupole coefficient multiplied by 1 + g. Its signs follow from
three elementary derivative tests. The normalization is checked separately
from the differential equations for the basis.
-/

open Filter Set
open scoped Topology
namespace TidalGravity.Schwarzschild
open Reference
noncomputable section

/-- Twice the inverse hyperbolic tangent for 0 ≤ v < 1. -/
def logRatio (v : ℝ) : ℝ := Real.log (1 + v) - Real.log (1 - v)

private def remainder (v : ℝ) : ℝ := logRatio v - 2 * v
private def gap (v : ℝ) : ℝ := 6 * v - 4 * v ^ 3 - 3 * (1 - v ^ 2) * logRatio v
private def numerator (v : ℝ) : ℝ := 4 * v ^ 5 - (1 - v ^ 2) * gap v

/-- Scaled vacuum coefficient. The domain used here is the open interval (0,1). -/
def H (v : ℝ) : ℝ := numerator v / (16 * v^5)

variable {v h : ℝ}

private theorem one_sub_sq_pos (hv : v ∈ Ico (0 : ℝ) 1) : 0 < 1 - v^2 := by
  nlinarith [hv.1, hv.2]

theorem ratio_rate (hv : v ∈ Ico (0 : ℝ) 1) :
    HasDerivAt logRatio (2 / (1 - v^2)) v := by
  have ha : 0 < 1 + v := by linarith [hv.1]
  have hb : 0 < 1 - v := by linarith [hv.2]
  have hc := one_sub_sq_pos hv
  have d := hasDerivAt_id' v
  apply ((((d.const_add 1).log ha.ne').fun_sub
    ((d.const_sub 1).log hb.ne'))).congr_deriv
  field_simp
  ring

private theorem remainder_rate (hv : v ∈ Ico (0 : ℝ) 1) :
    HasDerivAt remainder (2 * v^2 / (1 - v^2)) v := by
  have hc := one_sub_sq_pos hv
  apply ((ratio_rate hv).fun_sub ((hasDerivAt_id' v).const_mul 2)).congr_deriv
  field_simp
  ring

private theorem gap_rate (hv : v ∈ Ico (0 : ℝ) 1) :
    HasDerivAt gap (6 * v * remainder v) v := by
  have hc := one_sub_sq_pos hv
  have d := hasDerivAt_id' v
  apply (((d.const_mul 6).fun_sub ((d.fun_pow 3).const_mul 4)).fun_sub
    ((((d.fun_pow 2).const_sub 1).const_mul 3).fun_mul (ratio_rate hv))).congr_deriv
  unfold remainder
  field_simp
  ring

private theorem numerator_rate (hv : v ∈ Ico (0 : ℝ) 1) :
    HasDerivAt numerator (4 * v * (gap v + 4*v^3)) v := by
  have d := hasDerivAt_id' v
  apply (((d.fun_pow 5).const_mul 4).fun_sub
    (((d.fun_pow 2).const_sub 1).fun_mul (gap_rate hv))).congr_deriv
  unfold remainder gap
  ring

private theorem positive_of_rate {f df : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt f (df t) t)
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < df t) (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < f v := by
  have hm : StrictMonoOn f (Ico (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro t ht
    rw [(hd t (Ioo_subset_Ico_self ht)).deriv]
    exact hp t ht
  exact hf ▸ hm (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hv) hv.1

private theorem remainder_pos (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < remainder v := by
  apply positive_of_rate (df := fun t => 2*t^2/(1-t^2)) (by simp [remainder, logRatio])
    (fun _ ht => remainder_rate ht) _ hv
  exact fun _ ht => div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1))
    (one_sub_sq_pos (Ioo_subset_Ico_self ht))

private theorem gap_pos (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < gap v := by
  apply positive_of_rate (df := fun t => 6*t*remainder t) (by simp [gap, logRatio])
    (fun _ ht => gap_rate ht) _ hv
  exact fun _ ht => mul_pos (mul_pos (by norm_num) ht.1) (remainder_pos ht)

private theorem numerator_pos (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < numerator v := by
  apply positive_of_rate (df := fun t => 4*t*(gap t + 4*t^3))
    (by simp [numerator, gap, logRatio]) (fun _ ht => numerator_rate ht) _ hv
  intro t ht
  have := ht.1
  have := gap_pos ht
  positivity

theorem H_bounds (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < H v ∧ H v < 1/4 := by
  have := hv.1
  refine ⟨div_pos (numerator_pos hv) (by positivity), ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 16 * v^5)).mpr
  unfold numerator
  linarith only [mul_pos (one_sub_sq_pos (Ioo_subset_Ico_self hv)) (gap_pos hv)]

theorem H_rate (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt H ((1 - (5 - v^2) * H v) / (v * (1-v^2))) v := by
  have := hv.1
  have := one_sub_sq_pos (Ioo_subset_Ico_self hv)
  apply ((numerator_rate (Ioo_subset_Ico_self hv)).fun_div
    (((hasDerivAt_id' v).fun_pow 5).const_mul 16)
    (show 16 * v^5 ≠ 0 by positivity)).congr_deriv
  unfold H numerator
  field_simp
  ring

theorem H_log (v : ℝ) :
    H v = (3 * (1 - v^2)^2 * logRatio v + 10*v^3 - 6*v) / (16*v^5) := by
  unfold H numerator gap
  ring

theorem H_half : H (1/2) = 2 * ((27 * Real.log 3 - 28) / 16) := by
  rw [H_log, logRatio, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num
  ring

/-- v = g / (1 + g) in the exterior. -/
def coord (h : ℝ) : ℝ := Real.sqrt (1-h)

private def J (h : ℝ) : ℝ := H (coord h)
private def scale (h : ℝ) : ℝ := (1-h) / (h * Real.sqrt h)
private def shape (h : ℝ) : ℝ := h^2 / (15 * coord h ^ 5)

/-- The growing and decaying projected fluxes and normalized metric amplitude ratio. -/
def T (h : ℝ) : ℝ := 4 * scale h
def D (h : ℝ) : ℝ := (4 - (J h)⁻¹) * scale h
def A (h : ℝ) : ℝ := shape h / J h

theorem coord_mem (hh : h ∈ Ioo (0 : ℝ) 1) : coord h ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr hh.2), ?_⟩
  apply (Real.sqrt_lt (sub_nonneg.mpr hh.2.le) zero_le_one).mpr
  linarith [hh.1]

theorem coord_sq (hh : h ∈ Ioo (0 : ℝ) 1) : coord h ^ 2 = 1 - h :=
  Real.sq_sqrt (sub_nonneg.mpr hh.2.le)

private theorem vacuum_z (hh : h ∈ Ioo (0 : ℝ) 1) : z 1 h = 1-h :=
  min_eq_right (by linarith [hh.1])

private theorem vacuum_speed (hh : h ∈ Ioo (0 : ℝ) 1) : speed 1 h = 2*h*(1-h) := by
  rw [speed, vacuum_z hh]
  ring

private theorem speed_positive (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < speed 1 h := by
  rw [vacuum_speed hh]
  exact mul_pos (mul_pos (by norm_num) hh.1) (sub_pos.mpr hh.2)

private theorem scale_pos (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < scale h :=
  div_pos (sub_pos.mpr hh.2) (mul_pos hh.1 (Real.sqrt_pos.mpr hh.1))

private theorem J_bounds (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < J h ∧ J h < 1/4 :=
  H_bounds (coord_mem hh)

private theorem coord_rate (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt coord (-coord h / (2 * (1-h))) h := by
  have hx := sub_pos.mpr hh.2
  have hv := (coord_mem hh).1
  apply (((hasDerivAt_id' h).const_sub 1).sqrt hx.ne').congr_deriv
  change -1 / (2 * coord h) = -coord h / (2 * (1-h))
  field_simp
  linarith [coord_sq hh]

private theorem J_rate (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt J (((4+h) * J h - 1) / speed 1 h) h := by
  have hv := (coord_mem hh).1
  have hx := sub_pos.mpr hh.2
  have hp := hh.1
  apply ((H_rate (coord_mem hh)).comp h (coord_rate hh)).congr_deriv
  rw [coord_sq hh, vacuum_speed hh, sub_sub_cancel]
  unfold J
  field_simp
  ring

private theorem scale_rate (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt scale ((h-3) * scale h / speed 1 h) h := by
  have hp := hh.1
  have hx := sub_pos.mpr hh.2
  have hs := Real.sqrt_pos.mpr hp
  have d := hasDerivAt_id' h
  apply ((d.const_sub 1).fun_div (d.fun_mul (Real.hasDerivAt_sqrt hp.ne'))
    (show h * Real.sqrt h ≠ 0 by positivity)).congr_deriv
  rw [vacuum_speed hh]
  unfold scale
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

private theorem shape_rate (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt shape ((4+h) * shape h / speed 1 h) h := by
  have hv := (coord_mem hh).1
  have hx := sub_pos.mpr hh.2
  have hp := hh.1
  apply (((hasDerivAt_id' h).fun_pow 2).fun_div
    (((coord_rate hh).fun_pow 5).const_mul 15)
    (show 15 * coord h ^ 5 ≠ 0 by positivity)).congr_deriv
  rw [vacuum_speed hh]
  unfold shape
  field_simp
  ring

private theorem scaled_flux (hh : h ∈ Ioo (0 : ℝ) 1) (k : ℝ) :
    flux 4 h (z 1 h) (k * scale h) = (4*h + k - k^2) * scale h := by
  have hp := hh.1
  have hx := sub_pos.mpr hh.2
  rw [flux, vacuum_z hh]
  unfold scale
  field_simp

theorem grow (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt T (flux 4 h (z 1 h) (T h) / speed 1 h) h := by
  apply ((scale_rate hh).const_mul 4).congr_deriv
  rw [T, scaled_flux hh]
  ring

theorem decay (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt D (flux 4 h (z 1 h) (D h) / speed 1 h) h := by
  have hp := (J_bounds hh).1
  have hs := speed_positive hh
  apply ((((J_rate hh).fun_inv hp.ne').const_sub 4).fun_mul (scale_rate hh)).congr_deriv
  rw [D, scaled_flux hh]
  field_simp
  ring

theorem basis (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt A (A h * (h * Real.sqrt h / z 1 h) * (T h - D h) / speed 1 h) h := by
  have hp := (J_bounds hh).1
  have hs := speed_positive hh
  have hx := sub_pos.mpr hh.2
  have ht := hh.1
  have gap_eq : h * Real.sqrt h / z 1 h * (T h - D h) = (J h)⁻¹ := by
    rw [vacuum_z hh, T, D, scale]
    field_simp
    ring
  apply ((shape_rate hh).fun_div (J_rate hh) hp.ne').congr_deriv
  rw [mul_assoc (A h), gap_eq, A]
  field_simp
  ring

theorem positive (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < A h :=
  div_pos (div_pos (sq_pos_of_pos hh.1)
    (mul_pos (by norm_num) (pow_pos (coord_mem hh).1 5))) (J_bounds hh).1

theorem negative (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) : D h < 0 := by
  have hj := J_bounds hh
  have hlt : 4 < (J h)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hj.1]
    linarith [hj.2]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (scale_pos hh)

theorem horizon :
    Tendsto (fun h => h * Real.sqrt h * T h / z 1 h) (𝓝[>] 0) (𝓝 4) := by
  apply (tendsto_const_nhds (x := (4:ℝ))).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh
  have hp := hh.1
  have hx := sub_pos.mpr hh.2
  rw [vacuum_z hh, T, scale]
  field_simp

/-- All six exterior conditions follow from the explicit functions above. -/
def quadrupole : Exterior 4 where
  T := T
  D := D
  A := A
  grow := grow
  decay := decay
  basis := basis
  pos := positive
  neg := negative
  horizon := horizon

variable {U : ℝ}

private theorem denominator_pos (hh : h ∈ Ioo (0 : ℝ) 1) (hu : 0 < U) :
    0 < 1 - J h * (4 - U / scale h) := by
  obtain ⟨hl, hr⟩ := J_bounds hh
  linarith only [hr, mul_pos hl (div_pos hu (scale_pos hh))]

private theorem response_scaled (hh : h ∈ Ioo (0 : ℝ) 1) (hu : 0 < U) :
    quadrupole.response h U =
      shape h * (4 - U / scale h) / (1 - J h * (4 - U / scale h)) := by
  have hj := (J_bounds hh).1
  have hp := scale_pos hh
  change A h * ((T h - U) / (U - D h)) = _
  rw [← mul_div_assoc, div_eq_div_iff (sub_pos.mpr ((negative h hh).trans hu)).ne'
    (denominator_pos hh hu).ne']
  unfold T D A
  field_simp
  ring

private theorem coord_switch : coord (3/4) = 1/2 := by
  unfold coord
  rw [show (1 : ℝ) - 3/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem switch_gap (B : ℝ → ℝ) :
    4 - B (3/4) / scale (3/4) = (8 - Unit.surfaceSlope B) / 2 := by
  unfold Unit.surfaceSlope scale
  field_simp
  ring

private theorem switch_pos {B : ℝ → ℝ} (hb : 0 < Unit.surfaceSlope B) : 0 < B (3/4) :=
  pos_of_mul_pos_right hb (by positivity)

theorem switch_denominator {B : ℝ → ℝ} (hb : 0 < Unit.surfaceSlope B) :
    0 < 1 - (27 * Real.log 3 - 28) / 16 * (8 - Unit.surfaceSlope B) := by
  have h := denominator_pos (h := 3/4) (by norm_num) (switch_pos hb)
  rw [switch_gap B, J, coord_switch, H_half] at h
  linarith only [h]

/-- At the unit cap, the explicit vacuum matches the quadrupole normalization
without any independent denominator or matching hypothesis. -/
theorem threshold_eq_exterior {B : ℝ → ℝ} (hb : 0 < Unit.surfaceSlope B) :
    quadrupole.threshold (1/4) B = Unit.exterior (Unit.surfaceSlope B) := by
  rw [Exterior.threshold, show (1 : ℝ) - 1/4 = 3/4 by norm_num,
    response_scaled (by norm_num) (switch_pos hb), switch_gap B, J, shape, coord_switch,
    H_half, Unit.exterior]
  congr 1 <;> ring

/-- The complete unit-cap threshold for any exact reference branch. -/
theorem unit_threshold {B : ℝ → ℝ} (s : Branch (1/4) 4 B) :
    quadrupole.threshold (1/4) B = Unit.threshold ∧
    2.40020944961962586 < quadrupole.threshold (1/4) B ∧
    quadrupole.threshold (1/4) B < 2.40020944961962587 := by
  have hb : 0 < B (3/4) := s.pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy : 0 < Unit.surfaceSlope B := by unfold Unit.surfaceSlope; positivity
  have sol := s.toSolution
  have ht := s.start
  rw [show (1 : ℝ) - 2 * (1/4) = 1/2 by norm_num] at sol ht
  exact Unit.reference_threshold sol ht (threshold_eq_exterior hy)

/-- Euler normalization of the quadrupole coefficient, after reflecting the
integration variable. This is the integral form of ₂F₁(1,3;6;2g/(1+2g))/(5(1+2g)). -/
def coefficient (g : ℝ) : ℝ := ∫ t in (0:ℝ)..1, 6*t^2*(1-t)^2/(1+2*g*t)

private def primitive (k t : ℝ) : ℝ :=
  6 * (k^4/4 * t^4 - ((2*k+1)*k^3/3) * t^3 + ((k+1)^2*k^2/2) * t^2 -
    ((k+1)^2*k) * t + (k+1)^2 * Real.log (1+k*t)) / k^5

private theorem primitive_rate {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    HasDerivAt (primitive k) (6*t^2*(1-t)^2/(1+k*t)) t := by
  have hn : 0 < 1+k*t := by positivity
  have d := hasDerivAt_id' t
  have d₁ := (d.fun_pow 4).const_mul (k^4/4)
  have d₂ := (d.fun_pow 3).const_mul ((2*k+1)*k^3/3)
  have d₃ := (d.fun_pow 2).const_mul ((k+1)^2*k^2/2)
  have d₄ := d.const_mul ((k+1)^2*k)
  have d₅ := (((d.const_mul k).const_add 1).log hn.ne').const_mul ((k+1)^2)
  have dp := (((((d₁.fun_sub d₂).fun_add d₃).fun_sub d₄).fun_add d₅).const_mul 6).div_const
    (k^5)
  apply dp.congr_deriv
  field_simp
  ring

/-- Direct evaluation of the Euler integral. -/
theorem coefficient_log {g : ℝ} (hg : 0 < g) :
    coefficient g =
    (3*(1+2*g)^2 * Real.log (1+2*g) + 4*g^4 - 8*g^3 - 18*g^2 - 6*g) / (16*g^5) := by
  have hc : ContinuousOn (fun t : ℝ => 6*t^2*(1-t)^2/(1+2*g*t)) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have := ht.1
    positivity
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (primitive (2*g)) (6*t^2*(1-t)^2/(1+2*g*t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact primitive_rate (by positivity) ht.1
  unfold coefficient
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold primitive
  simp only [mul_zero, mul_one, add_zero, Real.log_one, zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0)]
  field_simp
  ring

/-- The earlier logarithmic function and the independently normalized Euler integral agree. -/
theorem coefficient_H {g : ℝ} (hg : 0 < g) :
    coefficient g = H (g/(1+g)) / (1+g) := by
  have hv : g/(1+g) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hw : 0 < g/(1+g) := by positivity
  have eq : logRatio (g/(1+g)) = Real.log (1+2*g) := by
    rw [logRatio, ← Real.log_div (by positivity) (sub_pos.mpr hv).ne']
    congr 1
    rw [div_eq_iff (sub_pos.mpr hv).ne']
    field_simp
    ring
  rw [coefficient_log hg, H_log, eq]
  field_simp
  ring

/-- Exterior logarithmic lapse gradient as a function of the radial metric. -/
def gravity (h : ℝ) : ℝ := coord h / (1 - coord h)

/-- Projected slope reconstructed from the vacuum flux. -/
def projected (h U : ℝ) : ℝ := (1 + gravity h) * h * Real.sqrt h * U / (1 - h)

/-- The quadrupole gap used in the matching formula. -/
def margin (h U : ℝ) : ℝ := 4 + 4 * gravity h - projected h U

theorem gravity_pos (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < gravity h :=
  div_pos (coord_mem hh).1 (sub_pos.mpr (coord_mem hh).2)

theorem coord_gravity (hh : h ∈ Ioo (0 : ℝ) 1) : coord h = gravity h / (1 + gravity h) := by
  have hg := gravity_pos hh
  have hv := sub_pos.mpr (coord_mem hh).2
  rw [eq_div_iff (by positivity)]
  unfold gravity
  field_simp
  ring

private theorem coefficient_scaled (hh : h ∈ Ioo (0 : ℝ) 1) :
    coefficient (gravity h) = J h / (1+gravity h) := by
  rw [coefficient_H (gravity_pos hh), ← coord_gravity hh, J]

private theorem shape_gravity (hh : h ∈ Ioo (0 : ℝ) 1) :
    shape h = (1 + 2 * gravity h)^2 * (1 + gravity h) / (15 * gravity h ^ 5) := by
  have hg := gravity_pos hh
  have hv : h = 1 - coord h ^ 2 := by rw [coord_sq hh, sub_sub_cancel]
  unfold shape
  conv_lhs => lhs; rw [hv]
  rw [coord_gravity hh]
  field_simp
  ring

private theorem margin_scaled (hh : h ∈ Ioo (0 : ℝ) 1) (U : ℝ) :
    margin h U = (1 + gravity h) * (4 - U / scale h) := by
  have hp := hh.1
  have hx := sub_pos.mpr hh.2
  unfold margin projected scale
  field_simp

private theorem coefficient_margin (hh : h ∈ Ioo (0 : ℝ) 1) (U : ℝ) :
    coefficient (gravity h) * margin h U = J h * (4 - U / scale h) := by
  have hg := gravity_pos hh
  rw [coefficient_scaled hh, margin_scaled hh]
  field_simp

/-- All positive physical fluxes use the positive-denominator branch. -/
theorem matching_denominator_pos (hh : h ∈ Ioo (0 : ℝ) 1) (hu : 0 < U) :
    0 < 1 - coefficient (gravity h) * margin h U := by
  rw [coefficient_margin hh]
  exact denominator_pos hh hu

/-- The general quadrupole formula with its Euler integral normalization.
Here g = gravity h, Y = projected h U and e = margin h U. -/
theorem response_eq (hh : h ∈ Ioo (0 : ℝ) 1) (hu : 0 < U) :
    quadrupole.response h U =
      (1 + 2 * gravity h)^2 * margin h U /
        (15 * gravity h^5 * (1 - coefficient (gravity h) * margin h U)) := by
  have hg := gravity_pos hh
  have hd := denominator_pos hh hu
  rw [response_scaled hh hu, shape_gravity hh, coefficient_margin hh, margin_scaled hh]
  field_simp

end
end TidalGravity.Schwarzschild
