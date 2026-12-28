import TidalGravity.MetricTide

/-! Match H and J = dH/d(log r) at a possibly self-bound surface.
No tidal slope or flux appears in the definition of a match. -/

open Set
namespace TidalGravity
noncomputable section
namespace Vacuum

def metricH (b : Mode) (t : ℝ) : ℝ := b.W t / D t
def totalH (n : ℕ) (y t : ℝ) : ℝ :=
  metricH (grow n) t + (odd n * y) * metricH (decay n) t

/-- Schwarzschild vacuum, X = r/M − 1. J is the radial derivative
with respect to log r, as it is on the interior. -/
def metricJ (b : Mode) (t : ℝ) : ℝ :=
  (t+1) * ((b.V t * D t - b.W t * (2*t))/D t^2)

theorem metric_rates {b : Mode} {n : ℕ} (e : Solves b n) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (metricH b) (metricJ b t/(t+1)) t ∧
    HasDerivAt (metricJ b) ((-((t+1)/(t-1))*metricJ b t +
      ((index n+2)*((t+1)/(t-1)) + 4/(t-1)^2)*metricH b t)/(t+1)) t := by
  have hd := D_pos ht
  have hm := sub_pos.mpr ht
  have hp : 0 < t+1 := by linarith
  have dr := D_rate t
  have dt := hasDerivAt_id' t
  have dw := e.first t ht
  have dv := e.second t ht
  refine ⟨(dw.fun_div dr hd.ne').congr_deriv ?_,?_⟩
  · rw [metricJ,mul_div_cancel_left₀ _ hp.ne']
  have dn := (dv.fun_mul dr).fun_sub (dw.fun_mul (dt.const_mul 2))
  apply ((dt.add_const 1).fun_mul (dn.fun_div (dr.pow 2) (pow_ne_zero _ hd.ne'))).congr_deriv
  simp only [Pi.pow_apply]
  unfold metricJ metricH
  field_simp
  unfold D
  ring

open scoped Topology in
/-- Unit leading amplitudes in powers of r/M, at all orders. -/
theorem metric_normalization (n : ℕ) :
    Filter.Tendsto (fun t => metricH (grow n) t / (t+1)^(n+2)) Filter.atTop (𝓝 1) ∧
    Filter.Tendsto (fun t => metricH (decay n) t * (t+1)^(n+3)) Filter.atTop (𝓝 1) := by
  have h : Filter.Tendsto (fun t : ℝ => (t+1)/t) Filter.atTop (𝓝 1) := by
    have r := Filter.Tendsto.const_add 1 (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at r
    apply r.congr'
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  constructor
  · have s := ((grow_leading n).1.div factor_limit one_ne_zero).div (h.pow (n+2))
      (by simp)
    rw [one_pow,div_one,div_one] at s
    apply s.congr'
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
    have hh := D_pos hx
    have ht := zero_lt_one.trans hx
    simp only [Pi.div_apply,metricH,factor,pow_add,div_pow]
    field_simp
  · have s := ((decay_leading n).div factor_limit one_ne_zero).mul (h.pow (n+3))
    rw [one_pow,div_one,mul_one] at s
    apply s.congr'
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
    have hh := D_pos hx
    have ht := zero_lt_one.trans hx
    simp only [Pi.div_apply,metricH,factor,pow_add,div_pow]
    field_simp

variable {h C k c : ℝ}

theorem surface_geometry (hu : 0 < C) (hf : 0 < 1-2*C)
    (hh : h = (1-2*C)/(1-C)^2) :
    h ∈ Ioo (0:ℝ) 1 ∧ X h = 1/C-1 ∧
    (1-h)*X h / √h = C^2 / √(1-2*C) * (X h + 1) ∧
    2*X h*(X h+1) / D (X h) = 2 + 2*C/(1-2*C) := by
  have hc : 0 < 1-C := by linarith
  have hs : 1-h = (C/(1-C))^2 := by rw [hh]; field_simp; ring
  have hx : X h = 1/C-1 := by
    rw [X,hs,Real.sqrt_sq (by positivity)]
    field_simp
  refine ⟨⟨by rw [hh]; positivity,sub_pos.mp (by rw [hs]; positivity)⟩,hx,?_,?_⟩
  · rw [hs,hx,hh,Real.sqrt_div hf.le,Real.sqrt_sq hc.le]
    field_simp
    ring
  · have eq : D (X h) = (1-2*C)/C^2 := by rw [D,hx]; field_simp; ring
    rw [eq,hx]
    field_simp
    ring

private theorem mode_match {b : Mode} {n : ℕ} (sol : Solves b n) (hx : 1 < X h)
    (hp : 0 < b.W (X h)) (hk : (1-h)*X h / √h = k*(X h+1))
    (hc : 2*X h*(X h+1) / D (X h) = c) :
    DifferentiableAt ℝ (metricH b) (X h) ∧
    k*((X h+1)*deriv (metricH b) (X h)+c*metricH b (X h)) =
      fluxOf b h*metricH b (X h) := by
  have hd := D_pos hx
  have d := ((sol.first (X h) hx).fun_div (D_rate _) hd.ne')
  have hf : fluxOf b h = k*(X h+1)*b.V (X h)/b.W (X h) := by
    rw [← hk, fluxOf]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨d.differentiableAt,?_⟩
  rw [hf,← hc]
  unfold metricH
  rw [d.deriv]
  field_simp
  ring

theorem combination (n : ℕ) (y : ℝ) (hh : h ∈ Ioo (0:ℝ) 1)
    (hk : (1-h)*X h / √h = k*(X h+1))
    (hc : 2*X h*(X h+1) / D (X h) = c) :
    k*((X h+1)*deriv (totalH n y) (X h)+c*totalH n y (X h)) =
      (exterior n).T h*metricH (grow n) (X h) +
      (odd n*y)*((exterior n).D h*metricH (decay n) (X h)) := by
  have hx := X_gt hh
  obtain ⟨dg,eg⟩ := mode_match (grow_ode n) hx (grow_pos n hx).1 hk hc
  obtain ⟨dd,ed⟩ := mode_match (decay_ode n) hx (decay_pos n hx) hk hc
  have d := dg.hasDerivAt.fun_add (dd.hasDerivAt.const_mul (odd n*y))
  change _ = fluxOf (grow n) h*_ + _*(fluxOf (decay n) h*_)
  rw [← eg,← ed]
  unfold totalH
  rw [d.deriv]
  ring

end Vacuum

private theorem match_algebra {H J k c U T V g d o y j : ℝ}
    (hH : 0 < H) (hk : 0 < k) (hg : 0 < g) (hd : 0 < d)
    (ho : 0 < o) (ht : 0 < T) (hv : V < 0) (hu : 0 < U)
    (h : k*(J+c*H) = U*H)
    (e : k*(j+c*(g+o*y*d)) = T*g+o*y*(V*d)) :
    (∃ a : ℝ, 0 < a ∧ H = a*(g+o*y*d) ∧ J = a*j) ↔
      g/(o*d)*((T-U)/(U-V)) = y := by
  have hp := sub_pos.mpr (hv.trans hu)
  have ht' := sub_pos.mpr (hv.trans ht)
  have eq : g/(o*d)*((T-U)/(U-V)) = y ↔ U*(g+o*y*d) = T*g+o*y*(V*d) := by
    rw [div_mul_div_comm,div_eq_iff (by positivity)]
    constructor <;> intro he <;> linarith only [he]
  rw [eq,← e]
  constructor
  · rintro ⟨a,ha,eh,ej⟩
    rw [eh,ej] at h
    apply mul_left_cancel₀ ha.ne'
    linear_combination -h
  · intro hm
    have pos : 0 < g+o*y*d := by
      apply pos_of_mul_pos_right _ hp.le
      linarith only [mul_pos ht' hg,hm,e]
    refine ⟨H/(g+o*y*d),div_pos hH pos,(div_mul_cancel₀ _ pos.ne').symm,?_⟩
    have r := congrArg (fun x => x*(g+o*y*d)) h
    have s := congrArg (fun x => x*H) hm
    field_simp
    apply mul_left_cancel₀ hk.ne'
    linear_combination r + s

namespace MetricTide
open Vacuum

def transmittedJ (d : MetricTide) := d.J 0 - (d.E 0 / d.u 0)*d.H 0

/-- At the surface in X = r/M − 1 the exterior is proportional to the
unit growing metric mode plus (2ℓ−1)!! y times the unit decaying mode.
The same normalization must match both H and its transmitted derivative. -/
def Matches (d : MetricTide) (n : ℕ) (y : ℝ) : Prop :=
  let t := 1 / d.u 0 - 1
  ∃ a : ℝ, 0 < a ∧ d.H 0 = a * totalH n y t ∧
    d.transmittedJ = a * ((t+1) * deriv (totalH n y) t)

variable {d : MetricTide} {n : ℕ}

private theorem Input.surface_flux (m : d.Input n) :
    d.u 0^2 / √(1-2*d.u 0) *
    (d.transmittedJ+(2+2*d.u 0/(1-2*d.u 0))*d.H 0) = d.star.U 0*d.H 0 := by
  have hf : 0 < 1-2*d.u 0 := m.horizon _ le_rfl
  have hu := m.mass 0 le_rfl
  have hh := (m.no_node le_rfl).1
  have norm : d.star.g 0^2 * (√(d.star.f 0))^3 = d.u 0^2 / √(1-2*d.u 0) := by
    change ((d.u 0+d.P 0)/(1-2*d.u 0))^2*(√(1-2*d.u 0))^3 = _
    rw [m.surface,add_zero]
    have aux (a b : ℝ) (hb : 0 < b) : (a/b)^2 * (√b)^3 = a^2/√b := by
      have hs := Real.sqrt_pos.mpr hb
      field_simp
      rw [show (√b)^4 = b^2 by rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hb.le]]
    exact aux _ _ hf
  rw [Profile.U,norm,mul_assoc]
  congr 1
  change _ = (d.J 0-((d.E 0+3*d.P 0)/(d.u 0+d.P 0)-2-
    2*((d.u 0+d.P 0)/(1-2*d.u 0)))*d.H 0)/d.H 0*d.H 0
  rw [div_mul_cancel₀ _ hh.ne',m.surface,transmittedJ]
  ring

/-- The measured response is exactly the unique coefficient that matches
the raw perturbation and its vacuum-side derivative, including the jump. -/
theorem Input.matches_iff (m : d.Input n) (y : ℝ) :
    d.Matches n y ↔ deform (exterior n) d.star = y := by
  have hf : 0 < 1-2*d.u 0 := m.horizon _ le_rfl
  have hu := m.mass 0 le_rfl
  have h : d.star.h 0 = (1-2*d.u 0)/(1-d.u 0)^2 := by
    change (1-2*d.u 0)/(1-d.u 0+d.P 0)^2 = _
    rw [m.surface,add_zero]
  obtain ⟨hh,hx,hk,hc⟩ := surface_geometry hu hf h
  have hX := X_gt hh
  have hd := D_pos hX
  have ho := odd_pos n
  have hg := (grow_pos n hX).1
  have he := decay_pos n hX
  have ha : (exterior n).A (d.star.h 0) =
      metricH (grow n) (X (d.star.h 0))/(odd n*metricH (decay n) (X (d.star.h 0))) := by
    change amplitude n _ = _
    unfold amplitude metricH
    field_simp
  have hg' := div_pos hg hd
  have he' := div_pos he hd
  rw [Matches,← hx,deform,Exterior.response,ha]
  exact match_algebra (m.no_node le_rfl).1 (by positivity) hg' he' ho
    ((exterior n).growing_pos (index_pos n) hh) ((exterior n).neg _ hh)
    (m.project.positive (index_pos n) le_rfl) m.surface_flux (combination n y hh hk hc)

end MetricTide
end
end TidalGravity
