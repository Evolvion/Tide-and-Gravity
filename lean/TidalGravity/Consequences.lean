import TidalGravity.MetricTide
import TidalGravity.Normalization

/-! The inferences in the paper in the same normalization as the sharp
multipole theorem. The radius and the lapse below are normalized at the
surface. Their product is exp τ. -/

open Set Filter MeasureTheory
namespace TidalGravity
noncomputable section

namespace Profile
variable {p : Profile} {L w : ℝ}

/-- Logarithm of areal radius, in units R = 1. -/
def logR (p : Profile) (w : ℝ) := ∫ t in (0:ℝ)..w, (1+p.g t)⁻¹
def radius (p : Profile) (w : ℝ) := Real.exp (p.logR w)
def lapse (p : Profile) (w : ℝ) := Real.exp (w-p.logR w)
def optical (p : Profile) (w : ℝ) := p.radius w / p.lapse w

theorem Regular.radial_rate (m : p.Regular L) (hw : w < 0) :
    HasDerivAt p.logR (1+p.g w)⁻¹ w := by
  let f := fun t => (1+p.g t)⁻¹
  have c : ContinuousOn f (Icc (w-1) 0) := by
    have d := (m.g_ac (show w-1 ≤ 0 by linarith)).continuousOn
    rw [uIcc_of_le (by linarith : w-1 ≤ 0)] at d
    exact (continuousOn_const.add d).inv₀ (fun _ ht => (add_pos one_pos (m.g_pos ht.2)).ne')
  have i : IntervalIntegrable f volume 0 w :=
    (c.mono (show Icc w 0 ⊆ Icc (w-1) 0 from Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
      hw.le |>.symm
  have co := c.mono Ioo_subset_Icc_self
  have hi : w ∈ Ioo (w-1) 0 := ⟨by linarith,hw⟩
  exact intervalIntegral.integral_hasDerivAt_right i
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo co w hi)
    (co.continuousAt (isOpen_Ioo.mem_nhds hi))

theorem Regular.optical_rate (m : p.Regular L) (hw : w < 0) :
    HasDerivAt p.optical (p.optical w * ((1-p.g w)/(1+p.g w))) w := by
  have e : p.optical = fun t => Real.exp (2*p.logR t - t) := by
    ext t
    rw [optical,radius,lapse,← Real.exp_sub]
    ring_nf
  rw [e]
  have hg := m.g_pos hw.le
  apply (((m.radial_rate hw).const_mul 2).fun_sub (hasDerivAt_id' w)).exp.congr_deriv
  field_simp
  ring

/-- The null and radial Euler--Lagrange equations for a circular orbit
in the equatorial plane. The time and azimuthal velocities are constants. -/
def Circular (p : Profile) (w : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (p.radius w*b)^2 - (p.lapse w*a)^2 = 0 ∧
    HasDerivAt (fun t => (p.radius t*b)^2 - (p.lapse t*a)^2) 0 w

theorem Regular.orbit (m : p.Regular L) (hw : w < 0) (hg : p.g w = 1) :
    p.Circular w ∧ HasDerivAt p.optical 0 w := by
  have h := m.radial_rate hw
  rw [hg] at h
  have hr : HasDerivAt p.radius (p.radius w * (1+(1:ℝ))⁻¹) w := h.exp
  have hc : HasDerivAt p.lapse (p.lapse w * (1-(1+(1:ℝ))⁻¹)) w :=
    ((hasDerivAt_id' w).fun_sub h).exp
  refine ⟨⟨p.radius w,p.lapse w,Real.exp_pos _,Real.exp_pos _,by ring,?_⟩,?_⟩
  · apply (((hr.mul_const _).pow 2).fun_sub ((hc.mul_const _).pow 2)).congr_deriv
    ring
  simpa only [hg,sub_self,zero_div,mul_zero] using m.optical_rate hw

end Profile
namespace MetricTide.Input
variable {d : MetricTide} {n : ℕ} {G : ℝ}

theorem infer (m : d.Input n) (hG : 0 < G) (htop : G ≤ 2)
    (obs : deform (Vacuum.exterior n) d.star ≤ Lstar (Vacuum.exterior n) G) :
    G < d.star.peak :=
  lt_of_not_ge fun h => (m.electric hG htop (m.project.cap_iff.mp h)).not_ge obs

/-- Given compactness C = u(0), the threshold at the surface field
can force a strictly stronger field in the interior. -/
theorem inside (m : d.Input n) (htop : d.u 0/(1-2*d.u 0) ≤ 2)
    (obs : deform (Vacuum.exterior n) d.star ≤
      Lstar (Vacuum.exterior n) (d.u 0/(1-2*d.u 0))) :
    ∃ t < 0, d.star.g 0 < d.star.g t := by
  have e : d.u 0/(1-2*d.u 0) = d.star.g 0 := by
    change _ = (d.u 0+d.P 0)/(1-2*d.u 0)
    rw [m.surface,add_zero]
  rw [e] at htop obs
  have lt := m.infer (m.g_pos le_rfl) htop obs
  obtain ⟨t,ht,eq⟩ := m.project.peak_attained.1
  rw [← eq] at lt
  exact ⟨t,lt_of_le_of_ne ht (by intro h; rw [h] at lt; exact lt.false),lt⟩

/-- The exact optical test, with C < 1/3 giving a second distinct orbit. -/
theorem optical_test (m : d.Input 0)
    (obs : deform (Vacuum.exterior 0) d.star ≤ Lstar (Vacuum.exterior 0) 1) :
    1 < d.star.peak ∧ ∃ a < 0, d.star.Circular a ∧
    (d.u 0 < 1/3 → ∃ b ∈ Ioo a 0, d.star.Circular b) := by
  refine ⟨m.infer zero_lt_one (by norm_num) obs,?_⟩
  have h := Field.pressure_identity (m.horizon 0 le_rfl) (m.g_pos le_rfl).le
    (m.project.field le_rfl) (m.project.h_formula le_rfl)
  rw [m.project.surface] at h
  have hx := m.project.x_pos le_rfl
  unfold Profile.x at hx
  have hh : d.star.h 0 ∈ Ioo (0:ℝ) 1 := ⟨m.project.h_pos le_rfl,by linarith⟩
  rw [deform,Vacuum.same_response hh,Vacuum.optical_value.1] at obs
  obtain ⟨a,ha,ea,hb⟩ := m.light_orbits obs
  refine ⟨a,ha,(m.project.orbit ha ea).1,fun u => ?_⟩
  have hs : d.star.g 0 < 1 := by
    rw [Profile.g,Profile.s,m.project.surface,div_lt_iff₀ (m.horizon 0 le_rfl)]
    change d.u 0 + 0 < 1 * (1-2*d.u 0)
    linarith
  obtain ⟨b,hb',eb⟩ := hb hs
  exact ⟨b,hb',(m.project.orbit hb'.2 eb).1⟩

end MetricTide.Input
end
end TidalGravity
