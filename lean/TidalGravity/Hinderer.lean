import TidalGravity.Matching
import TidalGravity.Normalization

/-! The corrected Hinderer quadrupole matching formula (arXiv:0711.2420,
erratum to Eq. 23). Here C = M/R and y = J_out/H. The denominator is
strictly positive for every input, regardless of the imposed gravity cap. -/

open Set
namespace TidalGravity
noncomputable section

namespace Hinderer
open Schwarzschild

def denominator (C y : ℝ) : ℝ :=
  2*C*(6-3*y+3*C*(5*y-8)) +
  4*C^3*(13-11*y+C*(3*y-2)+2*C^2*(1+y)) +
  3*(1-2*C)^2*(2-y+2*C*(y-1))*Real.log (1-2*C)

def k₂ (C y : ℝ) : ℝ :=
  (8*C^5/5)*(1-2*C)^2*(2+2*C*(y-1)-y)/denominator C y

variable {C h U y : ℝ}

private theorem den_eq (hc : 0 < C) (hf : 0 < 1-2*C) (y : ℝ) :
    denominator C y = 16*C^5*(1-coefficient (C/(1-2*C))*(2+2*C/(1-2*C)-y)) := by
  have lg : Real.log (1+2*(C/(1-2*C))) = -Real.log (1-2*C) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
    ring
  rw [coefficient_log (by positivity), lg, denominator]
  field_simp
  ring

theorem response (hc : 0 < C) (hf : 0 < 1-2*C) (hh : h ∈ Ioo (0:ℝ) 1) (hu : 0 < U)
    (hg : gravity h = C/(1-2*C)) (hy : projected h U = y+2+2*gravity h) :
    0 < denominator C y ∧
    (Vacuum.exterior 0).response h U = 2*k₂ C y/(3*C^5) := by
  have e : margin h U = 2+2*C/(1-2*C)-y := by rw [margin,hy,hg]; ring
  have d := matching_denominator_pos hh hu
  rw [e,hg] at d
  constructor
  · rw [den_eq hc hf]
    positivity
  rw [Vacuum.same_response hh, response_eq hh hu, e, hg, k₂, den_eq hc hf]
  field_simp
  ring

private theorem surface_data (hc : 0 < C) (hf : 0 < 1-2*C)
    (hh : h = (1-2*C)/(1-C)^2) (Y : ℝ) :
    gravity h = C/(1-2*C) ∧
    projected h ((C/(1-2*C))^2*(√(1-2*C))^3*Y) = Y := by
  have p : 0 < 1-C := by linarith
  have s : 1-h = (C/(1-C))^2 := by rw [hh]; field_simp; ring
  have hg : gravity h = C/(1-2*C) := by
    rw [gravity,coord,s,Real.sqrt_sq (by positivity)]
    rw [show 1-C/(1-C) = (1-2*C)/(1-C) by field_simp; ring]
    field_simp
  refine ⟨hg,?_⟩
  rw [projected,hg,s,hh,Real.sqrt_div hf.le,Real.sqrt_sq p.le]
  have z : √(1-2*C)*(√(1-2*C))^3 = (1-2*C)^2 := by
    rw [← pow_succ',show 3+1 = 2*2 by rfl,pow_mul,Real.sq_sqrt hf.le]
  have step : 1+C/(1-2*C)=(1-C)/(1-2*C) := by
    rw [eq_div_iff hf.ne',add_mul,div_mul_cancel₀ _ hf.ne']
    ring
  rw [step]
  set f := 1-2*C
  calc
    _ = (√f*(√f)^3)/f^2*Y := by field_simp [hf.ne']
    _ = Y := by rw [z,div_self (by positivity),one_mul]

end Hinderer

namespace MetricTide.Input
open Schwarzschild

/-- Connect the observables returned by a surface-slope integrator to the
definition used in the theorem. Only the vacuum-side slope enters. -/
theorem hinderer {d : MetricTide} (m : d.Input 0) :
    let C := d.u 0
    let y := d.transmittedJ / d.H 0
    0 < Hinderer.denominator C y ∧
    (∀ Λ : ℝ, d.Matches 0 Λ ↔ 2*Hinderer.k₂ C y/(3*C^5) = Λ) := by
  have hf : 0 < 1-2*d.u 0 := m.horizon _ le_rfl
  have hu := m.mass 0 le_rfl
  have hp := m.project.positive (Vacuum.index_pos 0) le_rfl
  have hh : d.star.h 0 = (1-2*d.u 0)/(1-d.u 0)^2 := by
    change (1-2*d.u 0)/(1-d.u 0+d.P 0)^2 = _
    rw [m.surface,add_zero]
  have h := (Vacuum.surface_geometry hu hf hh).1
  obtain ⟨hg,hy⟩ := Hinderer.surface_data hu hf hh (d.star.Y 0)
  have g : d.star.g 0 = d.u 0/(1-2*d.u 0) := by
    change (d.u 0+d.P 0)/(1-2*d.u 0) = _
    rw [m.surface,add_zero]
  have y : projected (d.star.h 0) (d.star.U 0) =
      d.transmittedJ/d.H 0+2+2*gravity (d.star.h 0) := by
    rw [Profile.U,g,show d.star.f 0 = 1-2*d.u 0 from rfl,hy,hg]
    have hn := (m.no_node le_rfl).1
    change (d.J 0-((d.E 0+3*d.P 0)/(d.u 0+d.P 0)-2-2*d.star.g 0)*d.H 0)/d.H 0 = _
    rw [g,m.surface,transmittedJ]
    field_simp
    ring
  obtain ⟨pos,eq⟩ := Hinderer.response hu hf h hp hg y
  exact ⟨pos,fun Λ => by rw [m.matches_iff Λ,deform,eq]⟩

end MetricTide.Input
end
end TidalGravity
