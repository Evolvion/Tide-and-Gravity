import TidalGravity.Multipoles

/-!
The integral construction agrees with the independent quadrupole expression
at every exterior point. This checks both the amplitude and the change of
slope used for the optical threshold.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity.Vacuum
open Schwarzschild
noncomputable section

variable {v h : ℝ}

private def closedTail (v : ℝ) :=
  5/16 * (3 * logRatio v + (10*v^3 - 6*v)/(1-v^2)^2)

private theorem closed_rate (hv : v ∈ Ico (0:ℝ) 1) :
    HasDerivAt closedTail (kernel 0 v) v := by
  have hh : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have e : kernel 0 v = 5*v^4/(1-v^2)^3 := by
    rcases hv.1.eq_or_lt with he|hp
    · simp [← he,kernel]
    have d : D v⁻¹ = (1-v^2)/v^2 := by unfold D; field_simp
    simp only [kernel,grow,d,Nat.cast_zero]
    field_simp
    ring
  rw [e]
  have dv := hasDerivAt_id' v
  have numer := ((dv.fun_pow 3).const_mul 10).fun_sub (dv.const_mul 6)
  have den := ((dv.fun_pow 2).const_sub 1).fun_pow 2
  apply ((((Schwarzschild.ratio_rate hv).const_mul 3).fun_add
    (numer.fun_div den (pow_pos hh 2).ne')).const_mul (5/16)).congr_deriv
  field_simp
  ring

theorem primitive_zero (hv : v ∈ Ioo (0:ℝ) 1) :
    primitive 0 v = 5*v^5*H v/(1-v^2)^2 := by
  have hh : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have hp := hv.1
  unfold primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := closedTail)]
  · rw [show closedTail 0 = 0 by simp [closedTail,logRatio],sub_zero,H_log]
    unfold closedTail
    field_simp
    ring
  · rw [uIcc_of_le hp.le]
    exact fun _ ht => closed_rate ⟨ht.1,ht.2.trans_lt hv.2⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.le]
    exact on_segment 0 hv

private theorem D_coord (hh : h ∈ Ioo (0:ℝ) 1) :
    D (X h) = h / coord h^2 := by rw [D_X hh,X]; simp [coord,div_eq_mul_inv]

private theorem tail_coord (hh : h ∈ Ioo (0:ℝ) 1) :
    tail 0 (X h) = 5*coord h^5*H (coord h)/h^2 := by
  change primitive 0 (coord h)⁻¹⁻¹ = _
  rw [inv_inv,primitive_zero (coord_mem hh),coord_sq hh,sub_sub_cancel]

theorem same_bases (hh : h ∈ Ioo (0:ℝ) 1) :
    (exterior 0).T h = quadrupole.T h ∧
    (exterior 0).D h = quadrupole.D h ∧
    (exterior 0).A h = quadrupole.A h := by
  have hp := hh.1
  have hr := Real.sqrt_pos.mpr hp
  have hv := (coord_mem hh).1
  have hj := (H_bounds (coord_mem hh)).1
  have he : X h = (coord h)⁻¹ := rfl
  change fluxOf (grow 0) h = 4*((1-h)/(h*√h)) ∧
    fluxOf (decay 0) h = (4-(H (coord h))⁻¹)*((1-h)/(h*√h)) ∧
    amplitude 0 h = h^2/(15*coord h^5)/H (coord h)
  have ho : odd 0 = 3 := by norm_num [odd,Nat.doubleFactorial]
  simp only [fluxOf,decay,grow,amplitude,ho,D_coord hh,tail_coord hh,Nat.cast_zero]
  rw [he,← coord_sq hh]
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  · field_simp
    norm_num

theorem same_response (hh : h ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    (exterior 0).response h u = quadrupole.response h u := by
  obtain ⟨ht,hd,ha⟩ := same_bases hh
  rw [Exterior.response,Exterior.response,ht,hd,ha]

theorem same_threshold {G : ℝ} (hG : 0 < G) (htop : G ≤ 2) :
    Lstar (exterior 0) G = Lstar quadrupole G := by
  have ha : 0 < Field.slopeSq G ∧ 2 * Field.slopeSq G < 1 := Reference.cap_range hG htop
  have hh : 1-Field.slopeSq G ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1,ha.2],by linarith [ha.1]⟩
  unfold Lstar Exterior.threshold
  rw [same_response hh,show index 0 = 4 by norm_num [index]]

/-- The two independent calculations yield the same exact optical threshold. -/
theorem optical_value :
    Lstar (exterior 0) 1 = Unit.threshold ∧
    2.40020944961962586 < Lstar (exterior 0) 1 ∧
    Lstar (exterior 0) 1 < 2.40020944961962587 := by
  rw [same_threshold zero_lt_one (by norm_num)]
  exact unit_value

end
end TidalGravity.Vacuum
