import TidalGravity.Field
import TidalGravity.Comparison
import TidalGravity.Projection
import TidalGravity.Reference

/-!
The independent variable is log(ρ/ρ_R), so zero denotes the surface.
All radial regularity hypotheses concern compact subintervals away from
the centre. No derivative of the density is needed here.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace TidalGravity
open TidalGravity.Field
noncomputable section

/-- Composition on the compact image of a real absolutely continuous path. -/
theorem ac_comp {a b : ℝ} {S : Set ℝ} {V h : ℝ → ℝ}
    (conv : Convex ℝ S) (smooth : ContDiffOn ℝ 1 V S)
    (ac : AbsolutelyContinuousOnInterval h a b) (maps : MapsTo h (uIcc a b) S) :
    AbsolutelyContinuousOnInterval (fun t => V (h t)) a b := by
  obtain ⟨x,hx,lo⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc ac.continuousOn
  obtain ⟨y,hy,hi⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc ac.continuousOn
  have I : Icc (h x) (h y) ⊆ S := conv.ordConnected.out (maps hx) (maps hy)
  obtain ⟨K,hK⟩ := (smooth.mono I).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun t ht => ⟨isMinOn_iff.mp lo t ht, isMaxOn_iff.mp hi t ht⟩) ac

/-- Dimensionless mass, pressure, density, projected tidal slope. -/
structure Profile where
  u : ℝ → ℝ
  P : ℝ → ℝ
  E : ℝ → ℝ
  Y : ℝ → ℝ

namespace Profile
variable (p : Profile)

def f (t : ℝ) := 1 - 2 * p.u t
def s (t : ℝ) := p.u t + p.P t
def g (t : ℝ) := p.s t / p.f t
def q (t : ℝ) := (p.E t + 3*p.P t) / p.s t
def b (t : ℝ) := p.P t / p.s t
def h := radialMetric p.u p.P
def U (t : ℝ) := (p.g t)^2 * (√(p.f t))^3 * p.Y t
def x (t : ℝ) := slopeSq (p.g t)

/-- The three physical rates after projection. The pressure and density may
have different traces in their derivatives at an interface. -/
def Rates (L t : ℝ) : Prop :=
  HasDerivAt p.u ((p.E t - p.u t)/(1 + p.g t)) t ∧
  HasDerivAt p.P ((2*p.P t - (p.E t + p.P t)*p.g t)/(1+p.g t)) t ∧
  HasDerivAt p.Y ((L/p.f t + p.Y t *
    (3-2*p.q t+(2+p.q t-2*p.b t)*p.g t-p.Y t))/(1+p.g t)) t

/-- Physical inputs to the interior comparison. A finite, continuous
projected tide and the regular centre asymptotics are explicit. -/
structure Regular (L : ℝ) : Prop where
  mass : ∀ t ≤ 0, 0 < p.u t
  horizon : ∀ t ≤ 0, 0 < p.f t
  pressure : ∀ t < 0, 0 < p.P t
  surface : p.P 0 = 0
  ac : ∀ a ≤ 0, AbsolutelyContinuousOnInterval p.u a 0 ∧
    AbsolutelyContinuousOnInterval p.P a 0 ∧ AbsolutelyContinuousOnInterval p.Y a 0
  equations : ∀ᵐ t : ℝ, t ≤ 0 → p.Rates L t
  centre : Tendsto p.P atBot (𝓝 0) ∧
    (∃ c : ℝ, Tendsto (fun t => p.u t / p.P t) atBot (𝓝 c)) ∧
    (∃ y : ℝ, 0 < y ∧ Tendsto p.Y atBot (𝓝 y))

variable {p} {t a L : ℝ}

theorem Regular.p_nonneg (m : p.Regular L) (ht : t ≤ 0) : 0 ≤ p.P t := by
  rcases ht.eq_or_lt with rfl|lt
  · exact m.surface.ge
  exact (m.pressure _ lt).le

theorem Regular.s_pos (m : p.Regular L) (ht : t ≤ 0) : 0 < p.s t :=
  add_pos_of_pos_of_nonneg (m.mass _ ht) (m.p_nonneg ht)

theorem Regular.g_pos (m : p.Regular L) (ht : t ≤ 0) : 0 < p.g t :=
  div_pos (m.s_pos ht) (m.horizon _ ht)

theorem Regular.x_pos (m : p.Regular L) (ht : t ≤ 0) : 0 < p.x t := by
  have := m.g_pos ht
  unfold x slopeSq
  positivity

theorem Regular.field (m : p.Regular L) (ht : t ≤ 0) :
    p.g t * (1-2*p.u t) = p.u t + p.P t :=
  div_mul_cancel₀ _ (m.horizon t ht).ne'

theorem Regular.h_formula (m : p.Regular L) (ht : t ≤ 0) :
    p.h t = 1/(p.f t * (1+p.g t)^2) :=
  metric_formula (m.horizon _ ht) (m.g_pos ht).le (m.field ht)

theorem Regular.h_pos (m : p.Regular L) (ht : t ≤ 0) : 0 < p.h t := by
  rw [m.h_formula ht]
  have := m.g_pos ht
  have := m.horizon _ ht
  positivity

theorem Regular.h_ac (m : p.Regular L) (ha : a ≤ 0) :
    AbsolutelyContinuousOnInterval p.h a 0 := by
  obtain ⟨au,ap,_⟩ := m.ac a ha
  exact radialMetric_ac au ap (by rw [uIcc_of_le ha]; exact fun t ht => m.horizon t ht.2)
    (by rw [uIcc_of_le ha]; exact fun _ ht => m.p_nonneg ht.2)

theorem Regular.f_ac (m : p.Regular L) (ha : a ≤ 0) :
    AbsolutelyContinuousOnInterval p.f a 0 := by
  have one : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) a 0 :=
    contDiffOn_const.absolutelyContinuousOnInterval
  exact one.fun_sub ((m.ac a ha).1.const_mul 2)

theorem Regular.g_ac (m : p.Regular L) (ha : a ≤ 0) :
    AbsolutelyContinuousOnInterval p.g a 0 := by
  have inv : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun _ ht => (show (0:ℝ) < _ from ht).ne')
  have ai := ac_comp (convex_Ioi _) inv (m.f_ac ha)
    (by rw [uIcc_of_le ha]; exact fun t ht => m.horizon t ht.2)
  obtain ⟨au,ap,_⟩ := m.ac a ha
  unfold g s
  simpa only [div_eq_mul_inv] using (au.fun_add ap).fun_mul ai

theorem Regular.U_ac (m : p.Regular L) (ha : a ≤ 0) :
    AbsolutelyContinuousOnInterval p.U a 0 := by
  have sq : ContDiffOn ℝ 1 (fun t : ℝ => √t) (Ioi 0) :=
    contDiffOn_id.sqrt (fun _ ht => (show (0:ℝ) < _ from ht).ne')
  have at' := ac_comp (convex_Ioi _) sq (m.f_ac ha)
    (by rw [uIcc_of_le ha]; exact fun t ht => m.horizon t ht.2)
  have ag := m.g_ac ha
  unfold U
  simpa only [pow_succ,pow_zero,one_mul] using
    ((ag.fun_mul ag).fun_mul ((at'.fun_mul at').fun_mul at')).fun_mul (m.ac a ha).2.2

theorem Regular.x_cont (m : p.Regular L) (ha : a ≤ 0) :
    ContinuousOn p.x (uIcc a 0) := by
  have hc := (m.g_ac ha).continuousOn
  apply (hc.div (continuousOn_const.add hc) _).pow 2
  rw [uIcc_of_le ha]
  exact fun _ ht => (add_pos one_pos (m.g_pos ht.2)).ne'

/-- The rates of g and √f, in the same time variable as the fluid system. -/
theorem Rates.metric (m : p.Regular L) (ht : t ≤ 0) (r : p.Rates L t) :
    HasDerivAt p.g (p.g t*((p.q t-1)+(p.q t-2*p.b t-2)*p.g t)/(1+p.g t)) t ∧
    HasDerivAt (fun w => √(p.f w))
      (√(p.f t)*((1-p.q t+2*p.b t)*p.g t)/(1+p.g t)) t := by
  have hs := m.s_pos ht
  have hf := m.horizon _ ht
  have hg := m.g_pos ht
  have df : HasDerivAt p.f (-(2*((p.E t-p.u t)/(1+p.g t)))) t :=
    (r.1.const_mul 2).const_sub 1
  have ds := r.1.fun_add r.2.1
  have hgs : p.g t * p.f t = p.s t := m.field ht
  have hr := Real.sqrt_pos.mpr hf
  constructor
  · apply (ds.fun_div df hf.ne').congr_deriv
    unfold q b
    change ((_ + _) * p.f t - p.s t * _) / p.f t ^ 2 = _
    rw [← hgs]
    field_simp
    unfold g s
    field_simp
    ring
  · apply (df.sqrt hf.ne').congr_deriv
    unfold q b
    rw [← hgs]
    field_simp
    rw [Real.sq_sqrt hf.le]
    unfold g s
    field_simp
    ring

/-- Differentiating the flux removes the density entirely. -/
theorem Rates.flux (m : p.Regular L) (ht : t ≤ 0) (r : p.Rates L t) :
    HasDerivAt p.U (Comparison.flow L (√(p.h t)) (p.x t) (p.U t)) t := by
  have hf := m.horizon _ ht
  have hg := m.g_pos ht
  have hs := m.s_pos ht
  have hh : √(p.h t) = 1 / (√(p.f t) * (1 + p.g t)) := by
    rw [m.h_formula ht, Real.sqrt_div one_pos.le, Real.sqrt_one,
      Real.sqrt_mul hf.le,Real.sqrt_sq (by positivity)]
  have he : (√(p.f t))^2*(1+2*p.g t) = 1+2*(√(p.f t))^2*p.g t*p.b t := by
    rw [Real.sq_sqrt hf.le]
    have eq : p.f t * p.g t = p.s t := mul_comm _ _ |>.trans (m.field ht)
    rw [show 2*p.f t*p.g t = 2*p.s t by rw [mul_assoc,eq]]
    unfold b
    field_simp
    change p.f t * (1 + 2 * p.g t) = 1 + 2 * p.P t
    unfold f s at eq
    unfold f
    linarith only [eq]
  have calcU := (Comparison.change_of_variables (Real.sqrt_pos.mpr hf) hg
    L (p.Y t) (p.q t) (p.b t) he).2
  obtain ⟨dg,df⟩ := r.metric m ht
  rw [hh]
  apply ((((dg.fun_pow 2).fun_mul (df.fun_pow 3)).fun_mul r.2.2)).congr_deriv
  refine Eq.trans ?_ calcU
  norm_num
  rw [← Real.sq_sqrt hf.le] -- replace f uniformly in the derivative
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

end Profile
end
end TidalGravity
