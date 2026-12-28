import TidalGravity.Theorem

/-!
A positive decomposition of the measured tidal excess. The improper
integral is stated as the limit of ordinary integrals on compact annuli.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity
open Reference TidalGravity.Field
noncomputable section

variable {p : Profile} {L G a t : ℝ} {B : ℝ → ℝ}

namespace Profile

def weight (p : Profile) (B : ℝ → ℝ) (t : ℝ) :=
  Real.exp (∫ v in (0:ℝ)..t, p.damping B v)

def shell (p : Profile) (B : ℝ → ℝ) (L a t : ℝ) :=
  p.weight B t * p.source B L a t

/-- A shell contributes strictly iff it has pressure and unused gravity. -/
theorem Regular.shell_sign (r : p.Regular L) (hL : 0 < L) (hG : 0 < G)
    (htop : G ≤ 2) (cap : p.peak ≤ G) (s : Branch (slopeSq G) L B) (ht : t ≤ 0) :
    0 ≤ p.shell B L (slopeSq G) t ∧
    (0 < p.shell B L (slopeSq G) t ↔ p.g t < G ∧ 0 < p.P t) := by
  obtain ⟨pos,iff⟩ := r.source_test hL hG htop (r.cap_iff.mp cap) s ht
  have hw : 0 < p.weight B t := Real.exp_pos _
  have hx : p.x t < slopeSq G ↔ p.g t < G := by
    have hg := r.g_pos ht
    constructor
    · exact fun h => lt_of_not_ge fun h' => h.not_ge (slopeSq_mono hG.le h')
    · intro h
      have rat : p.g t / (1 + p.g t) < G / (1 + G) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact pow_lt_pow_left₀ rat (by positivity) (by decide)
  refine ⟨mul_nonneg hw.le pos,?_⟩
  rw [shell, mul_pos_iff_of_pos_left hw,iff,hx]

/-- At every finite radius the coefficient of damping has a common
strict lower bound, even if the pressure is arbitrarily small. -/
theorem Regular.damping_lower (r : p.Regular L) (hL : 0 < L) (hG : 0 < G)
    (htop : G ≤ 2) (cap : p.peak ≤ G) (s : Branch (slopeSq G) L B) (ht : t ≤ 0) :
    m L (1-2*slopeSq G) - 1 < p.damping B t := by
  obtain ⟨ha,hb⟩ := cap_range hG htop
  obtain ⟨_,hi,hx⟩ := r.range hG htop (r.cap_iff.mp cap) ht
  have hh := r.h_pos ht
  have hm : m L (1-2*slopeSq G) ≤ m L (p.h t) := by
    unfold m
    gcongr
    exact hi.1.le
  have hb' := s.above ha hL (sub_pos.mpr hb) le_rfl hi
  have hx' := r.x_pos ht
  have hn := N_pos ha hL (show p.h t ∈ Ioo (0:ℝ) 1 from ⟨hh,hi.2⟩)
  have he : m L (p.h t) < p.h t * √(p.h t) * (B (p.h t) + p.U t) / p.x t := by
    rw [← N_scaled ha ⟨hh,hi.2⟩]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hx' hx) ?_
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (hb'.trans (lt_add_of_pos_right _ (r.positive hL ht))) (by positivity)) hx'
  unfold damping Comparison.coeff
  rw [pow_succ (√(p.h t)) 2,Real.sq_sqrt hh.le]
  linarith

theorem Regular.weight_le (r : p.Regular L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : p.peak ≤ G) (s : Branch (slopeSq G) L B) (ht : t ≤ 0) :
    p.weight B t ≤ Real.exp ((m L (1-2*slopeSq G) - 1) * t) := by
  have k : IntervalIntegrable (p.damping B) volume t 0 := (r.gap_law hG htop (r.cap_iff.mp cap) s ht).2.1.intervalIntegrable
  have b := intervalIntegral.integral_mono_on ht intervalIntegrable_const k
    (fun _ hx => (r.damping_lower hL hG htop cap s hx.2).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at b
  rw [weight,Real.exp_le_exp,intervalIntegral.integral_symm]
  linarith

/-- Exact accounting on any finite annulus. -/
theorem Regular.shell_annulus (r : p.Regular L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : p.peak ≤ G) (s : Branch (slopeSq G) L B) (ht : t ≤ 0) :
    (∫ w in t..0, p.shell B L (slopeSq G) w) =
      p.gap B 0 - p.weight B t * p.gap B t := by
  obtain ⟨ac,hk,rate⟩ := r.gap_law hG htop (r.cap_iff.mp cap) s ht
  have int : IntervalIntegrable (p.damping B) volume t 0 := hk.intervalIntegrable
  have zero : (0:ℝ) ∈ uIcc t 0 := right_mem_uIcc
  have hw : AbsolutelyContinuousOnInterval (p.weight B) t 0 :=
    Propagation.exp_ac (int.absolutelyContinuousOnInterval_intervalIntegral zero)
  have eq : (∫ w in t..0, p.shell B L (slopeSq G) w) =
      ∫ w in t..0, deriv (p.weight B * p.gap B) w := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [rate,int.ae_hasDerivAt_integral] with w law de h
    rw [uIoc_of_le ht] at h
    have hh := Ioc_subset_Icc_self h
    have dh : HasDerivAt (p.weight B) (p.weight B w * p.damping B w) w :=
      (de (by rwa [uIcc_of_le ht]) 0 zero).exp
    rw [(dh.mul (law hh)).deriv,shell]
    ring
  rw [eq,(hw.mul ac).integral_deriv_eq_sub,Pi.mul_apply,Pi.mul_apply,
    show p.weight B 0 = 1 by simp [weight],one_mul]

/-- The gap at the inner endpoint makes no contribution in the limit. -/
theorem Regular.shell_limit (r : p.Regular L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : p.peak ≤ G) (s : Branch (slopeSq G) L B) :
    Tendsto (fun t => ∫ w in t..0, p.shell B L (slopeSq G) w) atBot (𝓝 (p.gap B 0)) := by
  obtain ⟨ha,hb⟩ := cap_range hG htop
  let c := m L (1-2*slopeSq G) - 1
  let M := N (slopeSq G) L (1-2*slopeSq G)
  have hc : 0 < c := sub_pos.mpr (one_lt_m hL (sub_pos.mpr hb))
  have exp0 : Tendsto (fun t => Real.exp (c*t)*M) atBot (𝓝 0) := by
    have d : Tendsto (fun t : ℝ => c*t) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos hc).mpr tendsto_id
    simpa only [zero_mul,Function.comp_apply] using (Real.tendsto_exp_atBot.comp d).mul_const M
  have tail : Tendsto (fun t => p.weight B t * p.gap B t) atBot (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exp0
    · filter_upwards [eventually_le_atBot (0:ℝ)] with w hw
      exact mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (r.below hL hG htop (r.cap_iff.mp cap) s hw).le)
    filter_upwards [eventually_le_atBot (0:ℝ)] with w hw
    have hi := (r.range hG htop (r.cap_iff.mp cap) hw).2.1
    have b := s.strictAnti ha hL (sub_pos.mpr hb) le_rfl
      (show 1-2*slopeSq G ∈ Ico (1-2*slopeSq G) 1 from ⟨le_rfl,hi.1.trans hi.2⟩)
      (Ioo_subset_Ico_self hi) hi.1
    have hgap : p.gap B w ≤ M :=
      ((sub_lt_self _ (r.positive hL hw)).trans b).le.trans s.start.le
    exact mul_le_mul (r.weight_le hL hG htop cap s hw) hgap
      (sub_nonneg.mpr (r.below hL hG htop (r.cap_iff.mp cap) s hw).le) (Real.exp_pos _).le
  have lim := tail.const_sub (p.gap B 0)
  rw [sub_zero] at lim
  exact lim.congr' ((eventually_le_atBot (0:ℝ)).mono fun _ ht =>
    (r.shell_annulus hG htop cap s ht).symm)

end Profile

def secant (e : Exterior L) (p : Profile) (B : ℝ → ℝ) : ℝ :=
  let h := p.h 0
  e.A h * (e.T h - e.D h) / ((p.U 0 - e.D h)*(B h - e.D h))

/-- The observed excess is the weighted sum of nonnegative contributions
from pressure-supported shells, with no central or vacuum remainder. -/
theorem shell_identity (e : Exterior L) (r : p.Regular L) (hL : 0 < L) (hG : 0 < G)
    (htop : G ≤ 2) (cap : p.peak ≤ G) :
    let B := branch (slopeSq G) L
    0 < secant e p B ∧
    Tendsto (fun t => secant e p B * ∫ w in t..0, p.shell B L (slopeSq G) w)
      atBot (𝓝 (deform e p - Lstar e G)) := by
  let B := branch (slopeSq G) L
  have s : Branch (slopeSq G) L B := branch_spec hG htop hL
  obtain ⟨ha,hb⟩ := cap_range hG htop
  have hr := (r.range hG htop (r.cap_iff.mp cap) le_rfl).1
  have hh : p.h 0 ∈ Ioo (0:ℝ) 1 := ⟨r.h_pos le_rfl,hr.2⟩
  have hd := e.neg _ hh
  have hs := sub_pos.mpr (hd.trans (e.growing_pos hL hh))
  have hu := r.positive hL (y := 0) le_rfl
  have h₁ := sub_pos.mpr (hd.trans hu)
  have h₂ := sub_pos.mpr (hd.trans (hu.trans (r.below hL hG htop (r.cap_iff.mp cap) s le_rfl)))
  have eq : deform e p - Lstar e G = secant e p B * p.gap B 0 := by
    change e.response _ _ - e.threshold _ B = _
    rw [← e.transport s ha hb hL hr]
    unfold Exterior.response secant Profile.gap
    field_simp
    ring
  exact ⟨div_pos (mul_pos (e.pos _ hh) hs) (mul_pos h₁ h₂),by
    rw [eq]
    exact (r.shell_limit hL hG htop cap s).const_mul _⟩

end
end TidalGravity
