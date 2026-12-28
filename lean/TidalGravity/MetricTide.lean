import TidalGravity.NoNode
import TidalGravity.Multipoles

/-!
The unprojected static electric equations and the no-node argument.
J denotes dH/d(log r). It can jump. The combination A, which does not
involve dividing by H, is continuous at the same interfaces as H.
All differential hypotheses use τ = log(rζ/(Rζ_R)).
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity
noncomputable section

structure MetricTide where
  u : ℝ → ℝ
  P : ℝ → ℝ
  E : ℝ → ℝ
  H : ℝ → ℝ
  J : ℝ → ℝ

namespace MetricTide

def star (d : MetricTide) : Profile :=
  let p : Profile := ⟨d.u,d.P,d.E,0⟩
  { p with Y := fun t => (d.J t - (p.q t - 2 - 2*p.g t)*d.H t)/d.H t }

def offset (d : MetricTide) (t : ℝ) := d.star.q t - 2 - 2*d.star.g t
def A (d : MetricTide) (t : ℝ) := d.J t - d.offset t*d.H t

/-- Raw TOV and static tensor-harmonic equations on a phase.
k is dε/dp. It need not agree across phases. -/
def Rates (d : MetricTide) (L t k : ℝ) : Prop :=
  let g := d.star.g t
  let f := d.star.f t
  HasDerivAt d.u ((d.E t-d.u t)/(1+g)) t ∧
  HasDerivAt d.P ((2*d.P t-(d.E t+d.P t)*g)/(1+g)) t ∧
  HasDerivAt d.E ((2*d.E t-k*(d.E t+d.P t)*g)/(1+g)) t ∧
  HasDerivAt d.H (d.J t/(1+g)) t ∧
  HasDerivAt d.J ((-((1+d.P t-d.E t)/f)*d.J t +
    ((L+2-5*d.E t-9*d.P t-k*(d.E t+d.P t))/f + 4*g^2)*d.H t)/(1+g)) t

/-- No nonvanishing hypothesis on H except near the regular center.
The local absolute continuity of A includes the transmission law. -/
structure Input (d : MetricTide) (n : ℕ) : Prop where
  mass : ∀ t ≤ 0, 0 < d.u t
  horizon : ∀ t ≤ 0, 0 < d.star.f t
  pressure : ∀ t < 0, 0 < d.P t
  surface : d.P 0 = 0
  energy : ∀ t ≤ 0, 0 ≤ d.E t
  bounded : ∀ a ≤ 0, ∃ M : ℝ, ∀ t ∈ Icc a 0, d.star.q t ≤ M
  ac : ∀ a ≤ 0, AbsolutelyContinuousOnInterval d.u a 0 ∧
    AbsolutelyContinuousOnInterval d.P a 0 ∧ AbsolutelyContinuousOnInterval d.H a 0 ∧
    AbsolutelyContinuousOnInterval d.A a 0
  equations : ∀ᵐ t : ℝ, t ≤ 0 → ∃ k : ℝ, d.Rates (Vacuum.index n) t k
  centre : Tendsto d.P atBot (𝓝 0) ∧ (∃ c : ℝ, Tendsto (fun t => d.u t/d.P t) atBot (𝓝 c)) ∧
    Tendsto d.star.q atBot (𝓝 3) ∧ (∀ᶠ t : ℝ in atBot, 0 < d.H t) ∧
    Tendsto (fun t => d.J t/d.H t) atBot (𝓝 ((n:ℝ)+2))

variable {d : MetricTide} {n : ℕ} {t k : ℝ}

/-- The interface condition on the unscaled metric variables suffices
even before the absence of a zero of H has been established. -/
theorem step {J₁ J₂ c₁ c₂ H : ℝ} (h : J₂-J₁ = (c₂-c₁)*H) :
    J₂-c₂*H = J₁-c₁*H := by linarith

theorem Input.p_nonneg (m : d.Input n) (ht : t ≤ 0) : 0 ≤ d.P t := by
  rcases ht.eq_or_lt with rfl|lt
  · exact m.surface.ge
  exact (m.pressure _ lt).le

theorem Input.s_pos (m : d.Input n) (ht : t ≤ 0) : 0 < d.star.s t :=
  add_pos_of_pos_of_nonneg (m.mass _ ht) (m.p_nonneg ht)

theorem Input.g_pos (m : d.Input n) (ht : t ≤ 0) : 0 < d.star.g t :=
  div_pos (m.s_pos ht) (m.horizon _ ht)

theorem Input.starts (m : d.Input n) :
    Tendsto d.star.Y atBot (𝓝 ((n:ℝ)+1)) ∧ ∀ᶠ t in atBot, 0 < d.H t ∧ 0 < d.A t := by
  obtain ⟨hp,⟨c,hc⟩,hq,hh,hj⟩ := m.centre
  have ht : ∀ᶠ t : ℝ in atBot, t < 0 := eventually_lt_atBot _
  have hu : Tendsto d.u atBot (𝓝 0) := by
    have H := hc.mul hp
    rw [mul_zero] at H
    exact H.congr' (ht.mono fun t hi => div_mul_cancel₀ _ (m.pressure t hi).ne')
  have hf : Tendsto d.star.f atBot (𝓝 1) := by simpa using! (hu.const_mul 2).const_sub 1
  have hg : Tendsto d.star.g atBot (𝓝 0) := by simpa using! (hu.add hp).div hf one_ne_zero
  have hy : Tendsto d.star.Y atBot (𝓝 ((n:ℝ)+1)) := by
    have h := hj.sub ((hq.sub_const 2).sub (hg.const_mul 2))
    rw [show (n:ℝ)+2-(3-2-2*0) = (n:ℝ)+1 by ring] at h
    apply h.congr'
    filter_upwards [hh] with t hx
    change d.J t/d.H t - d.offset t = (d.J t-d.offset t*d.H t)/d.H t
    field_simp
  refine ⟨hy,?_⟩
  filter_upwards [hh, hy.eventually (lt_mem_nhds (by positivity : 0 < (n:ℝ)+1))] with t hx h
  exact ⟨hx,(div_pos_iff_of_pos_right hx).mp (show 0 < d.A t/d.H t from h)⟩

private theorem g_rate (m : d.Input n) (ht : t ≤ 0) (r : d.Rates (Vacuum.index n) t k) :
    HasDerivAt d.star.g
      (d.star.g t*((d.star.q t-1)+(d.star.q t-2*d.star.b t-2)*d.star.g t)/(1+d.star.g t)) t := by
  have hs : 0 < d.u t + d.P t := m.s_pos ht
  have hf : 0 < 1-2*d.u t := m.horizon _ ht
  have hg := m.g_pos ht
  have hgs : d.star.g t * d.star.f t = d.star.s t :=
    div_mul_cancel₀ _ (m.horizon _ ht).ne'
  apply ((r.1.fun_add r.2.1).fun_div ((r.1.const_mul 2).const_sub 1) hf.ne').congr_deriv
  unfold Profile.q Profile.b
  rw [← hgs]
  change ((_ + _)*d.star.f t - d.star.s t * _) / d.star.f t^2 = _
  rw [← hgs]
  have hf' := m.horizon t ht
  simp only [show d.star.E = d.E from rfl,show d.star.P = d.P from rfl]
  field_simp
  have hh : d.star.g t*d.star.f t = d.u t+d.P t := hgs
  linear_combination (1+2*d.star.g t)*hh

theorem density_rate {p : Profile}
    (hs : 0 < p.s t) (hg : 0 < p.g t)
    (hu : HasDerivAt p.u ((p.E t-p.u t)/(1+p.g t)) t)
    (hp : HasDerivAt p.P ((2*p.P t-(p.E t+p.P t)*p.g t)/(1+p.g t)) t)
    (he : HasDerivAt p.E ((2*p.E t-k*(p.E t+p.P t)*p.g t)/(1+p.g t)) t) :
    HasDerivAt p.q ((3*p.q t-(p.q t)^2 +
      (p.q t-2*p.b t)*p.g t*(p.q t-k-3))/(1+p.g t)) t := by
  apply ((he.fun_add (hp.const_mul 3)).fun_div (hu.fun_add hp) hs.ne').congr_deriv
  unfold Profile.q Profile.b
  unfold Profile.s at hs ⊢
  field_simp
  ring

def alpha (d : MetricTide) (t : ℝ) :=
  1-d.star.q t+(d.star.q t-2*d.star.b t)*d.star.g t

private theorem a_rate (m : d.Input n) (ht : t ≤ 0) (r : d.Rates (Vacuum.index n) t k) :
    HasDerivAt d.A ((Vacuum.index n/d.star.f t*d.H t + d.alpha t*d.A t)/(1+d.star.g t)) t := by
  have dc := ((density_rate (m.s_pos ht) (m.g_pos ht) r.1 r.2.1 r.2.2.1).sub_const 2).fun_sub ((g_rate m ht r).const_mul 2)
  have hg := m.g_pos ht
  have hf := m.horizon _ ht
  have hs := m.s_pos ht
  have he : d.E t = (d.star.q t - 3*d.star.b t)*d.star.s t := by
    unfold Profile.q Profile.b
    change d.star.E t = _
    field_simp
    ring
  have hp : d.P t = d.star.b t*d.star.s t :=
    (div_mul_cancel₀ _ hs.ne').symm
  have hgs : d.star.s t = d.star.g t * d.star.f t := (div_mul_cancel₀ _ hf.ne').symm
  have id : d.star.f t * (1+2*d.star.g t) = 1+2*d.P t := by
    have h : d.star.g t*d.star.f t = d.u t+d.P t := hgs.symm
    have f : d.star.f t = 1-2*d.u t := rfl
    linarith
  apply (r.2.2.2.2.fun_sub (dc.fun_mul r.2.2.2.1)).congr_deriv
  unfold alpha A offset
  rw [he,hp,hgs]
  rw [hp,hgs] at id
  field_simp
  linear_combination (d.J t-2*d.H t)*id

/-- The two regular amplitudes remain positive all the way to the surface. -/
theorem Input.no_node (m : d.Input n) (ht : t ≤ 0) : 0 < d.H t ∧ 0 < d.A t := by
  obtain ⟨a,⟨hH,hA⟩,ha⟩ := (m.starts.2.and (eventually_le_atBot t)).exists
  have ha0 := ha.trans ht
  obtain ⟨_,_,acH,acA⟩ := m.ac a ha0
  obtain ⟨M,hM⟩ := m.bounded a ha0
  have sub : uIcc a t ⊆ uIcc a 0 := by
    rw [uIcc_of_le ha,uIcc_of_le ha0]
    exact Icc_subset_Icc_right ht
  apply Propagation.positive_pair (k := -2) (j := -M) ha
    (acH.mono sub) (acA.mono sub) hH hA
  filter_upwards [m.equations] with x eq hx hp hq
  have h0 := hx.2.trans ht
  obtain ⟨κ,r⟩ := eq h0
  have hf := m.horizon x h0
  have hg := m.g_pos h0
  have hs := m.s_pos h0
  have he : 0 ≤ d.star.E x := m.energy x h0
  have hP : 0 ≤ d.star.P x := m.p_nonneg h0
  have hn : 0 ≤ d.star.q x := div_nonneg (by positivity) hs.le
  have hi : 0 ≤ d.star.q x - 2*d.star.b x := by
    unfold Profile.q Profile.b
    rw [← mul_div_assoc,← sub_div]
    exact div_nonneg (by linarith) hs.le
  have hm := hM x ⟨hx.1,h0⟩
  have hmg := mul_nonneg (hn.trans hm) hg.le
  constructor
  · rw [r.2.2.2.1.deriv,le_div_iff₀ (by positivity)]
    unfold A offset at hq
    linarith only [hq,mul_nonneg hn hp.le]
  · have hα : -M*(1+d.star.g x) ≤ d.alpha x := by
      unfold alpha
      linarith only [hm,hmg,mul_nonneg hi hg.le]
    rw [(a_rate m h0 r).deriv,le_div_iff₀ (by positivity)]
    have add := mul_pos (div_pos (Vacuum.index_pos n) hf) hp
    linarith only [add,mul_le_mul_of_nonneg_right hα hq.le]

theorem Input.project (m : d.Input n) : d.star.Regular (Vacuum.index n) := by
  refine ⟨m.mass,m.horizon,m.pressure,m.surface,?_,?_,
    m.centre.1,m.centre.2.1,_,by positivity,m.starts.1⟩
  · intro a ha
    obtain ⟨mu,mp,ah,aa⟩ := m.ac _ ha
    have inv : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (Ioi 0) :=
      contDiffOn_id.inv (fun _ ht => (show (0:ℝ) < _ from ht).ne')
    have ai := ac_comp (convex_Ioi _) inv ah (by
      rw [uIcc_of_le ha]; exact fun _ ht => (m.no_node ht.2).1)
    refine ⟨mu,mp,?_⟩
    change AbsolutelyContinuousOnInterval (fun t => d.A t / d.H t) a 0
    simpa only [div_eq_mul_inv] using aa.fun_mul ai
  filter_upwards [m.equations] with t eq ht
  obtain ⟨κ,r⟩ := eq ht
  have hn := (m.no_node ht).1
  have hf := m.horizon t ht
  have hg := m.g_pos ht
  refine ⟨r.1,r.2.1,?_⟩
  apply ((a_rate m ht r).fun_div r.2.2.2.1 hn.ne').congr_deriv
  rw [show d.star.Y t = d.A t / d.H t from rfl]
  unfold alpha A offset
  field_simp
  ring

/-- The implication starting directly at the metric and fluid rates,
for the full hierarchy ℓ = n+2. -/
theorem Input.electric (m : d.Input n) {G : ℝ} (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, d.star.g t ≤ G) :
    Lstar (Vacuum.exterior n) G < deform (Vacuum.exterior n) d.star :=
  tidal_bound m.project _ (Vacuum.index_pos n) hG htop (m.project.cap_iff.mpr cap)

theorem Input.light_orbits (m : d.Input 0)
    (h : deform Schwarzschild.quadrupole d.star ≤ Unit.threshold) :
    ∃ a < 0, d.star.g a = 1 ∧ (d.star.g 0 < 1 → ∃ b ∈ Ioo a 0, d.star.g b = 1) := by
  have r := m.project
  rw [show Vacuum.index 0 = 4 by norm_num [Vacuum.index]] at r
  exact TidalGravity.light_orbits r h

end MetricTide
end
end TidalGravity
