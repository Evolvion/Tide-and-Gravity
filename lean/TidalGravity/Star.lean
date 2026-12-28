import TidalGravity.Interior
import TidalGravity.Exterior

/-!
The comparison for a single star. The regular centre gives a strict
initial gap on all sufficiently small spheres. Compact-interval
absolute continuity propagates it even across density jumps.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity.Profile
open TidalGravity.Field Reference Comparison
noncomputable section

variable {L a G y : ℝ} {p : Profile} {B : ℝ → ℝ}

/-- The central clock slope vanishes. -/
theorem Regular.centre_field (m : p.Regular L) :
    Tendsto p.u atBot (𝓝 0) ∧ Tendsto p.f atBot (𝓝 1) ∧ Tendsto p.g atBot (𝓝 0) := by
  obtain ⟨hp,⟨c,hc⟩,_⟩ := m.centre
  have ht : ∀ᶠ t : ℝ in atBot, t < 0 := eventually_lt_atBot _
  have hu : Tendsto p.u atBot (𝓝 0) := by
    have H := hc.mul hp
    rw [mul_zero] at H
    exact H.congr' (ht.mono fun t hi => div_mul_cancel₀ _ (m.pressure t hi).ne')
  have hf : Tendsto p.f atBot (𝓝 1) := by
    simpa using! (hu.const_mul 2).const_sub 1
  exact ⟨hu, hf, by simpa using! (hu.add hp).div hf one_ne_zero⟩

/-- The regular centre, stated in fluid rather than barrier variables. -/
theorem Regular.centre_flux (m : p.Regular L) :
    Tendsto p.h atBot (𝓝 1) ∧ Tendsto (fun t => p.U t/p.P t) atBot (𝓝 0) ∧
    ∀ᶠ t in atBot, 0 < p.U t := by
  obtain ⟨hp,⟨c,hc⟩,⟨z,hz,hy⟩⟩ := m.centre
  have ht : ∀ᶠ t : ℝ in atBot, t < 0 := eventually_lt_atBot _
  obtain ⟨_,hf,hg⟩ := m.centre_field
  have hh : Tendsto p.h atBot (𝓝 1) := by
    have den := hf.mul ((hg.const_add 1).pow 2)
    have H := (tendsto_const_nhds (x := (1:ℝ))).div den (by norm_num)
    norm_num at H
    exact H.congr' (ht.mono fun _ hi => (m.h_formula hi.le).symm)
  have ratio : Tendsto (fun t => p.g t / p.P t) atBot (𝓝 ((c+1)/1)) := by
    apply ((hc.add_const 1).div hf one_ne_zero).congr'
    filter_upwards [ht] with t hi
    have := m.horizon _ hi.le
    have := m.pressure _ hi
    simp only [Pi.div_apply,g,s]
    field_simp
  refine ⟨hh, ?_, ?_⟩
  · have H := ((hg.mul ratio).mul (hf.sqrt.pow 3)).mul hy
    simp only [zero_mul] at H
    apply H.congr'
    filter_upwards with t
    unfold U
    ring
  · filter_upwards [ht,hy.eventually (lt_mem_nhds hz)] with t hi hyt
    exact mul_pos (mul_pos (sq_pos_of_pos (m.g_pos hi.le))
      (pow_pos (Real.sqrt_pos.mpr (m.horizon _ hi.le)) _)) hyt

theorem Regular.starts (m : p.Regular L) (ha : 0 < a) (hL : 0 < L) :
    ∀ᶠ t in atBot, 0 < p.U t ∧ p.U t < N a L (p.h t) := by
  obtain ⟨hcent,hflux,hpositive⟩ := m.centre_flux
  filter_upwards [hcent.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hcent.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) ha)),
    hflux.eventually (gt_mem_nhds zero_lt_one),hpositive,eventually_lt_atBot (0:ℝ)]
    with t hh hmin hu hp ht
  change 1/2 < p.h t at hh
  change 1-a < p.h t at hmin
  have hP := m.pressure _ ht
  have hid := pressure_identity (m.horizon _ ht.le) (m.g_pos ht.le).le (m.field ht.le)
    (m.h_formula ht.le)
  have hmx : 0 < slopeSq (p.g t) := m.x_pos ht.le
  have hi : p.h t ∈ Ioo (0:ℝ) 1 := ⟨m.h_pos ht.le,by nlinarith⟩
  have hz : z a (p.h t) = 1-p.h t := min_eq_right (by linarith)
  have hu' := (div_lt_one hP).mp hu
  have hn : 1 - p.h t < N a L (p.h t) := by
    have hsq : √(p.h t) ≤ 1 := Real.sqrt_le_one.mpr hi.2.le
    have hs : p.h t * √(p.h t) ≤ 1 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hi.2.le).trans hsq
    unfold N
    rw [hz,lt_div_iff₀ (mul_pos hi.1 (Real.sqrt_pos.mpr hi.1))]
    exact mul_lt_mul_of_pos_left (hs.trans_lt (one_lt_m hL hi.1)) (sub_pos.mpr hi.2)
  exact ⟨hp,lt_trans (by nlinarith : p.U t < 1-p.h t) hn⟩

/-- The gap to zero has a positive source everywhere on the open star. -/
theorem Regular.positive (m : p.Regular L) (hL : 0 < L) (hy : y ≤ 0) :
    0 < p.U y := by
  obtain ⟨t,hini,ht⟩ := (m.centre_flux.2.2.and (eventually_le_atBot y)).exists
  let k := fun i => 1 - (√(p.h i))^3 * p.U i / p.x i
  have h0 := ht.trans hy
  have ac := m.U_ac h0
  have sub : uIcc t y ⊆ uIcc t 0 := by
    rw [uIcc_of_le ht,uIcc_of_le h0]
    exact Icc_subset_Icc_right hy
  have ck : ContinuousOn k (uIcc t 0) := by
    apply continuousOn_const.sub
    refine ((((m.h_ac h0).continuousOn.sqrt.pow 3).mul ac.continuousOn).div
      (m.x_cont h0) ?_)
    rw [uIcc_of_le h0]
    exact fun _ hx => (m.x_pos hx.2).ne'
  apply Propagation.positive_of_ae_rate ht (ac.mono sub)
    (ck.mono sub).intervalIntegrable _ hini
  filter_upwards [m.equations] with r rate hr
  have hr' := hr.2.trans hy
  rw [((rate hr').flux m hr').deriv]
  unfold k flow
  have hx := m.x_pos hr'
  have hh := m.h_pos hr'
  have hf : 0 ≤ L*p.x r/√(p.h r) := by positivity
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [hf]

theorem Regular.range (m : p.Regular L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, p.g t ≤ G) (hy : y ≤ 0) :
    p.h 0 ∈ Ico (1-slopeSq G) 1 ∧
    p.h y ∈ Ioo (1-2*slopeSq G) 1 ∧ p.x y ≤ z (slopeSq G) (p.h y) := by
  obtain ⟨mu,mp,_⟩ := m.ac _ hy
  obtain ⟨atR,_,range⟩ := metric_range_of_tov (g := p.g) (E := p.E) hy hG htop mu mp
    (fun t ht => m.horizon t ht.2) (fun _ ht => m.p_nonneg ht.2) m.surface
    (fun t ht => ⟨m.g_pos ht.2,cap t ht.2⟩) (fun _ ht => m.field ht.2)
    (by filter_upwards [m.equations] with t r ht using ⟨(r ht.2).1,(r ht.2).2.1⟩)
  have upper (t : ℝ) (ht : t ∈ Icc y 0) : p.h t < 1 := by
    obtain ⟨_,pos,bound⟩ := range t ht
    exact sub_pos.mp (pos.trans_le (le_min_iff.mp bound).2)
  have r := range y (left_mem_Icc.mpr hy)
  exact ⟨⟨atR,upper 0 (right_mem_Icc.mpr hy)⟩,⟨r.1,upper y (left_mem_Icc.mpr hy)⟩,r.2.2⟩

def gap (p : Profile) (B : ℝ → ℝ) (t : ℝ) := B (p.h t) - p.U t

def damping (p : Profile) (B : ℝ → ℝ) (t : ℝ) :=
  - coeff (√(p.h t)) (p.x t) (B (p.h t)) (p.U t)

def source (p : Profile) (B : ℝ → ℝ) (L a t : ℝ) :=
  let Z := z a (p.h t)
  (Z - p.x t)*(L/√(p.h t) + (√(p.h t))^3*B (p.h t)^2/(p.x t*Z) - 4*p.h t*deriv B (p.h t))

theorem Regular.source_test (m : p.Regular L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, p.g t ≤ G) (s : Branch (slopeSq G) L B) (hy : y ≤ 0) :
    0 ≤ p.source B L (slopeSq G) y ∧
    (0 < p.source B L (slopeSq G) y ↔ p.x y < slopeSq G ∧ 0 < p.P y) := by
  obtain ⟨ha,ha'⟩ := cap_range hG htop
  obtain ⟨_,hi,hx⟩ := m.range hG htop cap hy
  have hh := m.h_pos hy
  have hd := s.deriv_neg ha hL (sub_pos.mpr ha') le_rfl hi
  have xx := m.x_pos hy
  have zz := xx.trans_le hx
  have id : 1 - p.h y - p.x y = 2*p.P y*p.h y :=
    pressure_identity (m.horizon y hy) (m.g_pos hy).le (m.field hy) (m.h_formula hy)
  have f : 0 < L/√(p.h y) + (√(p.h y))^3*B (p.h y)^2/(p.x y*z (slopeSq G) (p.h y))
      - 4*p.h y*deriv B (p.h y) :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) hd).trans (by positivity))
  change 0 ≤ (_ - _) * _ ∧ (0 < (_ - _) * _ ↔ _)
  refine ⟨mul_nonneg (sub_nonneg.mpr hx) f.le,?_⟩
  rw [mul_pos_iff_of_pos_right f,sub_pos,z,lt_min_iff]
  have h : p.x y < 1 - p.h y ↔ 0 < p.P y := by
    rw [← sub_pos,id,mul_pos_iff_of_pos_right hh,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2)]
  rw [h]

/-- Equality of the rates, valid almost everywhere on each compact annulus. -/
theorem Regular.gap_law (m : p.Regular L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, p.g t ≤ G) (s : Branch (slopeSq G) L B) (h0 : a ≤ 0) :
    AbsolutelyContinuousOnInterval (p.gap B) a 0 ∧
    ContinuousOn (p.damping B) (uIcc a 0) ∧
    ∀ᵐ t : ℝ, t ∈ Icc a 0 →
      HasDerivAt (p.gap B) (-p.damping B t * p.gap B t + p.source B L (slopeSq G) t) t := by
  obtain ⟨ha,ha'⟩ := cap_range hG htop
  have hd := sub_pos.mpr ha'
  have cs : ContDiffOn ℝ 1 B (Ioo (1-2*slopeSq G) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun _ ht => (s.ode _ ht).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (s.continuousOn_deriv ha hd le_rfl)⟩
  have ah := m.h_ac h0
  have au := m.U_ac h0
  have ab := ac_comp (convex_Ioo _ _) cs ah (by
    rw [uIcc_of_le h0]
    exact fun _ ht => (m.range hG htop cap ht.2).2.1)
  let k := fun t => coeff (√(p.h t)) (p.x t) (B (p.h t)) (p.U t)
  have ck : ContinuousOn k (uIcc a 0) := by
    apply continuousOn_const.sub
    refine (((ah.continuousOn.sqrt.pow 3).mul
      (ab.continuousOn.add au.continuousOn)).div (m.x_cont h0) ?_)
    rw [uIcc_of_le h0]
    exact fun _ ht => (m.x_pos ht.2).ne'
  refine ⟨ab.fun_sub au,ck.neg,?_⟩
  filter_upwards [m.equations,ah.ae_differentiableAt] with t rule diff ht
  have hht := m.h_pos ht.2
  have dr := rule ht.2
  obtain ⟨_,hi,hx⟩ := m.range hG htop cap ht.2
  have dh := (diff (by rwa [uIcc_of_le h0])).hasDerivAt
  have eq : deriv p.h t = geom (p.h t) (p.x t) :=
    metric_flow (m.horizon _ ht.2) (m.g_pos ht.2).le (m.field ht.2) dr.1 dr.2.1
  rw [eq] at dh
  have ref : deriv B (p.h t) * geom (p.h t) (z (slopeSq G) (p.h t)) =
      flow L (√(p.h t)) (z (slopeSq G) (p.h t)) (B (p.h t)) := by
    rw [(s.ode _ hi).deriv]
    change _ / speed _ _ * speed _ _ = _
    rw [div_mul_cancel₀ _ (speed_pos hht hi).ne']
    unfold Reference.flux Comparison.flow
    rw [pow_succ (√(p.h t)) 2,Real.sq_sqrt hht.le]
  have diffB := (s.ode _ hi).differentiableAt.hasDerivAt
  apply ((diffB.comp t dh).sub (dr.flux m ht.2)).congr_deriv
  unfold damping
  rw [neg_neg]
  exact gap_identity (Real.sqrt_pos.mpr hht) (m.x_pos ht.2) ((m.x_pos ht.2).trans_le hx)
    L _ _ _ _ ref

/-- At every radius the stellar flux is strictly below the reference. -/
theorem Regular.below (m : p.Regular L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, p.g t ≤ G) (s : Branch (slopeSq G) L B) (hy : y ≤ 0) :
    p.U y < B (p.h y) := by
  obtain ⟨ha,ha'⟩ := cap_range hG htop
  obtain ⟨a,hs,hay⟩ := ((m.starts ha hL).and (eventually_le_atBot y)).exists
  have h0 := hay.trans hy
  have sub : uIcc a y ⊆ uIcc a 0 := by
    rw [uIcc_of_le hay,uIcc_of_le h0]
    exact Icc_subset_Icc_right hy
  have ini := hs.2.trans (s.above ha hL (sub_pos.mpr ha') le_rfl (m.range hG htop cap h0).2.1)
  obtain ⟨ac,ck,rate⟩ := m.gap_law hG htop cap s h0
  apply sub_pos.mp
  apply Propagation.positive_of_ae_rate (f := p.gap B) (k := fun t => -p.damping B t)
    hay (ac.mono sub) (ck.neg.mono sub).intervalIntegrable _ (sub_pos.mpr ini)
  filter_upwards [rate] with t dr ht
  have ht0 := ht.2.trans hy
  rw [(dr ⟨ht.1,ht0⟩).deriv]
  exact le_add_of_nonneg_right (m.source_test hL hG htop cap s ht0).1

/-- Observable consequence using the same two exterior bases at both surfaces. -/
theorem Regular.tidal_bound (m : p.Regular L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (cap : ∀ t ≤ 0, p.g t ≤ G) (s : Branch (slopeSq G) L B) (e : Exterior L) :
    e.threshold (slopeSq G) B < e.response (p.h 0) (p.U 0) := by
  obtain ⟨ha,ha'⟩ := cap_range hG htop
  have hr := (m.range hG htop cap le_rfl).1
  rw [← e.transport s ha ha' hL hr]
  exact e.reverses hL ⟨m.h_pos le_rfl,hr.2⟩ (m.positive hL le_rfl)
    (m.below hL hG htop cap s le_rfl)

end
end TidalGravity.Profile
