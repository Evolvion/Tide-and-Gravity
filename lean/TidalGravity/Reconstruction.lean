import TidalGravity.MetricTide

/-!
Reconstruct H and J on smooth-density approximants. This closes the converse
needed for sharpness, so the infimum is witnessed in the same class of
unprojected metric equations as the lower bound.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity.MetricTide
noncomputable section

def slope (p : Profile) (t : ℝ) := p.Y t + p.q t - 2 - 2 * p.g t
def logRate (p : Profile) (t : ℝ) := slope p t / (1 + p.g t)
def fieldH (p : Profile) (t : ℝ) := Real.exp (∫ s in (0:ℝ)..t, logRate p s)
def lift (p : Profile) : MetricTide :=
  ⟨p.u,p.P,p.E,fieldH p,fun t => slope p t * fieldH p t⟩

theorem fieldH_pos (p : Profile) (t : ℝ) : 0 < fieldH p t := Real.exp_pos _

theorem adjusted (p : Profile) : (lift p).A = fun t => p.Y t * fieldH p t := by
  ext t
  change slope p t * fieldH p t - (p.q t - 2 - 2*p.g t)*fieldH p t = _
  unfold slope
  ring

@[simp] theorem star_lift (p : Profile) : (lift p).star = p := by
  have eq : (lift p).star.Y = p.Y := by
    funext t
    change (lift p).A t / fieldH p t = _
    rw [adjusted,mul_div_cancel_right₀ _ (fieldH_pos p t).ne']
  exact congrArg (fun y => Profile.mk p.u p.P p.E y) eq

variable {p : Profile} {n : ℕ} {a t : ℝ}

structure Smooth (p : Profile) (n : ℕ) : Prop where
  fluid : p.Fluid (Vacuum.index n)
  diff : ∀ t ≤ 0, DifferentiableAt ℝ p.E t
  central : Tendsto p.q atBot (𝓝 3)

theorem Smooth.q_cont (m : Smooth p n) (ha : a ≤ 0) : ContinuousOn p.q (uIcc a 0) := by
  obtain ⟨u,P,_⟩ := m.fluid.1.ac a ha
  have E : ContinuousOn p.E (uIcc a 0) := by
    rw [uIcc_of_le ha]
    exact fun _ ht => (m.diff _ ht.2).continuousAt.continuousWithinAt
  refine (E.add (continuousOn_const.mul P.continuousOn)).div
    (u.continuousOn.add P.continuousOn) ?_
  rw [uIcc_of_le ha]
  exact fun _ ht => (m.fluid.1.s_pos ht.2).ne'

theorem Smooth.rate_cont (m : Smooth p n) (ha : a ≤ 0) :
    ContinuousOn (logRate p) (uIcc a 0) := by
  have y := (m.fluid.1.ac a ha).2.2.continuousOn
  have g := (m.fluid.1.g_ac ha).continuousOn
  refine (((y.add (m.q_cont ha)).sub continuousOn_const).sub (continuousOn_const.mul g)).div
    (continuousOn_const.add g) ?_
  rw [uIcc_of_le ha]
  exact fun _ ht => (add_pos one_pos (m.fluid.1.g_pos ht.2)).ne'

theorem Smooth.H_ac (m : Smooth p n) (ha : a ≤ 0) :
    AbsolutelyContinuousOnInterval (fieldH p) a 0 :=
  Propagation.exp_ac ((m.rate_cont ha).intervalIntegrable
    |>.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc)

theorem Smooth.H_rate (m : Smooth p n) (ht : t < 0) :
    HasDerivAt (fieldH p) (slope p t * fieldH p t / (1+p.g t)) t := by
  have int : IntervalIntegrable (logRate p) volume 0 t :=
    (m.rate_cont ht.le).intervalIntegrable.symm
  have c := m.rate_cont (show t - 1 ≤ 0 by linarith)
  rw [uIcc_of_le (by linarith : t-1 ≤ 0)] at c
  have co := c.mono Ioo_subset_Icc_self
  have hi : t ∈ Ioo (t-1) 0 := ⟨by linarith,ht⟩
  apply (intervalIntegral.integral_hasDerivAt_right int
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo co t hi)
    (co.continuousAt (isOpen_Ioo.mem_nhds hi))).exp.congr_deriv
  unfold fieldH logRate
  ring

private theorem raw_rate (m : Smooth p n) (ht : t < 0) (r : p.Rates (Vacuum.index n) t) :
    ∃ k, (lift p).Rates (Vacuum.index n) t k := by
  have hg := m.fluid.1.g_pos ht.le
  have hf := m.fluid.1.horizon _ ht.le
  have hs := m.fluid.1.s_pos ht.le
  have hsum := add_pos_of_nonneg_of_pos (m.fluid.2.1 t ht.le) (m.fluid.1.pressure t ht)
  let k := (2*p.E t - deriv p.E t*(1+p.g t)) / ((p.E t+p.P t)*p.g t)
  have he : HasDerivAt p.E ((2*p.E t-k*(p.E t+p.P t)*p.g t)/(1+p.g t)) t := by
    apply (m.diff _ ht.le).hasDerivAt.congr_deriv
    unfold k
    field_simp
    ring
  have dq := density_rate hs hg r.1 r.2.1 he
  have dg := (r.metric m.fluid.1 ht.le).1
  have dy := ((r.2.2.fun_add dq).sub_const 2).fun_sub (dg.const_mul 2)
  have dh := m.H_rate ht
  have e : p.E t = (p.q t-3*p.b t)*p.s t := by
    unfold Profile.q Profile.b
    field_simp
    ring
  have b : p.P t = p.b t*p.s t := (div_mul_cancel₀ _ hs.ne').symm
  have hgs : p.s t = p.g t*p.f t := (div_mul_cancel₀ _ hf.ne').symm
  have id : p.f t*(1+2*p.g t) = 1+2*p.P t := by
    have h : p.g t*p.f t = p.u t+p.P t := hgs.symm
    have f : p.f t = 1-2*p.u t := rfl
    linarith
  refine ⟨k,r.1,r.2.1,he,dh,?_⟩
  change HasDerivAt (fun w => slope p w * fieldH p w)
    ((-((1+p.P t-p.E t)/p.f t)*(slope p t*fieldH p t) +
    ((Vacuum.index n+2-5*p.E t-9*p.P t-k*(p.E t+p.P t))/p.f t+4*p.g t^2)*fieldH p t) /
    (1+p.g t)) t
  apply (dy.fun_mul dh).congr_deriv
  simp only [slope]
  rw [e,b,hgs]
  rw [b,hgs] at id
  field_simp
  linear_combination (2 - (p.Y t + p.q t - 2 - 2*p.g t))*fieldH p t*id

theorem Smooth.reconstruct (m : Smooth p n) : (lift p).Input n := by
  have r := m.fluid.1
  have hc := m.fluid.2.2.1
  rw [show Background.centralRoot (Vacuum.index n) = (n:ℝ)+1 by
    rw [show Vacuum.index n = ((n:ℝ)+2-1)*(n+2+2) by unfold Vacuum.index; ring,
        Background.centralRoot_order (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring] at hc
  refine ⟨r.mass,r.horizon,r.pressure,r.surface,m.fluid.2.1,?_,?_,?_,
    r.centre.1,r.centre.2.1,m.central,Eventually.of_forall (fieldH_pos p),?_⟩
  · intro a ha
    have c := m.q_cont ha
    rw [uIcc_of_le ha] at c
    obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,ha,le_rfl⟩ c
    exact ⟨_,fun _ ht => hm ht⟩
  · intro a ha
    obtain ⟨u,P,y⟩ := r.ac _ ha
    have ah := m.H_ac ha
    exact ⟨u,P,ah,by rw [adjusted]; exact y.fun_mul ah⟩
  · have ne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [ne,r.equations] with x nx eq hx
    exact raw_rate m (lt_of_le_of_ne hx nx) (eq hx)
  · have h := ((hc.add m.central).sub_const 2).sub (r.centre_field.2.2.const_mul 2)
    rw [show (n:ℝ)+1+3-2-2*0 = n+2 by ring] at h
    exact h.congr' (Eventually.of_forall fun x =>
      (mul_div_cancel_right₀ (slope p x) (fieldH_pos p x).ne').symm)

open Background Realization

private theorem approximant_smooth {G δ : ℝ} (hG : 0 < G) (htop : G ≤ 2) (hd : 0 < δ)
    {U : ℝ → ℝ} (hp : (profile hG hd U).Fluid (Vacuum.index n)) :
    Smooth (profile hG hd U) n := by
  refine ⟨hp,fun w _ =>
    ((SoundSpeed.E_rate hG hd _).comp w (time_deriv hG hd w)).differentiableAt,?_⟩
  obtain ⟨X,_,hx,hf,_⟩ := Family.central_limits hG htop hd
  have hg := regularG_centre G hd
  have lim := ((hg.mul (((hx.const_mul 2).div hf one_ne_zero).const_add (Family.k G))).div
    (hg.const_add 1) (by norm_num)).const_sub 3
  norm_num at lim
  apply (lim.comp (time hG hd).tendsto_atBot).congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with w hw
  have f := Family.f_pos hG htop hd (time_nonpos hG hd hw)
  have g := (regularG_range hG hd (time hG hd w)).1
  simp only [Function.comp_apply,Profile.q,Profile.s,profile,
    Family.E,Family.uRate,Family.gap,Family.P,add_sub_cancel]
  field_simp
  unfold Family.u
  ring

/-- Sharpness with the original perturbation, its logarithmic derivative
and the central and surface conditions. For G ≤ 1 even the approximants
in this statement have a single subluminal barotrope. -/
theorem sharp (n : ℕ) {G : ℝ} (hG : 0 < G) (htop : G ≤ 2) :
    let S := {y | ∃ d : MetricTide, d.Input n ∧ d.star.Fluid (Vacuum.index n) ∧
      d.star.peak < G ∧ (G ≤ 1 → d.star.Subluminal) ∧ deform (Vacuum.exterior n) d.star = y}
    IsGLB S (Lstar (Vacuum.exterior n) G) ∧ Lstar (Vacuum.exterior n) G ∉ S := by
  intro S
  have lt : ∀ y ∈ S, Lstar (Vacuum.exterior n) G < y := by
    rintro y ⟨d,m,_,hg,_,rfl⟩
    exact m.electric hG htop (m.project.cap_iff.mp hg.le)
  refine ⟨⟨fun {y} hy => (lt y hy).le,?_⟩,fun h => (lt _ h).false⟩
  intro y hy
  obtain ⟨f,lim,realize⟩ := approaching (Vacuum.exterior n) (Vacuum.index_pos n) hG htop
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨p,hp,hg,hc,eq,U,he⟩ := realize δ hd
  have smooth : Smooth p n := by
    subst p
    exact approximant_smooth hG htop hd hp
  refine hy ⟨lift p,smooth.reconstruct,?_⟩
  rw [star_lift]
  exact ⟨hp,hg,hc,eq⟩

end
end TidalGravity.MetricTide
