import TidalGravity.Star
import TidalGravity.Family
import TidalGravity.RegularFlux
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The explicit regular backgrounds are written in log radius t, whereas
the comparison theorem uses the log optical coordinate w. This file
reconstructs the physical profile, including the projected tide, with the
surface and central conditions required by the single-star theorem.
-/

open Filter Set MeasureTheory
open scoped Topology
namespace TidalGravity.Realization
open Background Family
noncomputable section

variable {G δ t w L y₀ : ℝ} {U : ℝ → ℝ}

/-- The logarithm of r times the lapse, normalized at the surface. -/
def tau (G δ t : ℝ) :=
  t + (G/2)*Real.log ((δ + Real.exp (2*t))/(δ+1))

theorem tau_zero (G : ℝ) (hδ : 0 < δ) : tau G δ 0 = 0 := by
  simp [tau, div_self (by positivity : δ+1 ≠ 0)]

theorem tau_deriv (G : ℝ) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (tau G δ) (1 + regularG G δ t) t := by
  have E := ((hasDerivAt_id' t).const_mul 2).exp
  have d := ((E.const_add δ).div_const (δ+1)).log (by dsimp; positivity)
  convert! (hasDerivAt_id' t).fun_add (d.const_mul (G/2)) using 1
  unfold regularG
  field_simp

theorem tau_strict (hG : 0 < G) (hδ : 0 < δ) : StrictMono (tau G δ) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(tau_deriv G hδ t).deriv]
  exact add_pos one_pos (regularG_range hG hδ t).1

theorem tau_onto (hG : 0 < G) (hδ : 0 < δ) : Function.Surjective (tau G δ) := by
  have cont : Continuous (tau G δ) :=
    continuous_iff_continuousAt.mpr fun t => (tau_deriv G hδ t).continuousAt
  apply cont.surjective
  · apply tendsto_atTop_mono' _ _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hh := Real.one_le_exp (x := 2*t) (by positivity)
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr
        (add_le_add_right hh _))))
  · apply tendsto_atBot_mono' _ _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hh := Real.exp_le_one_iff.mpr (by linarith : 2*t ≤ 0)
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr
          (add_le_add_right hh _))))

/-- Its inverse is defined on the entire real line. -/
def time (hG : 0 < G) (hδ : 0 < δ) : ℝ ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective (tau G δ) (tau_strict hG hδ) (tau_onto hG hδ)).symm

theorem tau_time (hG : 0 < G) (hδ : 0 < δ) (w : ℝ) :
    tau G δ (time hG hδ w) = w := (time hG hδ).symm_apply_apply _

@[simp] theorem time_zero (hG : 0 < G) (hδ : 0 < δ) : time hG hδ 0 = 0 :=
  (tau_strict hG hδ).injective ((tau_time hG hδ 0).trans (tau_zero G hδ).symm)

theorem time_nonpos (hG : 0 < G) (hδ : 0 < δ) (hw : w ≤ 0) : time hG hδ w ≤ 0 := by
  simpa using (time hG hδ).monotone hw

theorem time_neg (hG : 0 < G) (hδ : 0 < δ) (hw : w < 0) : time hG hδ w < 0 := by
  simpa using (time hG hδ).strictMono hw

theorem time_deriv (hG : 0 < G) (hδ : 0 < δ) (w : ℝ) :
    HasDerivAt (time hG hδ) (1 + regularG G δ (time hG hδ w))⁻¹ w :=
  HasDerivAt.of_local_left_inverse (time hG hδ).continuous.continuousAt
    (tau_deriv G hδ _) (add_pos one_pos (regularG_range hG hδ _).1).ne'
    (Eventually.of_forall (tau_time hG hδ))

/-! ## One-sided evolution suffices up to the surface -/

/-- A continuous right rate gives the ordinary derivative in the interior
and the derivative from the left at the surface. Extend the rate by a
constant past zero before taking its primitive. -/
private theorem right_rate {v d : ℝ → ℝ}
    (c : ContinuousOn v (Iic 0)) (cd : ContinuousOn d (Iic 0))
    (right : ∀ t < 0, HasDerivWithinAt v (d t) (Ici t) t) (ht : t ≤ 0) :
    HasDerivWithinAt v (d t) (Iic 0) t := by
  let D := fun x => d (min x 0)
  have hc : Continuous D := cd.comp_continuous (continuous_id.min continuous_const)
    (fun x => min_le_right x 0)
  let A (x : ℝ) := ∫ z in (0 : ℝ)..x, D z
  have der (x : ℝ) : HasDerivAt A (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  have eq (x : ℝ) (hx : x ≤ 0) : v x = A x + (v 0 - A 0) := by
    have flat : ∀ y ∈ Ico x 0, HasDerivWithinAt (v - A) 0 (Ici y) y := by
      intro y hy
      have h := (right y hy.2).sub (der y).hasDerivWithinAt
      simpa only [D, min_eq_left hy.2.le, sub_self] using h
    have H := constant_of_has_deriv_right_zero
      ((c.mono Icc_subset_Iic_self).sub ca.continuousOn) flat 0 (right_mem_Icc.mpr hx)
    simp only [Pi.sub_apply] at H
    linarith
  have dA := ((der t).add_const (v 0 - A 0)).hasDerivWithinAt (s := Iic 0)
  rw [show D t = d t by simp [D, min_eq_left ht]] at dA
  exact dA.congr eq (eq _ ht)

private theorem c1 {v d : ℝ → ℝ} (cd : ContinuousOn d (Iic 0))
    (der : ∀ t ≤ 0, HasDerivWithinAt v (d t) (Iic 0) t) :
    ContDiffOn ℝ 1 v (Iic 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic 0)]
  exact ⟨fun t ht => (der t ht).differentiableWithinAt, cd.congr
    fun t ht => (der t ht).derivWithin (uniqueDiffOn_Iic 0 t ht)⟩

private theorem metric_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < metric G δ t := by
  have hf := f_pos hG hcap hδ ht
  rw [f_eq] at hf
  exact pos_of_mul_pos_left (one_div_pos.mp hf) (sq_nonneg _)

private theorem rate_cont (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) :
    ContinuousOn (fun s => Limit.rate L (regularG G δ s) (metric G δ s) (U s)) (Iic 0) := by
  let d := fun s => Limit.rate L (regularG G δ s) (metric G δ s) (U s)
  have ch : ContinuousOn (metric G δ) (Iic 0) :=
    fun s hs => ((metric_regular hG hcap hδ).ode s hs).continuousWithinAt
  have cg := continuous_g G hδ
  have cU := ev.cont
  have cx : ContinuousOn (fun s => Limit.x (regularG G δ s)) (Iic 0) :=
    (cg.continuousOn.div (continuousOn_const.add cg.continuousOn)
      (fun s _ => (add_pos one_pos (regularG_range hG hδ s).1).ne')).pow 2
  have cd : ContinuousOn d (Iic 0) := by
    unfold d Limit.rate
    exact (continuousOn_const.add cg.continuousOn).mul
      ((((continuousOn_const.mul cx).div ch.sqrt
        (fun _ hs => (Real.sqrt_pos.mpr (metric_pos hG hcap hδ hs)).ne')).add cU).sub
        (((ch.sqrt.pow 3).mul (cU.pow 2)).div cx
          (fun s _ => (Limit.x_pos (regularG_range hG hδ s).1).ne')))
  exact cd

theorem flux_deriv (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) (ht : t ≤ 0) :
    HasDerivWithinAt U (Limit.rate L (regularG G δ t) (metric G δ t) (U t)) (Iic 0) t :=
  right_rate ev.cont (rate_cont hG hcap hδ ev) ev.ode ht

/-! ## The profile in the optical clock -/

def tide (G δ : ℝ) (U : ℝ → ℝ) (t : ℝ) :=
  U t / ((regularG G δ t)^2 * (√(f G δ t))^3)

def profile (hG : 0 < G) (hδ : 0 < δ) (U : ℝ → ℝ) : Profile where
  u := u G δ ∘ time hG hδ
  P := P G δ ∘ time hG hδ
  E := E G δ ∘ time hG hδ
  Y := tide G δ U ∘ time hG hδ

theorem profile_f (hG : 0 < G) (hδ : 0 < δ) (U : ℝ → ℝ) (w : ℝ) :
    (profile hG hδ U).f w = f G δ (time hG hδ w) := by
  simp only [profile, Profile.f, Function.comp_apply, u]
  ring

theorem profile_g (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (U : ℝ → ℝ) (hw : w ≤ 0) :
    (profile hG hδ U).g w = regularG G δ (time hG hδ w) := by
  have hf := f_pos hG hcap hδ (time_nonpos hG hδ hw)
  unfold Profile.g
  rw [profile_f]
  simp only [Profile.s, profile, Function.comp_apply, P, add_sub_cancel]
  field_simp

theorem profile_h (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (U : ℝ → ℝ) (hw : w ≤ 0) :
    (profile hG hδ U).h w = metric G δ (time hG hδ w) := by
  have hf := f_pos hG hcap hδ (time_nonpos hG hδ hw)
  have hg := (regularG_range hG hδ (time hG hδ w)).1
  have hh := metric_pos hG hcap hδ (time_nonpos hG hδ hw)
  let p := profile hG hδ U
  have hf' : 0 < p.f w := by rw [profile_f]; exact hf
  have hgs : p.g w * p.f w = p.s w := div_mul_cancel₀ _ hf'.ne'
  have hg' : 0 < p.g w := by rw [profile_g hG hcap hδ U hw]; exact hg
  have hh' : p.h w = 1/(p.f w * (1+p.g w)^2) := Field.metric_formula hf' hg'.le hgs
  rw [hh',profile_f,profile_g hG hcap hδ U hw, f_eq]
  field_simp

theorem profile_U (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (U : ℝ → ℝ) (hw : w ≤ 0) :
    (profile hG hδ U).U w = U (time hG hδ w) := by
  have hf := f_pos hG hcap hδ (time_nonpos hG hδ hw)
  have hg := (regularG_range hG hδ (time hG hδ w)).1
  unfold Profile.U
  rw [profile_f,profile_g hG hcap hδ U hw]
  simp only [profile, Function.comp_apply, tide]
  exact mul_div_cancel₀ _ (by positivity)

theorem profile_g_le (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (U : ℝ → ℝ) (hw : w ≤ 0) :
    (profile hG hδ U).g w ≤ regularG G δ 0 := by
  have mono : StrictMono (regularG G δ) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(g_deriv hG hδ t).deriv]
    exact gRate_pos hG hδ t
  rw [profile_g hG hcap hδ U hw]
  exact mono.monotone (time_nonpos hG hδ hw)

theorem profile_c1 (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) :
    ContDiffOn ℝ 1 (profile hG hδ U).u (Iic 0) ∧
    ContDiffOn ℝ 1 (profile hG hδ U).P (Iic 0) ∧
    ContDiffOn ℝ 1 (profile hG hδ U).Y (Iic 0) := by
  have cg := continuous_g G hδ
  have cf : Continuous (f G δ) :=
    continuous_iff_continuousAt.mpr fun t => (f_deriv hG hδ t).continuousAt
  have ct : ContDiffOn ℝ 1 (time hG hδ) (Iic 0) := by
    refine c1 (d := fun w => (1 + regularG G δ (time hG hδ w))⁻¹) ?_
      (fun w _ => (time_deriv hG hδ w).hasDerivWithinAt)
    exact (continuous_const.add (cg.comp (time hG hδ).continuous)).continuousOn.inv₀
      (fun _ _ => (add_pos one_pos (regularG_range hG hδ _).1).ne')
  have sg : ContDiffOn ℝ 1 (regularG G δ) (Iic 0) := by
    refine c1 (d := fun t => gRate G (regularG G δ t)) ?_
      (fun t _ => (g_deriv hG hδ t).hasDerivWithinAt)
    unfold gRate
    fun_prop
  have sf : ContDiffOn ℝ 1 (f G δ) (Iic 0) := by
    refine c1 (d := fun t => -2 * uRate G δ t) ?_
      (fun t _ => (f_deriv hG hδ t).hasDerivWithinAt)
    unfold uRate gap
    apply Continuous.continuousOn
    fun_prop (disch := intro t; exact (add_pos one_pos (regularG_range hG hδ t).1).ne')
  have su : ContDiffOn ℝ 1 (u G δ) (Iic 0) := by
    unfold u
    fun_prop
  have sp : ContDiffOn ℝ 1 (P G δ) (Iic 0) := by
    unfold P
    fun_prop
  have sU : ContDiffOn ℝ 1 U (Iic 0) :=
    c1 (rate_cont hG hcap hδ ev) (fun _ ht => flux_deriv hG hcap hδ ev ht)
  have sY : ContDiffOn ℝ 1 (tide G δ U) (Iic 0) := by
    have root := sf.sqrt (fun _ ht => (f_pos hG hcap hδ ht).ne')
    apply sU.fun_div ((sg.pow 2).mul (root.pow 3))
    intro t ht
    have := (regularG_range hG hδ t).1
    have := f_pos hG hcap hδ ht
    positivity
  have maps : MapsTo (time hG hδ) (Iic 0) (Iic 0) := fun _ hw => time_nonpos hG hδ hw
  exact ⟨su.comp ct maps, sp.comp ct maps, sY.comp ct maps⟩

private theorem profile_flux_deriv (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) (hw : w < 0) :
    let p := profile hG hδ U
    HasDerivAt p.U (Comparison.flow L (√(p.h w)) (p.x w) (p.U w)) w := by
  have ht := time_neg hG hδ hw
  have dg := (flux_deriv hG hcap hδ ev ht.le).hasDerivAt (Iic_mem_nhds ht)
  have hU := dg.comp w (time_deriv hG hδ w)
  have heq : (profile hG hδ U).U =ᶠ[𝓝 w] U ∘ time hG hδ := by
    filter_upwards [Iic_mem_nhds hw] with s hs using profile_U hG hcap hδ U hs
  dsimp only
  apply (hU.congr_of_eventuallyEq heq).congr_deriv
  unfold Profile.x
  rw [profile_h hG hcap hδ U hw.le, profile_g hG hcap hδ U hw.le,
    profile_U hG hcap hδ U hw.le]
  have hg := (regularG_range hG hδ (time hG hδ w)).1
  unfold Limit.rate Comparison.flow Limit.x Field.slopeSq
  rw [mul_comm _ (_⁻¹), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Reverse the projected tidal change of variables, without invoking
regularity of the profile being constructed. -/
theorem reverse_flux {p : Profile} (hf : 0 < p.f w) (hg : 0 < p.g w)
    (du : HasDerivAt p.u ((p.E w - p.u w)/(1 + p.g w)) w)
    (dp : HasDerivAt p.P ((2*p.P w - (p.E w + p.P w)*p.g w)/(1+p.g w)) w)
    (dY : DifferentiableAt ℝ p.Y w)
    (dU : HasDerivAt p.U (Comparison.flow L (√(p.h w)) (p.x w) (p.U w)) w) :
    p.Rates L w := by
  have hgs : p.g w * p.f w = p.s w := div_mul_cancel₀ _ hf.ne'
  have hs : 0 < p.s w := hgs ▸ mul_pos hg hf
  have hr := Real.sqrt_pos.mpr hf
  have df : HasDerivAt p.f (-(2*((p.E w-p.u w)/(1+p.g w)))) w :=
    (du.const_mul 2).const_sub 1
  have dg : HasDerivAt p.g
      (p.g w*((p.q w-1)+(p.q w-2*p.b w-2)*p.g w)/(1+p.g w)) w := by
    apply ((du.fun_add dp).fun_div df hf.ne').congr_deriv
    unfold Profile.q Profile.b
    change ((_ + _) * p.f w - p.s w * _) / p.f w ^ 2 = _
    rw [← hgs]
    field_simp
    unfold Profile.g Profile.s
    field_simp
    ring
  have dr : HasDerivAt (fun t => √(p.f t))
      (√(p.f w)*((1-p.q w+2*p.b w)*p.g w)/(1+p.g w)) w := by
    apply (df.sqrt hf.ne').congr_deriv
    unfold Profile.q Profile.b
    rw [← hgs]
    field_simp
    rw [Real.sq_sqrt hf.le]
    unfold Profile.g Profile.s
    field_simp
    ring
  have hh : √(p.h w) = 1 / (√(p.f w) * (1 + p.g w)) := by
    have hh' : p.h w = 1 / (p.f w * (1+p.g w)^2) := Field.metric_formula hf hg.le hgs
    rw [hh', Real.sqrt_div one_pos.le, Real.sqrt_one,
      Real.sqrt_mul hf.le,Real.sqrt_sq (by positivity)]
  have he : (√(p.f w))^2*(1+2*p.g w) = 1+2*(√(p.f w))^2*p.g w*p.b w := by
    rw [Real.sq_sqrt hf.le]
    have eq : p.f w * p.g w = p.s w := (mul_comm _ _).trans hgs
    rw [show 2*p.f w*p.g w = 2*p.s w by rw [mul_assoc,eq]]
    unfold Profile.b
    field_simp
    change p.f w * (1 + 2 * p.g w) = 1 + 2 * p.P w
    unfold Profile.f Profile.s at eq
    unfold Profile.f
    linarith only [eq]
  have changeU := (Comparison.change_of_variables hr hg L (p.Y w) (p.q w) (p.b w) he).2
  rw [hh] at dU
  have eq := (((dg.fun_pow 2).fun_mul (dr.fun_pow 3)).fun_mul dY.hasDerivAt).unique dU
  have eq' := eq.trans changeU.symm
  norm_num at eq'
  refine ⟨du, dp, dY.hasDerivAt.congr_deriv ?_⟩
  apply mul_left_cancel₀ (by positivity : (p.g w)^2*(√(p.f w))^3 ≠ 0)
  rw [← Real.sq_sqrt hf.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  linear_combination eq'

theorem profile_rates (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) (hw : w < 0) :
    (profile hG hδ U).Rates L w := by
  have dt := time_deriv hG hδ w
  have ht := time_neg hG hδ hw
  refine reverse_flux ?_ ?_ ?_ ?_ ?_ (profile_flux_deriv hG hcap hδ ev hw)
  · rw [profile_f]
    exact f_pos hG hcap hδ ht.le
  · rw [profile_g hG hcap hδ U hw.le]
    exact (regularG_range hG hδ _).1
  · apply ((u_deriv hG hδ _).comp w dt).congr_deriv
    rw [profile_g hG hcap hδ U hw.le]
    simp only [profile, Function.comp_apply, E, div_eq_mul_inv]
    ring
  · apply ((P_deriv hG hδ _).comp w dt).congr_deriv
    rw [profile_g hG hcap hδ U hw.le]
    simp only [profile, Function.comp_apply, div_eq_mul_inv]
    ring
  · exact ((profile_c1 hG hcap hδ ev).2.2.differentiableOn one_ne_zero _ hw.le).differentiableAt
      (Iic_mem_nhds hw)

/-! ## The regular centre and the sharpness witness -/

theorem profile_centre (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (hy : Tendsto (fun t => U t / Limit.x (regularG G δ t)) atBot (𝓝 y₀)) :
    let p := profile hG hδ U
    Tendsto p.P atBot (𝓝 0) ∧
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun t => p.u t / p.P t) atBot (𝓝 c)) ∧
    Tendsto p.Y atBot (𝓝 y₀) := by
  obtain ⟨X,hX,hx,hf,_⟩ := central_limits hG hcap hδ
  have dg := regularG_centre G hδ
  have dp : Tendsto (fun t => P G δ t / regularG G δ t) atBot (𝓝 (1-X)) := by
    apply (hf.sub hx).congr'
    filter_upwards with t
    have hg := (regularG_range hG hδ t).1
    simp only [P]
    field_simp
  have p0 : Tendsto (P G δ) atBot (𝓝 0) := by
    have H := dp.mul dg
    rw [mul_zero] at H
    exact H.congr' (Eventually.of_forall fun t =>
      div_mul_cancel₀ _ (regularG_range hG hδ t).1.ne')
  have up : Tendsto (fun t => u G δ t / P G δ t) atBot (𝓝 (X/(1-X))) := by
    apply (hx.div dp (sub_pos.mpr hX.2).ne').congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    have hg := (regularG_range hG hδ t).1
    have hp := P_pos hG hcap hδ ht
    simp only [Pi.div_apply]
    field_simp
  have y : Tendsto (tide G δ U) atBot (𝓝 y₀) := by
    have den := ((dg.const_add 1).pow 2).mul (hf.sqrt.pow 3)
    have H := hy.div den (by norm_num)
    norm_num at H
    apply H.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have hg := (regularG_range hG hδ t).1
    have hr := Real.sqrt_pos.mpr (f_pos hG hcap hδ ht)
    simp only [Pi.div_apply,Limit.x,tide]
    field_simp
  have hw := (time hG hδ).tendsto_atBot
  exact ⟨p0.comp hw,⟨_,div_pos hX.1 (sub_pos.mpr hX.2),up.comp hw⟩,y.comp hw⟩

theorem profile_regular (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) (hy₀ : 0 < y₀)
    (hy : Tendsto (fun t => U t / Limit.x (regularG G δ t)) atBot (𝓝 y₀)) :
    (profile hG hδ U).Regular L := by
  constructor
  · exact fun _ hw => u_pos hG hcap hδ (time_nonpos hG hδ hw)
  · intro w hw
    rw [profile_f]
    exact f_pos hG hcap hδ (time_nonpos hG hδ hw)
  · exact fun _ hw => P_pos hG hcap hδ (time_neg hG hδ hw)
  · simpa only [profile, Function.comp_apply, time_zero] using P_surface hG hδ
  · intro a ha
    have sub : uIcc a 0 ⊆ Iic (0 : ℝ) := by
      rw [uIcc_of_le ha]
      exact Icc_subset_Iic_self
    obtain ⟨cu,cp,cy⟩ := profile_c1 hG hcap hδ ev
    exact ⟨(cu.mono sub).absolutelyContinuousOnInterval,
      (cp.mono sub).absolutelyContinuousOnInterval, (cy.mono sub).absolutelyContinuousOnInterval⟩
  · have nz : ∀ᵐ w : ℝ, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [nz] with w hw ht using profile_rates hG hcap hδ ev (lt_of_le_of_ne ht hw)
  · obtain ⟨hp,⟨c,_,hc⟩,hY⟩ := profile_centre hG hcap hδ hy
    exact ⟨hp,⟨c,hc⟩,⟨y₀,hy₀,hY⟩⟩

/-- A flux with the regular central asymptotic realizes an actual member of
the comparison class, with the same surface data and a strict gravity cap. -/
theorem realize (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U) (hy₀ : 0 < y₀)
    (hy : Tendsto (fun t => U t / Limit.x (regularG G δ t)) atBot (𝓝 y₀)) :
    ∃ p : Profile, p.Regular L ∧
      (∀ w ≤ 0, p.g w ≤ regularG G δ 0) ∧ regularG G δ 0 < G ∧
      p.h 0 = metric G δ 0 ∧ p.U 0 = U 0 ∧ ∀ w ≤ 0, 0 < p.E w := by
  refine ⟨profile hG hδ U, profile_regular hG hcap hδ ev hy₀ hy,
    fun _ hw => profile_g_le hG hcap hδ U hw, (regularG_range hG hδ 0).2, ?_, ?_,
    fun _ hw => E_pos hG hcap hδ (time_nonpos hG hδ hw)⟩
  · simpa only [time_zero] using profile_h hG hcap hδ U le_rfl
  · simpa only [time_zero] using profile_U hG hcap hδ U le_rfl

/-- The factor in the central normalization of `Regular.tide_exists`
tends to one. Thus it gives exactly the central input used above. -/
theorem ratio_centre (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ)
    (hy : Tendsto (fun t => (1 + regularG G δ t) * (√(metric G δ t))^3 * U t /
      Limit.x (regularG G δ t)) atBot (𝓝 y₀)) :
    Tendsto (fun t => U t / Limit.x (regularG G δ t)) atBot (𝓝 y₀) := by
  have hg := (regularG_centre G hδ).const_add 1
  have hh := ((metric_regular hG hcap hδ).metric_centre hG hcap hδ).sqrt.pow 3
  have H := hy.div (hg.mul hh) (by norm_num)
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  have gpos := (regularG_range hG hδ t).1
  have hpos := metric_pos hG hcap hδ ht
  have xpos := Limit.x_pos gpos
  simp only [Pi.div_apply]
  field_simp

/-- This version takes the unmodified outputs of `Regular.tide_exists`. -/
theorem realize_tide (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (hL : 0 < L)
    (ev : Limit.Evolves L (regularG G δ) (metric G δ) U)
    (hy : Tendsto (fun t => (1 + regularG G δ t) * (√(metric G δ t))^3 * U t /
      Limit.x (regularG G δ t)) atBot (𝓝 (centralRoot L))) :
    ∃ p : Profile, p.Regular L ∧
      (∀ w ≤ 0, p.g w ≤ regularG G δ 0) ∧ regularG G δ 0 < G ∧
      p.h 0 = metric G δ 0 ∧ p.U 0 = U 0 ∧ (∀ w ≤ 0, 0 < p.E w) ∧
      Tendsto p.Y atBot (𝓝 (centralRoot L)) ∧ p = profile hG hδ U := by
  have hr := ratio_centre hG hcap hδ hy
  refine ⟨profile hG hδ U, profile_regular hG hcap hδ ev (centralRoot_pos hL) hr,
    fun _ hw => profile_g_le hG hcap hδ U hw, (regularG_range hG hδ 0).2, ?_, ?_,
    fun _ hw => E_pos hG hcap hδ (time_nonpos hG hδ hw),
    (profile_centre hG hcap hδ hr).2.2, rfl⟩
  · simpa only [time_zero] using profile_h hG hcap hδ U le_rfl
  · simpa only [time_zero] using profile_U hG hcap hδ U le_rfl

/-- The same witness realizes the single-star comparison and the uniform
bounds required by `Family.regular_flux_limit`, without any flux assumptions. -/
theorem regular_exists (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ (U : ℝ → ℝ) (p : Profile),
      Limit.Evolves L (regularG G δ) (metric G δ) U ∧
      (∀ t ≤ 0, U t ∈ Icc 0 (Reference.N (Limit.x G) L (h0 G))) ∧
      p.Regular L ∧ (∀ w ≤ 0, p.g w ≤ regularG G δ 0) ∧ regularG G δ 0 < G ∧
      p.h 0 = metric G δ 0 ∧ p.U 0 = U 0 ∧ (∀ w ≤ 0, 0 < p.E w) ∧
      Tendsto p.Y atBot (𝓝 (centralRoot L)) ∧ p = profile hG hδ U := by
  obtain ⟨U,ev,bounds,_,hy⟩ := (metric_regular hG hcap hδ).tide_exists hG hcap hδ hL
  obtain ⟨p,hp⟩ := realize_tide hG hcap hδ hL ev hy
  exact ⟨U,p,ev,fun _ ht => Ioo_subset_Icc_self (bounds _ ht),hp⟩

end
end TidalGravity.Realization
