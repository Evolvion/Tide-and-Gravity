import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A decreasing comparison solution for electric tides

This file treats only the reference ODE in its independent variable `h`.
The actual star need not have monotone `h`. No derivative of the cap `z`
or of the moving zero `N` is used. At the singular left endpoint only
continuity and a trace value are required.
-/

noncomputable section

open Set Filter Topology

namespace TidalGravity.Reference

/-- A strictly positive initial value cannot reach zero under a linear
differential inequality. The coefficient may be singular at the initial
endpoint, since integration starts strictly to its right. -/
theorem positive_at_right {a b x : ℝ} {w k : ℝ → ℝ}
    (hax : a < x) (hw : ContinuousOn w (Icc a x)) (hstart : 0 < w a)
    (hk : ContinuousOn k (Ioo a b)) (hx : x < b)
    (hd : ∀ t ∈ Ioo a x, DifferentiableAt ℝ w t)
    (hineq : ∀ t ∈ Ioo a x, 0 ≤ deriv w t + k t * w t) : 0 < w x := by
  by_contra! hfail
  obtain ⟨y, hy, hv⟩ := intermediate_value_Icc' hax.le hw
    (show w a / 2 ∈ Icc (w x) (w a) from ⟨by linarith, by linarith⟩)
  have hay : a < y := hy.1.lt_of_ne (by rintro rfl; linarith)
  have hyx : y < x := hy.2.lt_of_ne (by rintro rfl; linarith)
  let A (t : ℝ) := ∫ u in y..t, k u
  have hA (t : ℝ) (ht : t ∈ Icc y x) : HasDerivAt A (k t) t := by
    have hu : t ∈ Ioo a b := Icc_subset_Ioo hay hx ht
    have hc : ContinuousOn k (uIcc y t) := by
      rw [uIcc_of_le ht.1]
      exact hk.mono (Icc_subset_Ioo hay hu.2)
    exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
      (hk.stronglyMeasurableAtFilter isOpen_Ioo t hu)
      (hk.continuousAt (isOpen_Ioo.mem_nhds hu))
  let W (t : ℝ) := Real.exp (A t) * w t
  have hW : ContinuousOn W (Icc y x) := by
    have hc : ContinuousOn A (Icc y x) := fun t ht =>
      (hA t ht).continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn hc).mul (hw.mono (Icc_subset_Icc hay.le le_rfl))
  have hm : MonotoneOn W (Icc y x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc y x) hW
    · rw [interior_Icc]
      exact fun t ht => (((hA t (Ioo_subset_Icc_self ht)).exp.fun_mul
        (hd t ⟨hay.trans ht.1, ht.2⟩).hasDerivAt).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    have hu : t ∈ Ioo a x := ⟨hay.trans ht.1, ht.2⟩
    have hp := mul_nonneg (Real.exp_pos (A t)).le (hineq t hu)
    unfold W
    rw [((hA t (Ioo_subset_Icc_self ht)).exp.fun_mul (hd t hu).hasDerivAt).deriv]
    linarith only [hp]
  have hw0 : 0 < W y := mul_pos (Real.exp_pos _) (by linarith : 0 < w y)
  have hw1 : W x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfail
  exact (not_lt_of_ge hw1) (hw0.trans_le (hm (left_mem_Icc.mpr hyx.le)
    (right_mem_Icc.mpr hyx.le) hyx.le))

/-- The constant cap up to the vacuum switch. -/
def z (a h : ℝ) : ℝ := min a (1 - h)

/-- Positive root of the reduced quadratic. -/
def m (L h : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * L * h)) / 2

/-- Moving positive zero of the reference flux. -/
def N (a L h : ℝ) : ℝ := z a h * m L h / (h * Real.sqrt h)

/-- The evolution rate of the tidal flux. -/
def flux (L h x u : ℝ) : ℝ :=
  L * x / Real.sqrt h + u - h * Real.sqrt h * u ^ 2 / x

/-- The evolution rate of the independent variable along the reference. -/
def speed (a h : ℝ) : ℝ := 2 * h * (h + 2 * z a h - 1)

variable {a L h : ℝ}

theorem z_pos (ha : 0 < a) (hh : h < 1) : 0 < z a h :=
  lt_min ha (sub_pos.mpr hh)

theorem speed_pos (hp : 0 < h) (hh : h ∈ Ioo (1 - 2 * a) 1) :
    0 < speed a h := by
  apply mul_pos (show 0 < 2 * h by positivity)
  unfold z
  rcases min_choice a (1 - h) with e | e
  · rw [e]
    linarith only [hh.1]
  · rw [e]
    linarith only [hh.2]

theorem one_lt_m (hL : 0 < L) (hh : 0 < h) : 1 < m L h := by
  have hu : 1 < Real.sqrt (1 + 4 * L * h) :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith [mul_pos hL hh])
  unfold m
  linarith

theorem m_eq (hL : 0 < L) (hh : 0 < h) : m L h * (m L h - 1) = L * h := by
  unfold m
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * L * h)]

theorem N_pos (ha : 0 < a) (hL : 0 < L) (hh : h ∈ Ioo 0 1) : 0 < N a L h :=
  div_pos (mul_pos (z_pos ha hh.2) (zero_lt_one.trans (one_lt_m hL hh.1)))
    (mul_pos hh.1 (Real.sqrt_pos.mpr hh.1))

/-- The quadratic identity replaces differentiation of the moving zero. -/
theorem N_eq (hL : 0 < L) (hh : 0 < h) :
    N a L h = z a h * L / ((m L h - 1) * Real.sqrt h) := by
  have hp := sub_pos.mpr (one_lt_m hL hh)
  have hs := Real.sqrt_pos.mpr hh
  unfold N
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = z a h * (m L h * (m L h - 1)) * Real.sqrt h := by ring
    _ = _ := by rw [m_eq hL hh]; ring

theorem N_strictAnti (ha : 0 < a) (hL : 0 < L) : StrictAntiOn (N a L) (Ioo 0 1) := by
  intro u hu v hv huv
  have hm : m L u < m L v := by
    have hu0 := hu.1
    have hf := Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1 + 4 * L * u)
      (add_lt_add_right (mul_lt_mul_of_pos_left huv (by positivity : 0 < 4 * L)) 1)
    unfold m
    linarith
  have hu1 := sub_pos.mpr (one_lt_m hL hu.1)
  have hv1 := sub_pos.mpr (one_lt_m hL hv.1)
  have hsu := Real.sqrt_pos.mpr hu.1
  have hden := mul_lt_mul (sub_lt_sub_right hm 1)
    (Real.sqrt_lt_sqrt hu.1.le huv).le hsu hv1.le
  have hz : z a v ≤ z a u := min_le_min_left a (by linarith)
  rw [N_eq hL hu.1, N_eq hL hv.1]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hL.le) (mul_pos hv1 (Real.sqrt_pos.mpr hv.1)).le)
    (div_lt_div_of_pos_left (mul_pos (z_pos ha hu.2) hL) (mul_pos hu1 hsu) hden)

theorem flux_sub (L h x u v : ℝ) :
    flux L h x u - flux L h x v =
      (u - v) * (1 - h * Real.sqrt h * (u + v) / x) := by
  unfold flux
  ring

theorem N_scaled (ha : 0 < a) (hh : h ∈ Ioo 0 1) :
    h * Real.sqrt h * N a L h / z a h = m L h := by
  have hp := hh.1
  have hs := Real.sqrt_pos.mpr hp
  have hz := z_pos ha hh.2
  unfold N
  field_simp

theorem flux_N (ha : 0 < a) (hL : 0 < L) (hh : h ∈ Ioo 0 1) :
    flux L h (z a h) (N a L h) = 0 := by
  have h1 : N a L h * (m L h - 1) = L * z a h / Real.sqrt h := by
    have hm := sub_pos.mpr (one_lt_m hL hh.1)
    have hs := Real.sqrt_pos.mpr hh.1
    rw [N_eq hL hh.1]
    field_simp
  have h2 := N_scaled (L := L) ha hh
  unfold flux
  rw [← h1]
  calc
    _ = N a L h * (m L h - h * Real.sqrt h * N a L h / z a h) := by ring
    _ = 0 := by rw [h2, sub_self, mul_zero]

/-- At every positive argument the flux has exactly the sign of `N - u`. -/
theorem flux_factor (ha : 0 < a) (hL : 0 < L) (hh : h ∈ Ioo 0 1) (u : ℝ) :
    flux L h (z a h) u =
      (N a L h - u) * ((m L h - 1) + h * Real.sqrt h * u / z a h) := by
  have e := flux_sub L h (z a h) u (N a L h)
  rw [flux_N ha hL hh, sub_zero] at e
  rw [e, ← N_scaled (L := L) ha hh]
  ring

theorem flux_factor_pos (ha : 0 < a) (hL : 0 < L) (hh : h ∈ Ioo 0 1)
    {u : ℝ} (hu : 0 < u) :
    0 < (m L h - 1) + h * Real.sqrt h * u / z a h :=
  add_pos (sub_pos.mpr (one_lt_m hL hh.1))
    (div_pos (mul_pos (mul_pos hh.1 (Real.sqrt_pos.mpr hh.1)) hu) (z_pos ha hh.2))

theorem continuous_z (a : ℝ) : Continuous (z a) :=
  continuous_const.min (continuous_const.sub continuous_id)

theorem continuous_speed (a : ℝ) : Continuous (speed a) :=
  (continuous_const.mul continuous_id).mul
    ((continuous_id.add (continuous_const.mul (continuous_z a))).sub continuous_const)

theorem continuousOn_N (a L : ℝ) : ContinuousOn (N a L) (Ioo 0 1) := by
  have hm : Continuous (m L) :=
    (continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id)))).div_const _
  exact ((continuous_z a).mul hm).continuousOn.div
    (continuous_id.mul Real.continuous_sqrt).continuousOn
    (fun h hh => (mul_pos hh.1 (Real.sqrt_pos.mpr hh.1)).ne')

/-- Reference ODE on a right-open interval. The parameter `d` can equal
`1 - 2*a` (singular start), or exceed it (ordinary start). -/
structure Solution (a L d : ℝ) (B : ℝ → ℝ) : Prop where
  continuous : ContinuousOn B (Ico d 1)
  trace : N a L d ≤ B d
  ode : ∀ t ∈ Ioo d 1, HasDerivAt B (flux L t (z a t) (B t) / speed a t) t

variable {d : ℝ} {B : ℝ → ℝ}

private theorem speed_interior (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) (hh : h ∈ Ioo d 1) :
    0 < speed a h :=
  speed_pos (hd.trans hh.1) ⟨hd0.trans_lt hh.1, hh.2⟩

/-- Compare with the fixed value `q = N a L x`.
The source is strictly positive on the whole preceding open interval.
This gives positivity of the solution without any positivity hypothesis. -/
theorem Solution.above (sol : Solution a L d B) (ha : 0 < a) (hL : 0 < L)
    (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) {x : ℝ} (hx : x ∈ Ioo d 1) :
    N a L x < B x := by
  let q := N a L x
  let k := fun t => (t * Real.sqrt t * (B t + q) / z a t - 1) / speed a t
  have hx0 : x ∈ Ioo 0 1 := ⟨hd.trans hx.1, hx.2⟩
  have hstart : q < B d := (N_strictAnti ha hL ⟨hd, hx.1.trans hx.2⟩ hx0 hx.1).trans_le sol.trace
  have hk : ContinuousOn k (Ioo d 1) := by
    have hc := sol.continuous.mono Ioo_subset_Ico_self
    have hnum := (continuous_id.mul Real.continuous_sqrt).continuousOn.mul
      (hc.add (continuousOn_const (c := q)))
    have hr := hnum.div (continuous_z a).continuousOn (fun t ht => (z_pos ha ht.2).ne')
    exact (hr.sub continuousOn_const).div (continuous_speed a).continuousOn
      (fun t ht => (speed_interior hd hd0 ht).ne')
  have hder (t : ℝ) (ht : t ∈ Ioo d x) :=
    (sol.ode t ⟨ht.1, ht.2.trans hx.2⟩).sub_const q
  apply sub_pos.mp
  apply positive_at_right (w := fun t => B t - q) hx.1
    ((sol.continuous.mono (Icc_subset_Ico_right hx.2)).sub (continuousOn_const (c := q)))
    (sub_pos.mpr hstart) hk hx.2 (fun t ht => (hder t ht).differentiableAt)
  intro t ht
  have ht0 : t ∈ Ioo 0 1 := ⟨hd.trans ht.1, ht.2.trans hx.2⟩
  have hq : q < N a L t := N_strictAnti ha hL ht0 hx0 ht.2
  have hp : 0 < flux L t (z a t) q := by
    rw [flux_factor ha hL ht0]
    exact mul_pos (sub_pos.mpr hq) (flux_factor_pos ha hL ht0 (N_pos ha hL hx0))
  rw [(hder t ht).deriv]
  change 0 ≤ flux L t (z a t) (B t) / speed a t + k t * (B t - q)
  have he := flux_sub L t (z a t) (B t) q
  rw [← sub_add_cancel (flux L t (z a t) (B t)) (flux L t (z a t) q), he]
  unfold k
  convert (div_pos hp (speed_interior hd hd0 ⟨ht.1, ht.2.trans hx.2⟩)).le using 1
  ring

theorem Solution.deriv_neg (sol : Solution a L d B) (ha : 0 < a) (hL : 0 < L)
    (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) {x : ℝ} (hx : x ∈ Ioo d 1) :
    deriv B x < 0 := by
  have hx0 : x ∈ Ioo 0 1 := ⟨hd.trans hx.1, hx.2⟩
  have hgap := sol.above ha hL hd hd0 hx
  rw [(sol.ode x hx).deriv, flux_factor ha hL hx0]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hgap)
    (flux_factor_pos ha hL hx0 ((N_pos ha hL hx0).trans hgap))) (speed_interior hd hd0 hx)

theorem Solution.strictAnti (sol : Solution a L d B) (ha : 0 < a) (hL : 0 < L)
    (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) : StrictAntiOn B (Ico d 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico d 1) sol.continuous
  rw [interior_Ico]
  exact fun _ hx => sol.deriv_neg ha hL hd hd0 hx

private theorem continuousOn_rate (hb : ContinuousOn B (Ico d 1)) (ha : 0 < a)
    (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) :
    ContinuousOn (fun t => flux L t (z a t) (B t) / speed a t) (Ioo d 1) := by
  have hc := hb.mono Ioo_subset_Ico_self
  have h1 := (continuous_const (y := L) |>.mul (continuous_z a)).continuousOn.div
    Real.continuous_sqrt.continuousOn
    (fun t (ht : t ∈ Ioo d 1) => (Real.sqrt_pos.mpr (hd.trans ht.1)).ne')
  have h2 := ((continuous_id.mul Real.continuous_sqrt).continuousOn.mul (hc.pow 2)).div
    (continuous_z a).continuousOn (fun t ht => (z_pos ha ht.2).ne')
  exact ((h1.add hc).sub h2).div (continuous_speed a).continuousOn
    (fun t ht => (speed_interior hd hd0 ht).ne')

/-- The derivative is continuous across the change of branch of `z`. -/
theorem Solution.continuousOn_deriv (sol : Solution a L d B) (ha : 0 < a)
    (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) : ContinuousOn (deriv B) (Ioo d 1) :=
  (continuousOn_rate (L := L) sol.continuous ha hd hd0).congr
    (fun t ht => (sol.ode t ht).deriv)

/-- A continuous solution of the two branches satisfies the same ODE at
the switch. Its derivative there is a conclusion, not an assumption. -/
theorem solution_of_branches (ha : 0 < a) (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d)
    (hc : ContinuousOn B (Ico d 1)) (ht : N a L d ≤ B d)
    (he : ∀ t ∈ Ioo d 1, t ≠ 1 - a →
      HasDerivAt B (flux L t (z a t) (B t) / speed a t) t) :
    Solution a L d B := by
  refine ⟨hc, ht, ?_⟩
  intro x hx
  by_cases hs : x = 1 - a
  · let r := fun t => flux L t (z a t) (B t) / speed a t
    have hcB := (hc.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hx)
    have hcr : ContinuousAt r x :=
      (continuousOn_rate hc ha hd hd0).continuousAt (isOpen_Ioo.mem_nhds hx)
    have hl (t : ℝ) (hu : t ∈ Ioo d x) : HasDerivAt B (r t) t :=
      he t ⟨hu.1, hu.2.trans hx.2⟩ (hu.2.trans_eq hs).ne
    have hr (t : ℝ) (hu : t ∈ Ioo x 1) : HasDerivAt B (r t) t :=
      he t ⟨hx.1.trans hu.1, hu.2⟩ (hs.symm.trans_lt hu.1).ne'
    have hleft : HasDerivWithinAt B (r x) (Iic x) x := by
      apply hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun t hu => (hl t hu).differentiableAt.differentiableWithinAt)
        hcB.continuousWithinAt (Ioo_mem_nhdsLT hx.1)
      have hh : Tendsto r (𝓝[<] x) (𝓝 (r x)) := tendsto_inf_left hcr
      exact hh.congr' (mem_of_superset (Ioo_mem_nhdsLT hx.1)
        (fun t hu => (hl t hu).deriv.symm))
    have hright : HasDerivWithinAt B (r x) (Ici x) x := by
      apply hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun t hu => (hr t hu).differentiableAt.differentiableWithinAt)
        hcB.continuousWithinAt (Ioo_mem_nhdsGT hx.2)
      have hh : Tendsto r (𝓝[>] x) (𝓝 (r x)) := tendsto_inf_left hcr
      exact hh.congr' (mem_of_superset (Ioo_mem_nhdsGT hx.2)
        (fun t hu => (hr t hu).deriv.symm))
    simpa using hleft.union hright
  · exact he x hx hs

/-- No two solutions with the same initial trace can separate, even when
the speed vanishes there. Compare their squared difference. -/
theorem Solution.unique {C : ℝ → ℝ} (sol : Solution a L d B) (sol' : Solution a L d C)
    (ha : 0 < a) (hL : 0 < L) (hd : 0 < d) (hd0 : 1 - 2 * a ≤ d) (he : B d = C d) :
    EqOn B C (Ico d 1) := by
  let V := fun t => (B t - C t) * (B t - C t)
  have hc : ContinuousOn V (Ico d 1) :=
    (sol.continuous.sub sol'.continuous).mul (sol.continuous.sub sol'.continuous)
  have hv (t : ℝ) (ht : t ∈ Ioo d 1) :
      HasDerivAt V (2 * V t * (1 - t * Real.sqrt t * (B t + C t) / z a t) / speed a t) t := by
    have hg := (sol.ode t ht).sub (sol'.ode t ht)
    rw [← sub_div, flux_sub] at hg
    unfold V
    convert hg.fun_mul hg using 1
    rw [Pi.sub_apply]
    ring
  have hm : AntitoneOn V (Ico d 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico d 1) hc
    · rw [interior_Ico]
      exact fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro t ht
    have ht0 : t ∈ Ioo 0 1 := ⟨hd.trans ht.1, ht.2⟩
    have hC := (N_pos ha hL ht0).trans (sol'.above ha hL hd hd0 ht)
    have hsum : N a L t < B t + C t :=
      (sol.above ha hL hd hd0 ht).trans (lt_add_of_pos_right _ hC)
    have hB := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hsum (mul_pos ht0.1 (Real.sqrt_pos.mpr ht0.1)))
      (z_pos ha ht0.2)
    rw [N_scaled ha ht0] at hB
    have hV : 0 ≤ V t := mul_self_nonneg _
    rw [(hv t ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr ((one_lt_m hL ht0.1).trans hB).le)) (speed_interior hd hd0 ht).le
  intro t ht
  have h := hm (left_mem_Ico.mpr (ht.1.trans_lt ht.2)) ht ht.1
  unfold V at h
  rw [he, sub_self, zero_mul] at h
  nlinarith only [h, sq_nonneg (B t - C t)]

/-- The manuscript's special case at the singular trace. -/
theorem reference_decreases (ha : 0 < a) (ha' : 2 * a < 1) (hL : 0 < L)
    (hc : ContinuousOn B (Ico (1 - 2 * a) 1))
    (ht : B (1 - 2 * a) = N a L (1 - 2 * a))
    (he : ∀ t ∈ Ioo (1 - 2 * a) 1, t ≠ 1 - a →
      HasDerivAt B (flux L t (z a t) (B t) / speed a t) t) :
    (∀ t ∈ Ioo (1 - 2 * a) 1, N a L t < B t ∧ deriv B t < 0) ∧
    StrictAntiOn B (Ico (1 - 2 * a) 1) ∧
    ContinuousOn (deriv B) (Ioo (1 - 2 * a) 1) := by
  have hd := sub_pos.mpr ha'
  have sol := solution_of_branches ha hd le_rfl hc ht.ge he
  exact ⟨fun _ hx => ⟨sol.above ha hL hd le_rfl hx, sol.deriv_neg ha hL hd le_rfl hx⟩,
    sol.strictAnti ha hL hd le_rfl, sol.continuousOn_deriv ha hd le_rfl⟩

/-- All the stated caps produce admissible parameters. -/
theorem cap_range {G : ℝ} (hG : 0 < G) (hG' : G ≤ 2) :
    0 < (G / (1 + G)) ^ 2 ∧ 2 * (G / (1 + G)) ^ 2 < 1 := by
  have hu : 0 < G / (1 + G) := by positivity
  have hv : G / (1 + G) ≤ 2 / 3 :=
    (div_le_iff₀ (by positivity : 0 < 1 + G)).mpr (by linarith)
  exact ⟨sq_pos_of_pos hu, by nlinarith⟩

theorem order_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 < ((ℓ : ℝ) - 1) * ((ℓ : ℝ) + 2) := by
  have hl : 2 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  exact mul_pos (by linarith) (by linarith)

end TidalGravity.Reference

end
