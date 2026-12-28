import TidalGravity.Growing

/-!
The second Schwarzschild mode by reduction of order. In X-coordinates
the normalizing integral is (2ℓ+1) times the integral of D/Wg² from X
to infinity. The substitution v = 1/X gives an ordinary compact integral.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace TidalGravity.Vacuum
noncomputable section

variable {X v : ℝ}

def kernel (n : ℕ) (v : ℝ) :=
  (2*n+5:ℝ) * D v⁻¹ / (v^2 * (grow n).W v⁻¹ ^ 2)
def primitive (n : ℕ) (v : ℝ) := ∫ t in (0:ℝ)..v, kernel n t
def tail (n : ℕ) (X : ℝ) := primitive n X⁻¹

private theorem kernel_pos (n : ℕ) (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < kernel n v := by
  have hh := (one_lt_inv₀ hv.1).mpr hv.2
  have hx := D_pos hh
  have hw := (grow_pos n hh).1
  have h := hv.1
  unfold kernel
  positivity

private theorem kernel_leading (n : ℕ) :
    Tendsto (fun v => kernel n v / ((2*n+5:ℝ)*v^(2*n+4))) (𝓝[>] 0) (𝓝 1) := by
  have h := (factor_limit.div ((grow_leading n).1.pow 2) (by norm_num)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with v hv
  have hw := (grow_pos n ((one_lt_inv₀ hv.1).mpr hv.2)).1
  have hp := hv.1
  simp only [Function.comp_apply,Pi.div_apply,kernel,factor,
    show 2*n+4 = n+n+4 by omega,pow_add, inv_pow]
  field_simp

private theorem kernel_cont (n : ℕ) : ContinuousOn (kernel n) (Ico 0 1) := by
  intro v hv
  obtain ⟨hl,hu⟩ := hv
  rcases hl.eq_or_lt with rfl|hp
  · have hm : Tendsto (fun v : ℝ => (2*n+5:ℝ)*v^(2*n+4)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow
        (2*n+4)).const_mul (2*n+5:ℝ)
      simpa using h
    apply ContinuousWithinAt.mono _ (show Ico (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h := (kernel_leading n).mul hm
    rw [mul_zero] at h
    change Tendsto _ _ (𝓝 (kernel n 0))
    rw [show kernel n 0 = 0 by simp [kernel]]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : 0 < x := hx
    exact div_mul_cancel₀ _ (by positivity)
  have hi := (one_lt_inv₀ hp).mpr hu
  have ci : ContinuousAt (fun x : ℝ => x⁻¹) v := continuousAt_id.inv₀ hp.ne'
  have cg := ((grow_ode n).first v⁻¹ hi).continuousAt.comp ci
  have ck := (D_rate v⁻¹).continuousAt.comp ci
  have hw := (grow_pos n hi).1
  exact ((continuousAt_const.mul ck).div ((continuousAt_id.pow 2).mul (cg.pow 2))
    (mul_pos (pow_pos hp _) (pow_pos hw _)).ne').continuousWithinAt

theorem on_segment (n : ℕ) (hv : v ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (kernel n) (Icc 0 v) :=
  (kernel_cont n).mono fun _ ht => ⟨ht.1,ht.2.trans_lt hv.2⟩

private theorem primitive_rate (n : ℕ) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive n) (kernel n v) v := by
  have c := (kernel_cont n).mono (Ioo_subset_Ico_self (a := 0) (b := 1))
  apply intervalIntegral.integral_hasDerivAt_right
    (hmeas := ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo c v hv)
    (hb := c.continuousAt (isOpen_Ioo.mem_nhds hv))
  exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hv.1.le]; exact on_segment n hv)

theorem tail_pos (n : ℕ) (hx : 1 < X) : 0 < tail n X := by
  have hv : X⁻¹ ∈ Ioo (0:ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans hx),inv_lt_one_of_one_lt₀ hx⟩
  exact intervalIntegral.integral_pos hv.1 (on_segment n hv)
    (fun _ ht => (kernel_pos n ⟨ht.1,ht.2.trans_lt hv.2⟩).le)
    ⟨_,right_mem_Icc.mpr hv.1.le,kernel_pos n hv⟩

theorem tail_rate (n : ℕ) (hx : 1 < X) :
    HasDerivAt (tail n) (-((2*n+5:ℝ) * D X)/(grow n).W X ^ 2) X := by
  have xp := zero_lt_one.trans hx
  have hv : X⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨inv_pos.mpr xp,inv_lt_one_of_one_lt₀ hx⟩
  have hw := (grow_pos n hx).1
  apply ((primitive_rate n hv).comp X ((hasDerivAt_id' X).fun_inv xp.ne')).congr_deriv
  simp only [kernel,inv_inv]
  field_simp

/-- The factor 2ℓ+1 in the integral is forced by the unit leading term. -/
theorem tail_leading (n : ℕ) :
    Tendsto (fun X => tail n X * X^(2*n+5)) atTop (𝓝 1) := by
  have h0 : Tendsto (primitive n) (𝓝[>] 0) (𝓝 0) := by
    have hi : IntervalIntegrable (kernel n) volume (min 0 0) (max 0 (1/2)) := by
      apply ContinuousOn.intervalIntegrable
      norm_num
      exact on_segment n (by norm_num)
    have c := intervalIntegral.continuousWithinAt_primitive
      (b₀ := 0) (measure_singleton (μ := volume) 0) hi
    have t := (c.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).tendsto
    rw [intervalIntegral.integral_same] at t
    exact t
  have hp : Tendsto (fun v : ℝ => v^(2*n+5)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow (2*n+5))
  have hr : Tendsto (fun v => primitive n v / v^(2*n+5)) (𝓝[>] 0) (𝓝 1) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0:ℝ)<1)
      (fun _ hv => primitive_rate n hv) ?_ ?_ h0 hp (kernel_leading n)
    · intro v _
      convert! hasDerivAt_pow (2*n+5) v using 1
      push_cast
      rfl
    · intro v hv
      have := hv.1
      positivity
  simpa only [Function.comp_def,tail,inv_pow,div_inv_eq_mul] using
    hr.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

def decay (n : ℕ) : Mode where
  W X := (grow n).W X * tail n X
  V X := (grow n).V X * tail n X - (2*n+5:ℝ) * D X / (grow n).W X

theorem decay_ode (n : ℕ) : Solves (decay n) n := by
  constructor
  · intro X hX
    have := (grow_pos n hX).1
    apply (((grow_ode n).first X hX).fun_mul (tail_rate n hX)).congr_deriv
    simp only [decay]
    field_simp
    ring
  · intro X hX
    have := D_pos hX
    have hw := (grow_pos n hX).1
    apply ((((grow_ode n).second X hX).fun_mul (tail_rate n hX)).fun_sub
      (((D_rate X).const_mul (2*n+5:ℝ)).fun_div ((grow_ode n).first X hX) hw.ne')).congr_deriv
    simp only [decay]
    field_simp
    ring

theorem decay_pos (n : ℕ) (hx : 1 < X) : 0 < (decay n).W X :=
  mul_pos (grow_pos n hx).1 (tail_pos n hx)

theorem decay_leading (n : ℕ) :
    Tendsto (fun X => (decay n).W X * X^(n+1)) atTop (𝓝 1) := by
  have h := (grow_leading n).1.mul (tail_leading n)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp only [decay, show 2*n+5 = n+n+5 by omega, pow_add]
  field_simp

theorem decay_neg (n : ℕ) (hx : 1 < X) : (decay n).V X < 0 := by
  let f := fun t => (decay n).V t / D t
  have inc : ∀ t ∈ Ioi (1:ℝ), HasDerivAt f (index n*(decay n).W t/D t^2) t := by
    intro t ht
    have hd := D_pos ht
    apply (((decay_ode n).second t ht).fun_div (D_rate t) hd.ne').congr_deriv
    field_simp
    ring
  have incOrder : StrictMonoOn f (Ioi 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t ht => (inc t ht).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro t ht
    rw [(inc t ht).deriv]
    have := decay_pos n ht
    have := D_pos ht
    unfold index
    positivity
  have lim : Tendsto (decay n).W atTop (𝓝 0) := by
    have h := (decay_leading n).mul
      ((tendsto_pow_atTop (by omega : n+1 ≠ 0) (α := ℝ)).inv_tendsto_atTop)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Pi.inv_apply]
    field_simp
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop X).and
    (lim.eventually (gt_mem_nhds (decay_pos n hx)))).exists
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (decay n).W (decay n).V hb
    (fun s hs => ((decay_ode n).first s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (decay_ode n).first s (hx.trans hs.1))
  have hn : (decay n).V t < 0 := eq.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hb') (sub_pos.mpr hb))
  exact neg_of_div_neg_left ((incOrder hx (hx.trans ht.1) ht.1).trans
    (div_neg_of_neg_of_pos hn (D_pos (hx.trans ht.1)))) (D_pos hx).le

end
end TidalGravity.Vacuum
