import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clocks and the radial metric

The clock coordinate is log r. The metric comparison instead uses log (r ζ).
Absolute continuity is required only on closed annuli away from the centre.
All almost-everywhere statements use Lebesgue measure in the stated coordinate.
-/

open Filter MeasureTheory Set

namespace TidalGravity.Field

/-- Fundamental theorem of calculus with an almost-everywhere upper slope bound. -/
theorem increment_le {F : ℝ → ℝ} {a b G : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval F a b)
    (hder : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv F t ≤ G) :
    F b - F a ≤ G * (b - a) := by
  have cmp : deriv F ≤ᵐ[volume.restrict (Icc a b)] (fun _ => G) :=
    (ae_restrict_iff' measurableSet_Icc).mpr hder
  have h := intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv
    intervalIntegrable_const cmp
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

/-- On the whole log-radius half-line, a cap is equivalent to all secant inequalities.
The countable exhaustion in the reverse implication avoids any assumption at the centre. -/
theorem log_cap_iff {F : ℝ → ℝ} {T G : ℝ}
    (hac : ∀ a b : ℝ, a < b → b ≤ T → AbsolutelyContinuousOnInterval F a b) :
    (∀ᵐ t : ℝ, t ≤ T → deriv F t ≤ G) ↔
      ∀ a b : ℝ, a < b → b ≤ T → F b - F a ≤ G * (b - a) := by
  constructor
  · intro h a b hab hb
    apply increment_le hab.le (hac a b hab hb)
    filter_upwards [h] with t ht ht'
    exact ht (ht'.2.trans hb)
  intro h
  have anti : AntitoneOn (fun t => F t - G * t) (Iic T) := by
    intro x _ y hy hxy
    rcases hxy.eq_or_lt with rfl | lt
    · exact le_rfl
    · dsimp
      linarith [h x y lt hy]
  have hd : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ uIcc (T - (n + 1 : ℝ)) T →
      DifferentiableAt ℝ F t := by
    apply ae_all_iff.mpr
    intro n
    exact (hac _ _ (sub_lt_self T (by positivity)) le_rfl).ae_differentiableAt
  have outside : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff]
  filter_upwards [hd, outside] with t ht hne hT
  obtain ⟨n, hn⟩ := exists_nat_gt (T - t)
  have hm : t ∈ uIcc (T - (n + 1 : ℝ)) T := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, hT⟩
  have d := (ht n hm).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul G)
  have sign := anti.derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds (lt_of_le_of_ne hT hne)), d.deriv,
    mul_one] at sign
  exact sub_nonpos.mp sign

/-- The log clock as a function of log radius. -/
noncomputable def logClock (ζ : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (ζ (Real.exp t))

/-- The all-pairs lapse envelope on positive radii, including the surface. -/
def ClockEnvelope (ζ : ℝ → ℝ) (R G : ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → r < s → s ≤ R → (r / s) ^ G ≤ ζ r / ζ s

private theorem ratio_iff {a b c d G : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (a / b) ^ G ≤ c / d ↔
      Real.log d - Real.log c ≤ G * (Real.log b - Real.log a) := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos ha hb) G) (div_pos hc hd),
    Real.log_rpow (div_pos ha hb), Real.log_div ha.ne' hb.ne', Real.log_div hc.ne' hd.ne']
  constructor <;> intro h <;> linarith

/-- The derivative is taken with respect to log radius. -/
theorem clock_cap_iff {ζ : ℝ → ℝ} {R G : ℝ} (hR : 0 < R)
    (hζ : ∀ r : ℝ, 0 < r → r ≤ R → 0 < ζ r)
    (hac : ∀ a b : ℝ, a < b → b ≤ Real.log R →
      AbsolutelyContinuousOnInterval (logClock ζ) a b) :
    (∀ᵐ t : ℝ, t ≤ Real.log R → deriv (logClock ζ) t ≤ G) ↔ ClockEnvelope ζ R G := by
  rw [log_cap_iff hac]
  constructor
  · intro h r s hr hrs hs
    have hs' := hr.trans hrs
    apply (ratio_iff hr hs' (hζ r hr (hrs.le.trans hs)) (hζ s hs' hs)).mpr
    simpa only [logClock, Real.exp_log hr, Real.exp_log hs'] using
      h _ _ (Real.log_lt_log hr hrs) (Real.log_le_log hs' hs)
  intro h a b hab hb
  have hrs := Real.exp_lt_exp.mpr hab
  have hs : Real.exp b ≤ R := by
    simpa only [Real.exp_log hR] using Real.exp_le_exp.mpr hb
  have hr := Real.exp_pos a
  have hs' := Real.exp_pos b
  have pair := (ratio_iff hr hs' (hζ _ hr (hrs.le.trans hs)) (hζ _ hs' hs)).mp
    (h _ _ hr hrs hs)
  simpa only [logClock, Real.log_exp] using pair

/-- At unit cap the optical radius is nondecreasing. Equality is permitted. -/
theorem optical_monotone {ζ : ℝ → ℝ} {R : ℝ}
    (hζ : ∀ r : ℝ, 0 < r → r ≤ R → 0 < ζ r)
    (henv : ClockEnvelope ζ R 1) :
    MonotoneOn (fun r => r / ζ r) (Ioc 0 R) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h := henv r s hr.1 hlt hs.2
  rw [Real.rpow_one, div_le_div_iff₀ hs.1 (hζ s hs.1 hs.2)] at h
  exact (div_le_div_iff₀ (hζ r hr.1 hr.2) (hζ s hs.1 hs.2)).mpr (by rwa [mul_comm s])

/-- Exponentiation preserves absolute continuity here because the image is bounded. -/
private theorem exp_ac {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have smooth : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨K, hK⟩ := smooth.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have maps : MapsTo f (uIcc a b) (Icc (-C) C) := by
    intro x hx
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using hC x hx
  exact hK.comp_absolutelyContinuousOnInterval maps hf

/-- An absolutely continuous scalar subsolution times its integrating factor decreases.
The coefficient need only be integrable and may have either sign. -/
theorem weighted_antitone {u A : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hA : IntervalIntegrable A volume a b)
    (hineq : ∀ᵐ t : ℝ, t ∈ uIcc a b → deriv u t ≤ A t * u t) :
    AntitoneOn (fun t => Real.exp (-(∫ s in a..t, A s)) * u t) (uIcc a b) := by
  let W := fun t => Real.exp (-(∫ s in a..t, A s)) * u t
  have hac : AbsolutelyContinuousOnInterval W a b :=
    (exp_ac (hA.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc).neg).fun_mul hu
  have sign : ∀ᵐ t : ℝ, t ∈ uIcc a b → deriv W t ≤ 0 := by
    filter_upwards [hu.ae_differentiableAt, hA.ae_hasDerivAt_integral, hineq]
      with t du dA le ht
    have d := (dA ht a left_mem_uIcc).fun_neg.exp.fun_mul (du ht).hasDerivAt
    unfold W
    rw [d.deriv]
    linarith only [mul_le_mul_of_nonneg_left (le ht)
      (Real.exp_pos (-(∫ s in a..t, A s))).le]
  intro x hx y hy hxy
  have sub := uIcc_subset_uIcc hx hy
  have bound : ∀ᵐ t : ℝ, t ∈ Icc x y → deriv W t ≤ 0 := by
    rw [uIcc_of_le hxy] at sub
    filter_upwards [sign] with t hs ht
    exact hs (sub ht)
  have := increment_le hxy (hac.mono sub) bound
  rw [zero_mul] at this
  exact sub_nonpos.mp this

/-- Backwards propagation of a strict terminal sign, including both endpoints. -/
theorem terminal_positive {u A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval u a b) (hA : IntervalIntegrable A volume a b)
    (hineq : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv u t ≤ A t * u t)
    (hb : 0 < u b) : ∀ t ∈ Icc a b, 0 < u t := by
  rw [← uIcc_of_le hab] at hineq
  have anti := weighted_antitone hu hA hineq
  rw [uIcc_of_le hab] at anti
  intro t ht
  have h := anti ht (right_mem_Icc.mpr hab) ht.2
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hb) h)
    (Real.exp_pos _).le

/-- The metric stays strictly above the barrier throughout the annulus. -/
theorem metric_range {h : ℝ → ℝ} {a b h₀ : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval h a b)
    (hineq : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv h t ≤ 2 * h t * (h t - h₀))
    (hb : h₀ < h b) : ∀ t ∈ Icc a b, h₀ < h t := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => h₀) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hA : IntervalIntegrable (fun t => 2 * h t) volume a b :=
    (hac.const_mul 2).continuousOn.intervalIntegrable
  have d : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv (fun s => h s - h₀) t ≤ 2 * h t * (h t - h₀) := by
    filter_upwards [hac.ae_differentiableAt, hineq] with t hd hi ht
    rw [uIcc_of_le hab] at hd
    rw [((hd ht).hasDerivAt.sub_const h₀).deriv]
    exact hi ht
  intro t ht
  exact sub_pos.mp (terminal_positive hab (hac.fun_sub hc) hA d (sub_pos.mpr hb) t ht)

/-- Where the lapse is differentiable, the log clock measures r ζ′ / ζ. -/
theorem logClock_deriv {ζ : ℝ → ℝ} {t : ℝ} (hζ : 0 < ζ (Real.exp t))
    (hd : DifferentiableAt ℝ ζ (Real.exp t)) :
    deriv (logClock ζ) t = Real.exp t * deriv ζ (Real.exp t) / ζ (Real.exp t) := by
  rw [mul_comm]
  exact ((hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).log hζ.ne').deriv

/-- Squared logarithmic lapse slope in the radial coordinate ρ = r ζ. -/
noncomputable def slopeSq (g : ℝ) : ℝ := (g / (1 + g)) ^ 2

theorem slopeSq_mono {g G : ℝ} (hg : 0 ≤ g) (hcap : g ≤ G) :
    slopeSq g ≤ slopeSq G := by
  have hG := hg.trans hcap
  apply pow_le_pow_left₀ (div_nonneg hg (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- In particular the barrier is positive even at the upper cap G = 2. -/
theorem barrier_range {G : ℝ} (hG : 0 < G) (htop : G ≤ 2) :
    0 < 1 - 2 * slopeSq G ∧ 1 - 2 * slopeSq G < 1 - slopeSq G := by
  have upper := slopeSq_mono hG.le htop
  have value : slopeSq 2 = 4/9 := by norm_num [slopeSq]
  have pos : 0 < slopeSq G := sq_pos_of_pos (by positivity)
  constructor <;> linarith

/-- The radial metric formula h = 1 / [f (1+g)²] also equals f / (1-u+P)². -/
theorem metric_formula {u P g : ℝ} (hf : 0 < 1 - 2 * u) (hg : 0 ≤ g)
    (hfield : g * (1 - 2 * u) = u + P) :
    (1 - 2 * u) / (1 - u + P)^2 = 1 / ((1 - 2 * u) * (1 + g)^2) := by
  have eq : 1 - u + P = (1 - 2 * u) * (1 + g) := by linarith
  rw [eq]
  field_simp

/-- The pressure term in the upper admissible control x ≤ 1-h. -/
theorem pressure_identity {u P g h : ℝ} (hf : 0 < 1 - 2 * u) (hg : 0 ≤ g)
    (hfield : g * (1 - 2 * u) = u + P)
    (hmetric : h = 1 / ((1 - 2 * u) * (1 + g)^2)) :
    1 - h - slopeSq g = 2 * P * h := by
  rw [hmetric, slopeSq]
  field_simp
  linarith

/-- With h differentiated in log ρ, the surface equality and field cap imply
the full metric range, including the upper control bound. -/
theorem metric_range_of_cap {h g P : ℝ → ℝ} {a b G : ℝ}
    (hab : a ≤ b) (hG : 0 < G) (htop : G ≤ 2)
    (hac : AbsolutelyContinuousOnInterval h a b)
    (hh : ∀ t ∈ Icc a b, 0 < h t)
    (hc : ∀ t ∈ Icc a b, 0 ≤ g t ∧ g t ≤ G)
    (hp : ∀ t ∈ Icc a b, 0 ≤ P t) (hs : P b = 0)
    (hid : ∀ t ∈ Icc a b, 1 - h t - slopeSq (g t) = 2 * P t * h t)
    (hflow : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv h t = 2 * h t * (h t + 2 * slopeSq (g t) - 1)) :
    1 - slopeSq G ≤ h b ∧ 0 < 1 - 2 * slopeSq G ∧
    ∀ t ∈ Icc a b, 1 - 2 * slopeSq G < h t ∧
      slopeSq (g t) ≤ min (slopeSq G) (1 - h t) := by
  have hx : ∀ t ∈ Icc a b, slopeSq (g t) ≤ slopeSq G :=
    fun t ht => slopeSq_mono (hc t ht).1 (hc t ht).2
  have hs' : 1 - slopeSq G ≤ h b := by
    have H := hid b (right_mem_Icc.mpr hab)
    rw [hs] at H
    linarith [hx b (right_mem_Icc.mpr hab)]
  have hd : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv h t ≤ 2 * h t * (h t - (1 - 2 * slopeSq G)) := by
    filter_upwards [hflow] with t he ht
    rw [he ht]
    exact mul_le_mul_of_nonneg_left (by linarith [hx t ht])
      (mul_nonneg (by norm_num) (hh t ht).le)
  obtain ⟨hl, hr⟩ := barrier_range hG htop
  refine ⟨hs', hl, fun t ht => ⟨metric_range hab hac hd (hr.trans_le hs') t ht,
    le_min (hx t ht) ?_⟩⟩
  have hprod := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hp t ht)) (hh t ht).le
  linarith [hid t ht]

/-- The radial metric in terms of u = m / r and P = 4πr²p. -/
noncomputable def radialMetric (u P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - 2 * u t) / (1 - u t + P t)^2

/-- Cancellation of the density E in the mass and pressure equations in log ρ. -/
theorem metric_flow {u P : ℝ → ℝ} {t g E : ℝ}
    (hf : 0 < 1 - 2 * u t) (hg : 0 ≤ g)
    (hfield : g * (1 - 2 * u t) = u t + P t)
    (hu : HasDerivAt u ((E - u t) / (1 + g)) t)
    (hp : HasDerivAt P ((2 * P t - (E + P t) * g) / (1 + g)) t) :
    deriv (radialMetric u P) t =
      2 * radialMetric u P t * (radialMetric u P t + 2 * slopeSq g - 1) := by
  have eq : 1 - u t + P t = (1 - 2 * u t) * (1 + g) := by linarith
  have hden : (1 - u t + P t)^2 ≠ 0 := by rw [eq]; positivity
  have d := ((hu.const_mul 2).const_sub 1).fun_div
    (((hu.const_sub 1).fun_add hp).fun_pow 2) hden
  unfold radialMetric slopeSq
  rw [d.deriv]
  norm_num
  rw [eq, show P t = g * (1 - 2 * u t) - u t by linarith]
  field_simp
  ring

/-- Absolute continuity of the transformed metric follows from the mass and pressure
on an annulus with no horizon. -/
theorem radialMetric_ac {u P : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hp : AbsolutelyContinuousOnInterval P a b)
    (hf : ∀ t ∈ uIcc a b, 0 < 1 - 2 * u t) (hP : ∀ t ∈ uIcc a b, 0 ≤ P t) :
    AbsolutelyContinuousOnInterval (radialMetric u P) a b := by
  have one : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have den := (one.fun_sub hu).fun_add hp
  obtain ⟨C, hC⟩ := den.exists_bound
  have smooth : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (Icc (1/2) C) := by
    apply contDiffOn_id.inv
    intro x hx
    exact ne_of_gt (show 0 < x by linarith [hx.1])
  obtain ⟨K, hK⟩ := smooth.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have maps : MapsTo (fun t => 1 - u t + P t) (uIcc a b) (Icc (1/2) C) := by
    intro t ht
    refine ⟨by linarith [hf t ht, hP t ht], ?_⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC t ht)
  have invden := hK.comp_absolutelyContinuousOnInterval maps den
  unfold radialMetric
  simp only [div_eq_mul_inv, ← inv_pow]
  simpa only [pow_two, Function.comp_apply] using
    (one.fun_sub (hu.const_mul 2)).fun_mul (invden.fun_mul invden)

/-- Metric range directly from the mass and pressure rates in log ρ. No derivative of the
density or global differentiability at an interface is required. -/
theorem metric_range_of_tov {u P g E : ℝ → ℝ} {a b G : ℝ}
    (hab : a ≤ b) (hG : 0 < G) (htop : G ≤ 2)
    (hu : AbsolutelyContinuousOnInterval u a b) (hp : AbsolutelyContinuousOnInterval P a b)
    (hf : ∀ t ∈ Icc a b, 0 < 1 - 2 * u t)
    (hP : ∀ t ∈ Icc a b, 0 ≤ P t) (hs : P b = 0)
    (hc : ∀ t ∈ Icc a b, 0 < g t ∧ g t ≤ G)
    (hfield : ∀ t ∈ Icc a b, g t * (1 - 2 * u t) = u t + P t)
    (hflow : ∀ᵐ t : ℝ, t ∈ Icc a b →
      HasDerivAt u ((E t - u t) / (1 + g t)) t ∧
      HasDerivAt P ((2 * P t - (E t + P t) * g t) / (1 + g t)) t) :
    1 - slopeSq G ≤ radialMetric u P b ∧ 0 < 1 - 2 * slopeSq G ∧
      ∀ t ∈ Icc a b, 1 - 2 * slopeSq G < radialMetric u P t ∧
        0 < slopeSq (g t) ∧ slopeSq (g t) ≤ min (slopeSq G) (1 - radialMetric u P t) := by
  have hac := radialMetric_ac hu hp (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
  have eq : ∀ t ∈ Icc a b, radialMetric u P t = 1 / ((1 - 2 * u t) * (1 + g t)^2) :=
    fun t ht => metric_formula (hf t ht) (hc t ht).1.le (hfield t ht)
  have hh : ∀ t ∈ Icc a b, 0 < radialMetric u P t := by
    intro t ht
    rw [eq t ht]
    have := hf t ht
    have := (hc t ht).1
    positivity
  have bound := metric_range_of_cap hab hG htop hac hh
    (fun t ht => ⟨(hc t ht).1.le, (hc t ht).2⟩) hP hs
    (fun t ht => pressure_identity (hf t ht) (hc t ht).1.le (hfield t ht) (eq t ht))
    (by
      filter_upwards [hflow] with t H ht
      exact metric_flow (hf t ht) (hc t ht).1.le (hfield t ht) (H ht).1 (H ht).2)
  refine ⟨bound.1, bound.2.1, fun t ht =>
    ⟨(bound.2.2 t ht).1, ?_, (bound.2.2 t ht).2⟩⟩
  have := (hc t ht).1
  unfold slopeSq
  positivity

end TidalGravity.Field
