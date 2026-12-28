import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar integrating factor on a compact interval

On each compact annulus the gap is absolutely continuous, the
coefficient is integrable, and the differential inequality need hold only
almost everywhere. The proof never starts integration at the singular endpoint.
-/

open Filter Set Topology MeasureTheory

namespace TidalGravity.Propagation

theorem exp_ac {F : ℝ → ℝ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (Real.exp ∘ F) a b := by
  obtain ⟨C, hC⟩ := hF.exists_bound
  have maps : MapsTo F (uIcc a b) (Icc (-C) C) := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hC x hx
  have he : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨_, hl⟩ := he.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hl.comp_absolutelyContinuousOnInterval maps hF

/-- An absolutely continuous gap with an integrable lower linear rate
keeps a strictly positive initial value. No sign restriction on the rate
and no strict inequality in the forcing are required. -/
theorem positive_of_ae_rate {f k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hk : IntervalIntegrable k volume a b)
    (rate : ∀ᵐ x, x ∈ Icc a b → k x * f x ≤ deriv f x)
    (ha : 0 < f a) : 0 < f b := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, k t
  let w := Real.exp ∘ (-F)
  have hleft : a ∈ uIcc a b := left_mem_uIcc
  have hF : AbsolutelyContinuousOnInterval F a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral hleft
  have hac : AbsolutelyContinuousOnInterval (w * f) a b := (exp_ac hF.neg).mul hf
  have hder : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv (w * f) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [rate, hk.ae_hasDerivAt_integral, hf.ae_differentiableAt]
      with x hr hFi hfi hx
    have hu : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hFx : HasDerivAt F (k x) x := hFi hu a hleft
    have hw : HasDerivAt w (w x * (-k x)) x := hFx.neg.exp
    change 0 ≤ deriv (w * f) x
    rw [(hw.mul (hfi hu).hasDerivAt).deriv]
    have hpos : 0 < w x := Real.exp_pos _
    linarith only [mul_le_mul_of_nonneg_left (hr hx) hpos.le]
  have hn := intervalIntegral.integral_nonneg_of_ae_restrict hab hder
  rw [hac.integral_deriv_eq_sub, sub_nonneg, Pi.mul_apply, Pi.mul_apply] at hn
  have hpos := lt_of_lt_of_le (mul_pos (show 0 < w a from Real.exp_pos _) ha) hn
  exact pos_of_mul_pos_right hpos (Real.exp_pos _).le


end TidalGravity.Propagation
