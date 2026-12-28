import TidalGravity.Exterior
import Mathlib.Analysis.Calculus.LHopital

/-!
Schwarzschild vacuum in X = r/M − 1. Working with W = (X²−1) H
turns the Legendre equation into (X²−1) W'' = 2 X W' + L W.
The polynomial branch follows by raising the order, starting at ℓ = 2.
Throughout these vacuum modules n = ℓ − 2.
-/

open Filter Set
open scoped Topology
namespace TidalGravity.Vacuum
noncomputable section

def index (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+4)
def D (X : ℝ) : ℝ := X^2 - 1
theorem D_pos {X : ℝ} (h : 1 < X) : 0 < D X := by unfold D; nlinarith
theorem D_rate (X : ℝ) : HasDerivAt D (2*X) X := by
  apply ((hasDerivAt_pow 2 X).sub_const 1).congr_deriv
  norm_num

structure Mode where
  W : ℝ → ℝ
  V : ℝ → ℝ

structure Solves (b : Mode) (n : ℕ) : Prop where
  first : ∀ X, 1 < X → HasDerivAt b.W (b.V X) X
  second : ∀ X, 1 < X → HasDerivAt b.V ((2*X*b.V X + index n*b.W X)/D X) X

def raiseOrder (n : ℕ) (b : Mode) : Mode where
  W X := (D X*b.V X + (n+1:ℝ)*X*b.W X)/(2*n+5)
  V X := (n+5:ℝ)*(X*b.V X + (n+1:ℝ)*b.W X)/(2*n+5)

def grow : ℕ → Mode
  | 0 => ⟨fun X => (D X)^2, fun X => 4*X*D X⟩
  | n+1 => raiseOrder n (grow n)

theorem grow_ode (n : ℕ) : Solves (grow n) n := by
  induction n with
  | zero =>
    constructor
    · intro X _
      apply ((D_rate X).fun_pow 2).congr_deriv
      simp only [grow]
      ring
    · intro X hX
      have := D_pos hX
      apply (((hasDerivAt_id' X).const_mul 4).fun_mul (D_rate X)).congr_deriv
      simp only [grow,index,Nat.cast_zero]
      field_simp
      ring
  | succ n ih =>
    constructor
    · intro X hX
      have := D_pos hX
      apply ((((D_rate X).fun_mul (ih.second X hX)).fun_add
        (((hasDerivAt_id' X).const_mul (n+1:ℝ)).fun_mul (ih.first X hX))).div_const
        (2*n+5:ℝ)).congr_deriv
      simp only [grow,raiseOrder,index]
      field_simp
      ring
    · intro X hX
      have := D_pos hX
      apply (((((hasDerivAt_id' X).fun_mul (ih.second X hX)).fun_add
        ((ih.first X hX).const_mul (n+1:ℝ))).const_mul (n+5:ℝ)).div_const
        (2*n+5:ℝ)).congr_deriv
      simp only [grow,raiseOrder,index,Nat.cast_succ]
      field_simp
      ring

theorem grow_pos (n : ℕ) {X : ℝ} (hX : 1 < X) :
    0 < (grow n).W X ∧ 0 < (grow n).V X := by
  have hx := zero_lt_one.trans hX
  have hd := D_pos hX
  induction n with
  | zero => simp only [grow]; constructor <;> positivity
  | succ n ih =>
    obtain ⟨hw,hv⟩ := ih
    simp only [grow,raiseOrder]
    constructor <;> positivity

def factor (X : ℝ) := D X / X^2

theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_sub 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  unfold factor D
  field_simp

/-- Unit normalization at infinity, including the derivative. -/
theorem grow_leading (n : ℕ) :
    Tendsto (fun X => (grow n).W X / X^(n+4)) atTop (𝓝 1) ∧
    Tendsto (fun X => (grow n).V X / X^(n+3)) atTop (𝓝 ((n:ℝ)+4)) := by
  induction n with
  | zero =>
    constructor
    · have h := factor_limit.pow 2
      rw [one_pow] at h
      exact h.congr' (Eventually.of_forall fun X => by simp [factor,div_pow, grow,← pow_mul])
    · have h := factor_limit.const_mul 4
      norm_num at h ⊢
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
      simp only [grow,factor]
      field_simp
  | succ n ih =>
    obtain ⟨hw,hv⟩ := ih
    have d : 0 < (2*n+5:ℝ) := by positivity
    constructor
    · have h := ((factor_limit.mul hv).add (hw.const_mul (n+1:ℝ))).div_const (2*n+5:ℝ)
      rw [show (1*((n:ℝ)+4)+((n:ℝ)+1)*1)/(2*n+5) = 1 by field_simp; ring] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
      simp only [grow,raiseOrder,factor,pow_succ]
      field_simp
    · have h := ((hv.add (hw.const_mul (n+1:ℝ))).const_mul (n+5:ℝ)).div_const (2*n+5:ℝ)
      rw [show ((n:ℝ)+5)*(n+4+(n+1)*1)/(2*n+5) = ((n+1:ℕ):ℝ)+4 by
          push_cast; field_simp; ring] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
      simp only [grow,raiseOrder,pow_succ]
      field_simp

/-- All orders have the same log-slope at the horizon. -/
def horizonRatio (n : ℕ) (X : ℝ) := D X * (grow n).V X / (X * (grow n).W X)

theorem horizon_limit (n : ℕ) : Tendsto (horizonRatio n) (𝓝[>] 1) (𝓝 4) := by
  have above : ∀ᶠ X : ℝ in 𝓝[>] 1, 1 < X := self_mem_nhdsWithin
  induction n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [above] with X hX
    have := D_pos hX
    have := zero_lt_one.trans hX
    simp only [horizonRatio,grow]
    field_simp
  | succ n ih =>
    have fd : Tendsto factor (𝓝[>] 1) (𝓝 0) := by
      have hf : ContinuousAt factor 1 :=
        (D_rate 1).continuousAt.div (continuousAt_id.pow 2) (by simp)
      simpa [factor,D] using hf.continuousWithinAt (s := Ioi 1) |>.tendsto
    have d : 0 < (4+((n:ℝ)+1)) := by positivity
    have h := (((ih.add (fd.const_mul (n+1:ℝ))).const_mul (n+5:ℝ)).div
      (ih.add_const (n+1:ℝ)) d.ne')
    rw [show ((n:ℝ)+5)*(4+(n+1)*0)/(4+(n+1)) = 4 by field_simp; ring] at h
    apply h.congr'
    filter_upwards [above] with X hX
    obtain ⟨hw,hv⟩ := grow_pos n hX
    have dx := D_pos hX
    have x := zero_lt_one.trans hX
    have d' : 0 < D X * (grow n).V X + (n+1:ℝ)*X*(grow n).W X := by positivity
    simp only [Pi.div_apply,horizonRatio,factor,grow,raiseOrder]
    field_simp

end
end TidalGravity.Vacuum
