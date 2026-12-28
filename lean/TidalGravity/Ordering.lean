import TidalGravity.Reference

/-!
Comparison in the reference coordinate h. Only the comparison curves
use h as a clock. The stellar metric coefficient is allowed to turn.
-/

open Set
namespace TidalGravity.Reference
noncomputable section

/-- A reference has the *exact* trace at the singular endpoint. -/
structure Branch (a L : ℝ) (B : ℝ → ℝ) : Prop
    extends Solution a L (1 - 2*a) B where
  start : B (1 - 2*a) = N a L (1 - 2*a)

variable {a b d h L : ℝ} {B C : ℝ → ℝ}

theorem Branch.pos (s : Branch a L B) (ha : 0 < a) (ha' : 2*a < 1)
    (hL : 0 < L) (hx : h ∈ Ioo (1 - 2*a) 1) : 0 < B h :=
  (N_pos ha hL ⟨(sub_pos.mpr ha').trans hx.1, hx.2⟩).trans
    (s.above ha hL (sub_pos.mpr ha') le_rfl hx)

/-- Both right sides grow with the cap. A falling solution at the
larger value therefore dominates the rate at the smaller one. -/
theorem rate_order (ha : 0 < a) (ha' : 2*a < 1) (hab : a ≤ b) (hL : 0 < L)
    (hh : h ∈ Ioo (1 - 2*a) 1) (u : ℝ) (hn : flux L h (z b h) u < 0) :
    flux L h (z a h) u / speed a h ≤ flux L h (z b h) u / speed b h := by
  have hp := (sub_pos.mpr ha').trans hh.1
  have hz : z a h ≤ z b h := min_le_min_right _ hab
  have hf : flux L h (z a h) u ≤ flux L h (z b h) u := by
    unfold flux
    exact sub_le_sub (add_le_add_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hL.le) (by positivity)) _)
      (div_le_div_of_nonneg_left (by positivity) (z_pos ha hh.2) hz)
  have hs : speed a h ≤ speed b h := by
    unfold speed
    gcongr
  have hsa := speed_pos hp hh
  rw [div_le_div_iff₀ hsa (hsa.trans_le hs)]
  exact (mul_le_mul_of_nonneg_right hf (hsa.trans_le hs).le).trans
    (mul_le_mul_of_nonpos_left hs hn.le)

/-- Compare two different caps. The larger one may also be the
Schwarzschild growing solution, started just outside the horizon. -/
theorem Branch.compare (s : Branch a L B) (r : Solution b L d C)
    (ha : 0 < a) (ha' : 2*a < 1) (hab : a < b) (hL : 0 < L)
    (hd : 0 < d) (hd' : 1 - 2*b ≤ d) (hdx : d < 1 - 2*a)
    (hx : h ∈ Ioo (1 - 2*a) 1) : B h < C h := by
  let c := 1 - 2*a
  have hc : 0 < c := sub_pos.mpr ha'
  have hc1 : c < 1 := by unfold c; linarith
  have hb := ha.trans hab
  have ini : B c < C c := by
    have hz : z a c < z b c := by
      have hh : a < 1-c := by unfold c; linarith
      exact (min_le_left _ _).trans_lt (lt_min hab hh)
    rw [show B c = N a L c from s.start]
    refine lt_trans ?_ (r.above hb hL hd hd' ⟨hdx,hc1⟩)
    have hm : 0 < m L c := lt_trans zero_lt_one (one_lt_m hL hc)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hz hm) (by positivity)
  let k := fun t => (t * √t * (C t + B t) / z a t - 1) / speed a t
  have hBA := s.continuous.mono (show Ioo c 1 ⊆ Ico c 1 from Ioo_subset_Ico_self)
  have hCA := r.continuous.mono
    (show Ioo c 1 ⊆ Ico d 1 from fun _ ht => ⟨(hdx.trans ht.1).le, ht.2⟩)
  have hk : ContinuousOn k (Ioo c 1) := by
    have num := (continuous_id.mul Real.continuous_sqrt).continuousOn.mul (hCA.add hBA)
    have f := num.div (continuous_z a).continuousOn (fun _ ht => (z_pos ha ht.2).ne')
    exact (f.sub continuousOn_const).div (continuous_speed a).continuousOn
      (fun _ ht => (speed_pos (hc.trans ht.1) ht).ne')
  have da (t : ℝ) (ht : t ∈ Ioo c h) := s.ode t ⟨ht.1, ht.2.trans hx.2⟩
  have db (t : ℝ) (ht : t ∈ Ioo c h) := r.ode t ⟨hdx.trans ht.1, ht.2.trans hx.2⟩
  apply sub_pos.mp
  apply positive_at_right (w := fun t => C t - B t) hx.1
    ((r.continuous.mono (fun _ ht => ⟨hdx.le.trans ht.1,ht.2.trans_lt hx.2⟩)).sub
      (s.continuous.mono (Icc_subset_Ico_right hx.2))) (sub_pos.mpr ini) hk hx.2
    (fun t ht => ((db t ht).fun_sub (da t ht)).differentiableAt)
  intro t ht
  have hi : t ∈ Ioo c 1 := ⟨ht.1,ht.2.trans hx.2⟩
  have hj : t ∈ Ioo d 1 := ⟨hdx.trans ht.1,hi.2⟩
  have hn := r.deriv_neg hb hL hd hd' hj
  rw [(db t ht).deriv] at hn
  have sp := speed_pos (hc.trans ht.1)
    (show t ∈ Ioo (1-2*b) 1 from ⟨hd'.trans_lt hj.1, hi.2⟩)
  have lt := neg_of_div_neg_left hn sp.le
  have cmp := rate_order ha ha' hab.le hL hi (C t) lt
  rw [((db t ht).fun_sub (da t ht)).deriv]
  unfold k
  have eq := congrArg (fun v => v / speed a t) (flux_sub L t (z a t) (C t) (B t))
  simp only [div_eq_mul_inv] at eq cmp ⊢
  linarith only [cmp, eq]

theorem Branch.ordered (s : Branch a L B) (r : Branch b L C)
    (ha : 0 < a) (hb : 2*b < 1) (hab : a < b) (hL : 0 < L)
    (hx : h ∈ Ioo (1 - 2*a) 1) : B h < C h :=
  s.compare r.toSolution ha (by linarith) hab hL (sub_pos.mpr hb) le_rfl (by linarith) hx

end
end TidalGravity.Reference
