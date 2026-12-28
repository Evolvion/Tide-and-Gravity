import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Damping on a fixed annulus and convergence at the surface

Time is log radius. The surface is at time zero. On every interval [a,0]
the background pair (g,h) converges uniformly to (G,hStar). The flux U
itself need not converge uniformly near the singular centre.

The hypotheses of 'surface_limit' are the two scalar evolution laws,
uniform bounds from the comparison, and annular convergence only for the
background. No derivative estimate on the difference of the fluxes is assumed.
-/

open Filter Set
open scoped Topology
namespace TidalGravity.Limit
noncomputable section

/-- Squared lapse slope in the rescaled radius. The cap value is x G. -/
def x (g : ℝ) : ℝ := (g / (1 + g)) ^ 2

/-- Rate in log radius, including the factor converting the time coordinate. -/
def rate (L g h U : ℝ) : ℝ :=
  (1 + g) * (L * x g / √h + U - (√h)^3 * U^2 / x g)

def damping (L G h U V : ℝ) : ℝ :=
  (1 + G) * (L * x G / (√h * V) + (√h)^3 * U / x G)

def beta (L G N : ℝ) : ℝ := (1 + G) * (L * x G / N)

theorem x_pos {G : ℝ} (hG : 0 < G) : 0 < x G := by
  unfold x
  positivity

theorem beta_pos {L G N : ℝ} (hL : 0 < L) (hG : 0 < G) (hN : 0 < N) :
    0 < beta L G N := by
  have hx := x_pos hG
  unfold beta
  positivity

/-- Subtract the limiting equation after dividing by the positive reference flux. -/
theorem ratio_identity {L G h U V dU : ℝ}
    (hG : 0 < G) (hh : 0 < h) (hV : 0 < V) :
    (dU * V - U * rate L G h V) / V ^ 2 =
    -damping L G h U V * (U / V - 1) + (dU - rate L G h U) / V := by
  have hx := x_pos hG
  have hr := Real.sqrt_pos.mpr hh
  unfold rate damping
  field_simp
  ring

theorem damping_lower {L G h U V N : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : 0 ≤ U) (hv : 0 < V) (hvN : V ≤ N) :
    beta L G N ≤ damping L G h U V := by
  have hx := x_pos hG
  have hr := Real.sqrt_pos.mpr hh
  have hb : √h * V ≤ N :=
    (mul_le_of_le_one_left hv.le (Real.sqrt_le_one.mpr hh1)).trans hvN
  unfold beta damping
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hb).trans
    (le_add_of_nonneg_right (by positivity))

/-- A one-sided comparison with C exp(β(a-t)) + ε. The derivative
is required only from the right, and only before the surface. -/
private theorem upper {a β C ε : ℝ} {w d e : ℝ → ℝ}
    (ha : a ≤ 0) (hC : 0 ≤ C) (hε : 0 < ε)
    (cont : ContinuousOn w (Icc a 0)) (initial : w a ≤ C)
    (ode : ∀ t ∈ Ico a 0, HasDerivWithinAt w (-d t * w t + e t) (Ici t) t)
    (hd : ∀ t ∈ Ico a 0, β ≤ d t)
    (he : ∀ t ∈ Ico a 0, e t < β * ε) :
    w 0 ≤ C * Real.exp (β * a) + ε := by
  let B (t : ℝ) := C * Real.exp (β * (a-t)) + ε
  have dB (t : ℝ) : HasDerivAt B (-β * B t + β * ε) t := by
    unfold B
    convert! (((((hasDerivAt_const t a).sub (hasDerivAt_id' t)).const_mul β).exp).const_mul C).add_const ε using 1
    simp only [Pi.sub_apply]
    ring
  have start : w a ≤ B a := by
    simpa [B] using (initial.trans (le_add_of_nonneg_right hε.le))
  have cross (t : ℝ) (ht : t ∈ Ico a 0) (hit : w t = B t) :
      -d t * w t + e t < -β * B t + β * ε := by
    have pos : 0 ≤ B t := by unfold B; positivity
    rw [hit]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_neg (hd t ht)) pos) (he t ht)
  have last : w 0 ≤ B 0 :=
    image_le_of_deriv_right_lt_deriv_boundary cont ode start dB cross ⟨ha, le_rfl⟩
  simpa [B] using last

/-- Annular estimate with a time-dependent damping rate and a uniform residual. -/
theorem annular_bound {a β C ε : ℝ} {w d e : ℝ → ℝ}
    (ha : a ≤ 0) (hC : 0 ≤ C) (hε : 0 < ε)
    (cont : ContinuousOn w (Icc a 0)) (initial : |w a| ≤ C)
    (ode : ∀ t ∈ Ico a 0, HasDerivWithinAt w (-d t * w t + e t) (Ici t) t)
    (hd : ∀ t ∈ Ico a 0, β ≤ d t)
    (he : ∀ t ∈ Ico a 0, |e t| < β * ε) :
    |w 0| ≤ C * Real.exp (β * a) + ε := by
  refine abs_le.mpr ⟨?_, upper ha hC hε cont (le_trans (le_abs_self _) initial)
    ode hd (fun t ht => lt_of_le_of_lt (le_abs_self _) (he t ht))⟩
  have negODE (t : ℝ) (ht : t ∈ Ico a 0) :
      HasDerivWithinAt (-w) (-d t * (-w) t + (-e) t) (Ici t) t := by
    convert! (ode t ht).neg using 1
    simp only [Pi.neg_apply]
    ring
  exact neg_le.mp (upper ha hC hε cont.neg ((neg_le_abs _).trans initial)
    negODE hd (fun t ht => lt_of_le_of_lt (neg_le_abs _) (he t ht)))

/-- First choose a sufficiently deep inner radius. Only then take the
regularizing parameter to its limit on that fixed annulus. -/
theorem two_limits {ι : Type*} {p : Filter ι} {w : ι → ℝ} {β C : ℝ}
    (hβ : 0 < β)
    (bound : ∀ a : ℝ, a < 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in p, |w i| ≤ C * Real.exp (β * a) + ε) :
    Tendsto w p (𝓝 0) := by
  have decay : Tendsto (fun a : ℝ => C * Real.exp (β * a)) atBot (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => β * a) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos hβ).mpr tendsto_id
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha, small⟩ :=
    ((eventually_lt_atBot (0 : ℝ)).and (decay.eventually_lt_const (half_pos hε))).exists
  filter_upwards [bound a ha (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_0_eq_abs]
  exact hi.trans_lt (by linarith)

/-- The angular source and quadratic coefficient vary uniformly on each
compact annulus, even when U has no previously known limit. -/
theorem rate_uniform {L G m N ε : ℝ}
    (hG : 0 < G) (hm : 0 < m) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g h H U : ℝ, g ≤ G → h ∈ Icc m 1 →
      H ∈ Icc m 1 → U ∈ Icc 0 N → dist (G,H) (g,h) < η →
      |rate L g h U - rate L G H U| < ε := by
  let box := (Icc (G/2) G ×ˢ Icc m 1) ×ˢ Icc (0 : ℝ) N
  let F : (ℝ × ℝ) × ℝ → ℝ := fun y => rate L y.1.1 y.1.2 y.2
  have hc : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hf : ContinuousOn F box := by
    intro y hy
    have hg : 0 < y.1.1 := (half_pos hG).trans_le hy.1.1.1
    have hh : 0 < y.1.2 := hm.trans_le hy.1.2.1
    apply ContinuousAt.continuousWithinAt
    unfold F rate x
    fun_prop (disch := positivity)
  obtain ⟨d, hd, close⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨min d (G/2), lt_min hd (half_pos hG), ?_⟩
  intro g h H U hg hh hH hU hnear
  obtain ⟨hdist, hhalf⟩ := lt_min_iff.mp hnear
  have hgg : G/2 ≤ g := by
    rw [Prod.dist_eq] at hhalf
    have ht : |G-g| < G/2 := by
      simpa only [Real.dist_eq] using (max_lt_iff.mp hhalf).1
    linarith [(abs_lt.mp ht).2]
  have hi : ((g,h),U) ∈ box := ⟨⟨⟨hgg,hg⟩,hh⟩,hU⟩
  have hj : ((G,H),U) ∈ box := ⟨⟨⟨half_le_self hG.le, le_rfl⟩,hH⟩,hU⟩
  have hdist' : dist ((g,h),U) ((G,H),U) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [dist_comm] using hdist, by simpa using hd⟩
  simpa only [F, Real.dist_eq] using close _ hi _ hj hdist'

/-- Evolution on log radii t ≤ 0. No continuation of the interior ODE
through the final density step is needed. -/
structure Evolves (L : ℝ) (g h U : ℝ → ℝ) : Prop where
  cont : ContinuousOn U (Iic 0)
  ode : ∀ t < 0, HasDerivWithinAt U (rate L (g t) (h t) (U t)) (Ici t) t

/-- Surface convergence from the scalar ODE and geometry alone. Here
m is a common positive lower bound for h, b for V, and N bounds both fluxes.
For the paper take m = h₀, b = B(h_s), N = N(h₀) and p = 𝓝[>] 0. -/
theorem surface_limit {ι : Type*} {p : Filter ι}
    {L G m b N : ℝ} {H V : ℝ → ℝ} {g h U : ι → ℝ → ℝ}
    (hL : 0 < L) (hG : 0 < G) (hm : 0 < m) (hb : 0 < b)
    (ref : Evolves L (fun _ => G) H V)
    (bounds : ∀ t ≤ 0, H t ∈ Icc m 1 ∧ V t ∈ Icc b N)
    (family : ∀ᶠ i in p, Evolves L (g i) (h i) (U i) ∧
      ∀ t ≤ 0, g i t ≤ G ∧ h i t ∈ Icc m 1 ∧ U i t ∈ Icc 0 N)
    (annuli : ∀ a : ℝ, a < 0 →
      TendstoUniformlyOn (fun i t => (g i t,h i t)) (fun t => (G,H t)) p (Icc a 0)) :
    Tendsto (fun i => U i 0) p (𝓝 (V 0)) := by
  have hV (t : ℝ) (ht : t ≤ 0) : 0 < V t := hb.trans_le (bounds t ht).2.1
  have hN : 0 < N := (hV 0 le_rfl).trans_le (bounds 0 le_rfl).2.2
  have hβ := beta_pos hL hG hN
  have limit : Tendsto (fun i => U i 0 / V 0 - 1) p (𝓝 0) := by
    refine two_limits (C := N / b + 1) hβ ?_
    intro a ha ε hε
    obtain ⟨η, hη, close⟩ :=
      rate_uniform (L := L) (N := N) (ε := beta L G N * ε * b) hG hm (by positivity)
    filter_upwards [family, Metric.tendstoUniformlyOn_iff.mp (annuli a ha) η hη]
      with i regular near
    let w (t : ℝ) := U i t / V t - 1
    let d (t : ℝ) := damping L G (H t) (U i t) (V t)
    let e (t : ℝ) := (rate L (g i t) (h i t) (U i t) - rate L G (H t) (U i t)) / V t
    refine annular_bound (w := w) (d := d) (e := e) ha.le (by positivity) hε ?_ ?_ ?_ ?_ ?_
    · exact ((regular.1.cont.mono Icc_subset_Iic_self).div
        (ref.cont.mono Icc_subset_Iic_self) (fun t ht => (hV t ht.2).ne')).sub continuousOn_const
    · have hU := (regular.2 a ha.le).2.2
      have lo := div_nonneg hU.1 (hV a ha.le).le
      have hi : U i a / V a ≤ N / b :=
        (div_le_div_of_nonneg_right hU.2 (hV a ha.le).le).trans
          (div_le_div_of_nonneg_left hN.le hb (bounds a ha.le).2.1)
      unfold w
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro t ht
      have hH := hm.trans_le (bounds t ht.2.le).1.1
      unfold d e w
      rw [← ratio_identity hG hH (hV t ht.2.le)]
      exact ((regular.1.ode t ht.2).div (ref.ode t ht.2) (hV t ht.2.le).ne').sub_const 1
    · intro t ht
      obtain ⟨hH,hVN⟩ := bounds t ht.2.le
      exact damping_lower hL hG (hm.trans_le hH.1) hH.2 (regular.2 t ht.2.le).2.2.1
        (hV t ht.2.le) hVN.2
    · intro t ht
      obtain ⟨hg,hh,hU⟩ := regular.2 t ht.2.le
      obtain ⟨hH,hVN⟩ := bounds t ht.2.le
      have hv := hV t ht.2.le
      unfold e
      rw [abs_div, abs_of_pos hv, div_lt_iff₀ hv]
      exact (close _ _ _ _ hg hh hH hU (near t ⟨ht.1,ht.2.le⟩)).trans_le
        (mul_le_mul_of_nonneg_left hVN.1 (by positivity))
  simpa [(hV 0 le_rfl).ne'] using (limit.add_const 1).mul_const (V 0)

end
end TidalGravity.Limit
