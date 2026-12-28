import TidalGravity.Reference
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

open Filter Set Metric
open scoped Topology NNReal

namespace TidalGravity.Reference

/-!
# Existence at the singular trace of the tidal comparison equation

We solve compact regular initial value problems by Picard–Lindelöf.
Clipping the state before evaluating the rate gives bounded velocity, and
the signs at two constant comparison levels ensure that clipping never
changes the solution. Squared differences are nonincreasing on overlaps.
The resulting uniform Cauchy estimate gives a solution on the open interval,
and the bounds `N x ≤ B x ≤ N p` ensure continuity at the singular endpoint `p`.
-/

private structure Regime (a L p : ℝ) : Prop where
  cap : 0 < a
  order : 0 < L
  left : 0 < p
  right : p < 1
  start : p = 1 - 2 * a

variable {a L p d b C t : ℝ}

private theorem Regime.time (H : Regime a L p) (ht : t ∈ Ioo p 1) : t ∈ Ioo 0 1 :=
  ⟨H.left.trans ht.1, ht.2⟩

private theorem Regime.speed (H : Regime a L p) (ht : t ∈ Ioo p 1) : 0 < speed a t :=
  speed_pos (H.left.trans ht.1) (H.start ▸ ht)

private theorem Regime.initial (H : Regime a L p) : 0 < N a L p :=
  N_pos H.cap H.order ⟨H.left, H.right⟩

private theorem Regime.below (H : Regime a L p) (ht : t ∈ Ioo p 1) : N a L t < N a L p :=
  N_strictAnti H.cap H.order ⟨H.left, H.right⟩ (H.time ht) ht.1

private def rate (a L t u : ℝ) := flux L t (z a t) u / speed a t

private def coeff (a t w : ℝ) := (1 - t * Real.sqrt t * w / z a t) / speed a t

private theorem rate_sub (a L t u v : ℝ) :
    rate a L t u - rate a L t v = (u - v) * coeff a t (u + v) := by
  unfold rate coeff
  rw [← sub_div, flux_sub, mul_div_assoc]

private def clip (C u : ℝ) := min C (max u 0)

private theorem clip_mem (hC : 0 ≤ C) (u : ℝ) : clip C u ∈ Icc 0 C :=
  ⟨le_min hC (le_max_right _ _), min_le_left _ _⟩

private theorem clip_eq {u : ℝ} (hu : u ∈ Icc 0 C) : clip C u = u := by
  unfold clip
  rw [max_eq_left hu.1, min_eq_right hu.2]

private theorem clip_lip (C : ℝ) : LipschitzWith 1 (clip C) :=
  (LipschitzWith.id.max_const 0).const_min C

private def clipped (a L C t u : ℝ) := rate a L t (clip C u)

private theorem rate_continuous (H : Regime a L p) (hi : Icc d b ⊆ Ioo p 1) (C : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ => rate a L x.1 x.2) (Icc d b ×ˢ Icc 0 C) := by
  have hc : Continuous (fun x : ℝ × ℝ => z a x.1) := (continuous_z a).comp continuous_fst
  have hs : Continuous (fun x : ℝ × ℝ => Real.sqrt x.1) := Real.continuous_sqrt.comp continuous_fst
  have h1 := ((continuous_const (y := L)).mul hc).continuousOn.div hs.continuousOn
    (fun x (hx : x ∈ Icc d b ×ˢ Icc 0 C) => (Real.sqrt_pos.mpr (H.time (hi hx.1)).1).ne')
  have h2 := ((continuous_fst.mul hs).mul (continuous_snd.pow 2)).continuousOn.div
    hc.continuousOn (fun x (hx : x ∈ Icc d b ×ˢ Icc 0 C) => (z_pos H.cap (hi hx.1).2).ne')
  exact ((h1.add continuous_snd.continuousOn).sub h2).div
    ((continuous_speed a).comp continuous_fst).continuousOn
    (fun x hx => (H.speed (hi hx.1)).ne')

private theorem coeff_bound (H : Regime a L p) (hi : Icc d b ⊆ Ioo p 1) (C : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc d b, ∀ w ∈ Icc 0 (C + C), ‖coeff a t w‖ ≤ K := by
  have hc : Continuous (fun x : ℝ × ℝ => z a x.1) := (continuous_z a).comp continuous_fst
  have hs : Continuous (fun x : ℝ × ℝ => Real.sqrt x.1) := Real.continuous_sqrt.comp continuous_fst
  have h1 := ((continuous_fst.mul hs).mul continuous_snd).continuousOn.div
    hc.continuousOn (fun x (hx : x ∈ Icc d b ×ˢ Icc 0 (C + C)) => (z_pos H.cap (hi hx.1).2).ne')
  have h2 : ContinuousOn (fun x : ℝ × ℝ => coeff a x.1 x.2) (Icc d b ×ˢ Icc 0 (C + C)) :=
    (continuousOn_const.sub h1).div ((continuous_speed a).comp continuous_fst).continuousOn
      (fun x hx => (H.speed (hi hx.1)).ne')
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h2
  exact ⟨⟨max K 0, le_max_right _ _⟩, fun t ht w hw =>
    (hK (t, w) ⟨ht, hw⟩).trans (le_max_left _ _)⟩

private theorem clipped_lip (H : Regime a L p) (hi : Icc d b ⊆ Ioo p 1) (hC : 0 ≤ C) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc d b, LipschitzWith K (clipped a L C t) := by
  obtain ⟨K, hK⟩ := coeff_bound H hi C
  refine ⟨K, fun t ht => LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  have hu := clip_mem hC u
  have hv := clip_mem hC v
  have hk := hK t ht (clip C u + clip C v)
    ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩
  have hl : dist (clip C u) (clip C v) ≤ dist u v := by
    simpa using (clip_lip C).dist_le_mul u v
  unfold clipped
  rw [dist_eq_norm, rate_sub, norm_mul, mul_comm, ← dist_eq_norm]
  exact mul_le_mul hk hl dist_nonneg K.coe_nonneg

/-- Solve one compact problem for the bounded vector field. The allowed
radius can be chosen after the velocity bound, independently of the state. -/
private theorem clipped_exists (H : Regime a L p) (hi : Icc d b ⊆ Ioo p 1)
    (hdb : d ≤ b) (hC : 0 ≤ C) :
    ∃ B : ℝ → ℝ, B d = N a L d ∧
      ∀ t ∈ Icc d b, HasDerivWithinAt B (clipped a L C t (B t)) (Icc d b) t := by
  obtain ⟨K, hK⟩ := clipped_lip H hi hC
  have hrc := rate_continuous H hi C
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hrc
  let V : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let R : ℝ≥0 := ⟨V * (b - d), mul_nonneg V.coe_nonneg (sub_nonneg.mpr hdb)⟩
  let t₀ : Icc d b := ⟨d, left_mem_Icc.mpr hdb⟩
  have hPL : IsPicardLindelof (clipped a L C) t₀ (N a L d) R 0 V K := by
    constructor
    · exact fun t ht => (hK t ht).lipschitzOnWith
    · intro u _
      have hm : MapsTo (fun t => (t, clip C u)) (Icc d b) (Icc d b ×ˢ Icc 0 C) :=
        fun _ ht => ⟨ht, clip_mem hC u⟩
      have hc : Continuous (fun t : ℝ => (t, clip C u)) := continuous_id.prodMk continuous_const
      have hcomp := hrc.comp hc.continuousOn hm
      simpa only [Function.comp_def, clipped] using hcomp
    · exact fun t ht u _ => (hM (t, clip C u) ⟨ht, clip_mem hC u⟩).trans (le_max_left _ _)
    · change (V : ℝ) * max (b - d) (d - d) ≤ (V : ℝ) * (b - d) - (↑(0 : ℝ≥0) : ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hdb), NNReal.coe_zero, sub_zero]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem clipped_neg (H : Regime a L p) (ht : t ∈ Ioo p 1) :
    clipped a L (N a L p) t (N a L p) < 0 := by
  unfold clipped rate
  rw [clip_eq (show N a L p ∈ Icc 0 (N a L p) from ⟨H.initial.le, le_rfl⟩),
    flux_factor H.cap H.order (H.time ht)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (H.below ht))
    (flux_factor_pos H.cap H.order (H.time ht) H.initial)) (H.speed ht)

private theorem clipped_pos (H : Regime a L p) (ht : t ∈ Ioo p 1)
    {x : ℝ} (hx : x ∈ Ioo p 1) (htx : t < x) :
    0 < clipped a L (N a L p) t (N a L x) := by
  have hp := N_pos H.cap H.order (H.time hx)
  have hl := N_strictAnti H.cap H.order (H.time ht) (H.time hx) htx
  unfold clipped rate
  rw [clip_eq (show N a L x ∈ Icc 0 (N a L p) from ⟨hp.le, (H.below hx).le⟩),
    flux_factor H.cap H.order (H.time ht)]
  exact div_pos (mul_pos (sub_pos.mpr hl)
    (flux_factor_pos H.cap H.order (H.time ht) hp)) (H.speed ht)

private structure Segment (a L p d b : ℝ) (B : ℝ → ℝ) : Prop where
  continuous : ContinuousOn B (Icc d b)
  trace : B d = N a L d
  bounds : ∀ t ∈ Icc d b, N a L t ≤ B t ∧ B t ≤ N a L p
  ode : ∀ t ∈ Ioo d b, HasDerivAt B (rate a L t (B t)) t

/-- At the fixed upper level the velocity points down. For each target
time `x`, the velocity at `N x` points up throughout the preceding interval. -/
private theorem segment_exists (H : Regime a L p) (hi : Icc d b ⊆ Ioo p 1)
    (hdb : d ≤ b) : ∃ B, Segment a L p d b B := by
  obtain ⟨B, hB, hder⟩ := clipped_exists H hi hdb H.initial.le
  let f := fun t => clipped a L (N a L p) t (B t)
  have hc : ContinuousOn B (Icc d b) := fun t ht => (hder t ht).continuousWithinAt
  have hright : ∀ t ∈ Ico d b, HasDerivWithinAt B (f t) (Ici t) t := by
    intro t ht
    apply (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)
  have hh : ∀ t ∈ Icc d b, B t ≤ N a L p := by
    have hu : B d ≤ N a L p := hB.le.trans (H.below (hi (left_mem_Icc.mpr hdb))).le
    apply image_le_of_deriv_right_lt_deriv_boundary hc hright
      (B := fun _ => N a L p) (B' := fun _ => 0) hu (fun t => hasDerivAt_const t _)
    intro t ht he
    unfold f
    rw [he]
    exact clipped_neg H (hi (Ico_subset_Icc_self ht))
  have hl (x : ℝ) (hx : x ∈ Icc d b) : N a L x ≤ B x := by
    have hd := hi (left_mem_Icc.mpr hdb)
    have hstart := (N_strictAnti H.cap H.order).antitoneOn
      (H.time hd) (H.time (hi hx)) hx.1
    have hc' := hc.mono (Icc_subset_Icc le_rfl hx.2)
    have hright' (t : ℝ) (ht : t ∈ Ico d x) := hright t ⟨ht.1, ht.2.trans_le hx.2⟩
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => N a L x)
      (f' := fun _ => 0) continuousOn_const (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt)
      (hstart.trans hB.ge) hc' hright' ?_ (right_mem_Icc.mpr hx.1)
    intro t ht he
    unfold f
    rw [← he]
    exact clipped_pos H (hi ⟨ht.1, ht.2.le.trans hx.2⟩) (hi hx) ht.2
  refine ⟨B, hc, hB, fun t ht => ⟨hl t ht, hh t ht⟩, ?_⟩
  intro t ht
  have hcc := Ioo_subset_Icc_self ht
  have hb : B t ∈ Icc 0 (N a L p) :=
    ⟨(N_pos H.cap H.order (H.time (hi hcc))).le.trans (hl t hcc), hh t hcc⟩
  have he := (hder t hcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  unfold clipped at he
  rwa [clip_eq hb] at he

variable {e c x : ℝ} {A B : ℝ → ℝ}

/-- The squared difference is nonincreasing from the later initial time `e`.
The initial distance is bounded by the variation of `N` from `p` to `e`. -/
private theorem segment_dist (H : Regime a L p) (hA : Segment a L p d b A)
    (hB : Segment a L p e c B) (hde : d ≤ e) (hpe : p < e) (hex : e ≤ x)
    (hxb : x ≤ b) (hxc : x ≤ c) (hx : x < 1) :
    dist (A x) (B x) ≤ N a L p - N a L e := by
  let V := fun t => (A t - B t) * (A t - B t)
  have hc := (hA.continuous.mono (Icc_subset_Icc hde hxb)).sub
    (hB.continuous.mono (Icc_subset_Icc le_rfl hxc))
  have hv (t : ℝ) (ht : t ∈ Ioo e x) :
      HasDerivAt V (2 * V t * coeff a t (A t + B t)) t := by
    have hg := (hA.ode t ⟨hde.trans_lt ht.1, ht.2.trans_le hxb⟩).sub
      (hB.ode t ⟨ht.1, ht.2.trans_le hxc⟩)
    rw [rate_sub] at hg
    unfold V
    convert hg.fun_mul hg using 1
    rw [Pi.sub_apply]
    ring
  have hm : AntitoneOn V (Icc e x) := by
    apply antitoneOn_of_deriv_nonpos (f := V) (convex_Icc e x) (hc.mul hc)
    · rw [interior_Icc]
      exact fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hi : t ∈ Ioo p 1 := ⟨hpe.trans ht.1, ht.2.trans hx⟩
    have ht0 := H.time hi
    have h1 := (hA.bounds t ⟨hde.trans ht.1.le, ht.2.le.trans hxb⟩).1
    have h2 := (hB.bounds t ⟨ht.1.le, ht.2.le.trans hxc⟩).1
    have hpos := (N_pos H.cap H.order ht0).trans_le h2
    have hsum : N a L t < A t + B t := h1.trans_lt (lt_add_of_pos_right _ hpos)
    have h3 := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hsum (mul_pos ht0.1 (Real.sqrt_pos.mpr ht0.1)))
      (z_pos H.cap ht0.2)
    rw [N_scaled H.cap ht0] at h3
    have hV : 0 ≤ V t := mul_self_nonneg _
    rw [(hv t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((one_lt_m H.order ht0.1).trans h3).le) (H.speed hi).le)
  have h := hm (left_mem_Icc.mpr hex) (right_mem_Icc.mpr hex) hex
  have he := hA.bounds e ⟨hde, hex.trans hxb⟩
  unfold V at h
  rw [hB.trace] at h
  rw [Real.dist_eq]
  have hsq : |A x - B x| ≤ A e - N a L e := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr he.1)
    rw [sq_abs, sq, sq]
    exact h
  exact hsq.trans (sub_le_sub he.2 le_rfl)

/-- As the left endpoint tends to `p` from above, move the right one to 1. -/
private def finish (p d : ℝ) := 1 + p - d

private def Family (a L p : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ d, p < d → d < finish p d → Segment a L p d (finish p d) (F d)

private theorem family_exists (H : Regime a L p) : ∃ F, Family a L p F := by
  have hs (d : ℝ) : ∃ B, p < d → d < finish p d → Segment a L p d (finish p d) B := by
    by_cases h : p < d ∧ d < finish p d
    · have h1 : finish p d < 1 := by unfold finish; linarith only [h.1]
      obtain ⟨B, hB⟩ := segment_exists H (Icc_subset_Ioo h.1 h1) h.2.le
      exact ⟨B, fun _ _ => hB⟩
    exact ⟨fun _ => 0, fun h1 h2 => False.elim (h ⟨h1, h2⟩)⟩
  choose F hF using hs
  exact ⟨F, hF⟩

variable {F : ℝ → ℝ → ℝ} {u v : ℝ}

private theorem Family.covers (hF : Family a L p F) (hu : p < u) (huv : u ≤ v) (hv : v < 1) :
    ∀ᶠ d in 𝓝[>] p, p < d ∧ d < u ∧ v < finish p d ∧
      Segment a L p d (finish p d) (F d) := by
  have hr : p < 1 + p - v := by linarith
  filter_upwards [Ioo_mem_nhdsGT hu, Ioo_mem_nhdsGT hr] with d hd hd'
  have hb : v < finish p d := by unfold finish; linarith only [hd'.2]
  exact ⟨hd.1, hd.2, hb, hF d hd.1 ((hd.2.trans_le huv).trans hb)⟩

/-- On every compact subinterval the solutions are uniformly Cauchy. -/
private theorem family_cauchy (H : Regime a L p) (hF : Family a L p F)
    (hu : p < u) (huv : u ≤ v) (hv : v < 1) :
    UniformCauchySeqOn F (𝓝[>] p) (Icc u v) := by
  intro s hs
  obtain ⟨ε, hε, hclose⟩ := Metric.mem_uniformity_dist.mp hs
  have hn := (continuousOn_N a L).continuousAt (Ioo_mem_nhds H.left H.right)
  have he : ∀ᶠ d in 𝓝[>] p, N a L p - N a L d < ε := by
    have hc : Tendsto (N a L) (𝓝[>] p) (𝓝 (N a L p)) := hn.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with d hd
    rw [dist_comm, Real.dist_eq] at hd
    exact (le_abs_self _).trans_lt hd
  have hw := (hF.covers hu huv hv).and he
  refine eventually_prod_iff.mpr ⟨_, hw, _, hw, ?_⟩
  rintro d ⟨⟨hpd, hdu, hvb, hA⟩, hd⟩ e ⟨⟨hpe, heu, hvc, hB⟩, he'⟩ x hx
  apply hclose
  have hdx := hdu.le.trans hx.1
  have hex := heu.le.trans hx.1
  have hxb := hx.2.trans hvb.le
  have hxc := hx.2.trans hvc.le
  have hx1 := hx.2.trans_lt hv
  rcases le_total d e with hde | hed
  · exact (segment_dist H hA hB hde hpe hex hxb hxc hx1).trans_lt he'
  · rw [dist_comm]
    exact (segment_dist H hB hA hed hpd hdx hxc hxb hx1).trans_lt hd

private def candidate (a L p : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = p then N a L p else limUnder (𝓝[>] p) (fun d => F d x)

private theorem candidate_trace (a L p : ℝ) (F : ℝ → ℝ → ℝ) :
    candidate a L p F p = N a L p := ite_eq_left rfl

private theorem candidate_limit (H : Regime a L p) (hF : Family a L p F) (hx : x ∈ Ioo p 1) :
    Tendsto (fun d => F d x) (𝓝[>] p) (𝓝 (candidate a L p F x)) := by
  unfold candidate
  rw [ite_eq_right hx.1.ne']
  have hc := family_cauchy H hF hx.1 le_rfl hx.2
  exact (hc.cauchy_map (left_mem_Icc.mpr le_rfl)).le_nhds_lim

private theorem candidate_bounds (H : Regime a L p) (hF : Family a L p F) (hx : x ∈ Ico p 1) :
    N a L x ≤ candidate a L p F x ∧ candidate a L p F x ≤ N a L p := by
  rcases hx.1.eq_or_lt with he | hp
  · rw [← he, candidate_trace]
    exact ⟨le_rfl, le_rfl⟩
  have hc := candidate_limit H hF ⟨hp, hx.2⟩
  have hw : ∀ᶠ d in 𝓝[>] p, N a L x ≤ F d x ∧ F d x ≤ N a L p := by
    filter_upwards [hF.covers hp le_rfl hx.2] with d hd
    exact hd.2.2.2.bounds x ⟨hd.2.1.le, hd.2.2.1.le⟩
  exact ⟨ge_of_tendsto hc (hw.mono fun _ h => h.1), le_of_tendsto hc (hw.mono fun _ h => h.2)⟩

private theorem velocity_limit (H : Regime a L p) (hF : Family a L p F) (hu : p < u)
    (huv : u ≤ v) (hv : v < 1) :
    TendstoUniformlyOn (fun d t => clipped a L (N a L p) t (F d t))
      (fun t => clipped a L (N a L p) t (candidate a L p F t)) (𝓝[>] p) (Ioo u v) := by
  have hi := Icc_subset_Ioo hu hv
  obtain ⟨K, hK⟩ := clipped_lip H hi H.initial.le
  have hc := (family_cauchy H hF hu huv hv).tendstoUniformlyOn_of_tendsto
    (f := candidate a L p F) (fun _ hx => candidate_limit H hF (hi hx))
  rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
  intro ε hε
  have hk : 0 < (K : ℝ) + 1 := by positivity
  filter_upwards [hc (ε / (K + 1)) (div_pos hε hk)] with d hd t ht
  have ht' := Ioo_subset_Icc_self ht
  apply lt_of_le_of_lt ((hK t ht').dist_le_mul _ _)
  have he := (lt_div_iff₀ hk).mp (hd t ht')
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt he

/-- Pass to the ODE on an open neighborhood strictly between the endpoints. -/
private theorem candidate_ode (H : Regime a L p) (hF : Family a L p F) (hx : x ∈ Ioo p 1) :
    HasDerivAt (candidate a L p F) (rate a L x (candidate a L p F x)) x := by
  obtain ⟨u, hpu, hux⟩ := exists_between hx.1
  obtain ⟨v, hxv, hv⟩ := exists_between hx.2
  have huv := (hux.trans hxv).le
  have hi := Icc_subset_Ioo hpu hv
  have hd : ∀ᶠ d in 𝓝[>] p, ∀ t ∈ Ioo u v,
      HasDerivAt (F d) (clipped a L (N a L p) t (F d t)) t := by
    filter_upwards [hF.covers hpu huv hv] with d hd t ht
    have hseg := hd.2.2.2
    have hdt : t ∈ Ioo d (finish p d) := ⟨hd.2.1.trans ht.1, ht.2.trans hd.2.2.1⟩
    have hl := hseg.bounds t (Ioo_subset_Icc_self hdt)
    have hpos := N_pos H.cap H.order (H.time (hi (Ioo_subset_Icc_self ht)))
    have hmem : F d t ∈ Icc 0 (N a L p) := ⟨hpos.le.trans hl.1, hl.2⟩
    unfold clipped
    rw [clip_eq hmem]
    exact hseg.ode t hdt
  have he := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (velocity_limit H hF hpu huv hv) hd
    (fun _ ht => candidate_limit H hF (hi (Ioo_subset_Icc_self ht))) ⟨hux, hxv⟩
  have hl := candidate_bounds H hF (Ioo_subset_Ico_self hx)
  have hmem : candidate a L p F x ∈ Icc 0 (N a L p) :=
    ⟨(N_pos H.cap H.order (H.time hx)).le.trans hl.1, hl.2⟩
  unfold clipped at he
  rwa [clip_eq hmem] at he

private theorem candidate_continuous (H : Regime a L p) (hF : Family a L p F) :
    ContinuousOn (candidate a L p F) (Ico p 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    unfold ContinuousWithinAt
    rw [candidate_trace]
    have hn := (continuousOn_N a L).continuousAt (Ioo_mem_nhds H.left H.right)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hn.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    · exact eventually_of_mem self_mem_nhdsWithin (fun _ ht => (candidate_bounds H hF ht).1)
    · exact eventually_of_mem self_mem_nhdsWithin (fun _ ht => (candidate_bounds H hF ht).2)
  exact (candidate_ode H hF ⟨hp, hx.2⟩).continuousAt.continuousWithinAt

/-- Existence at the singular trace for every positive electric parameter
and cap with `0 < a < 1 / 2`. No differentiability at the trace is required. -/
theorem reference_exists (ha : 0 < a) (ha' : 2 * a < 1) (hL : 0 < L) :
    ∃ B, Solution a L (1 - 2 * a) B ∧ B (1 - 2 * a) = N a L (1 - 2 * a) := by
  have H : Regime a L (1 - 2 * a) := ⟨ha, hL, sub_pos.mpr ha', by linarith, rfl⟩
  obtain ⟨F, hF⟩ := family_exists H
  exact ⟨candidate a L (1 - 2 * a) F,
    ⟨candidate_continuous H hF, (candidate_trace _ _ _ _).ge, fun _ ht => candidate_ode H hF ht⟩,
    candidate_trace _ _ _ _⟩

end TidalGravity.Reference

end
