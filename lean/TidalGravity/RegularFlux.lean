import TidalGravity.Background
import TidalGravity.Reference
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Regular electric tide on the approximating backgrounds

Set `R = U / x(g)`. Its Riccati equation has finite coefficients even at the
centre. The central value of `R` is a constant lower barrier, and the positive
zero for the limiting geometry gives a constant upper barrier. Regular
solutions started at the lower barrier converge on every compact annulus by
comparison of their ratios with constant upper barriers.
-/

open Filter Set Metric TidalGravity.Limit TidalGravity.Reference
open scoped Topology NNReal

namespace TidalGravity.Background

noncomputable section

variable {G δ L t : ℝ} {h : ℝ → ℝ}

private theorem exp_centre : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => 2*t) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
  exact Real.tendsto_exp_atBot.comp he

theorem regularG_centre (G : ℝ) (hδ : 0 < δ) :
    Tendsto (regularG G δ) atBot (𝓝 0) := by
  have hc := (exp_centre.const_mul G).div (exp_centre.const_add δ)
    (by linarith : δ + 0 ≠ 0)
  rw [mul_zero, add_zero, zero_div] at hc
  exact hc

private theorem local_zero_centre (G : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t => h0 (regularG G δ t)) atBot (𝓝 1) := by
  have hc : ContinuousAt h0 0 := by
    unfold h0 x
    fun_prop (disch := norm_num)
  simpa [Function.comp_def, h0, x] using hc.tendsto.comp (regularG_centre G hδ)

/-- The regular metric approaches 1. If its deficit exceeded `ε` arbitrarily
early, the deficit would then grow at a positive rate until it exceeded 1. -/
theorem Regular.metric_centre (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) : Tendsto h atBot (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := h0_pos hG hcap
  have small := (local_zero_centre G hδ).eventually_const_lt
    (by linarith : 1 - ε / 2 < 1)
  obtain ⟨T, hT⟩ := eventually_atBot.1 (small.and (eventually_le_atBot 0))
  let c := h0 G * ε / 2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_le_atBot (T - 1 / c)] with t ht
  have htT : t ≤ T := ht.trans (sub_le_self _ (by positivity))
  have hT0 := (hT T le_rfl).2
  have hle := (sol.range hG hcap hδ (htT.trans hT0)).2
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  by_contra! hfail
  let line := fun s : ℝ => ε + c * (s - t)
  let w := fun s : ℝ => 1 - h s
  let d := fun s : ℝ => -geomRate (regularG G δ s) (h s)
  have hw : ContinuousOn w (Icc t T) := fun s hs =>
    ((sol.ode s (hs.2.trans hT0)).const_sub 1).continuousWithinAt.mono
      (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hT0))
  have hd (s : ℝ) (hs : s ∈ Ico t T) : HasDerivWithinAt w (d s) (Ici s) s :=
    ((sol.ode s (hs.2.le.trans hT0)).const_sub 1).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le hT0)) Icc_subset_Iic_self)
  have hl (s : ℝ) : HasDerivAt line c s := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' s).sub_const t).const_mul c).const_add ε)
  have hstart : line t ≤ w t := by simpa [line, w] using hfail
  have hcross (s : ℝ) (hs : s ∈ Ico t T) (he : line s = w s) : c < d s := by
    have hc1 : ε ≤ 1 - h s := (le_add_of_nonneg_right
      (mul_nonneg hc.le (sub_nonneg.mpr hs.1)) : ε ≤ line s).trans he.le
    have hgap : ε / 2 < h0 (regularG G δ s) - h s := by
      linarith only [hc1, (hT s hs.2.le).1]
    have hsh := (sol.range hG hcap hδ (hs.2.le.trans hT0)).1
    have hgg := (regularG_range hG hδ s).1
    have hm : h0 G ≤ 2 * (1 + regularG G δ s) * h s := by nlinarith
    have hq := mul_lt_mul_of_pos_left hgap hp
    have hr := mul_le_mul_of_nonneg_right hm ((half_pos hε).le.trans hgap.le)
    unfold c d geomRate
    linarith only [hq, hr]
  have hbound : line T ≤ w T :=
    image_le_of_deriv_right_lt_deriv_boundary' (f' := fun _ => c)
      (fun s _ => (hl s).continuousAt.continuousWithinAt)
      (fun s _ => (hl s).hasDerivWithinAt) hstart hw hd hcross (right_mem_Icc.mpr htT)
  have hlarge : 1 ≤ (T - t) * c := (div_le_iff₀ hc).mp (by linarith only [ht])
  have hpos := hp.trans_le (sol.range hG hcap hδ hT0).1
  unfold line w at hbound
  linarith only [hlarge, hpos, hbound, hε]

private def logSlope (G δ t : ℝ) : ℝ :=
  4 * δ / (δ + (1 + G) * Real.exp (2*t))

private theorem logSlope_range (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    logSlope G δ t ∈ Ioo 0 4 := by
  unfold logSlope
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith only [show 0 < (1 + G) * Real.exp (2*t) by positivity]

private theorem logSlope_centre (G : ℝ) (hδ : 0 < δ) :
    Tendsto (logSlope G δ) atBot (𝓝 4) := by
  have hc := (tendsto_const_nhds (x := 4 * δ) (f := atBot)).div
    ((exp_centre.const_mul (1 + G)).const_add δ)
    (by simpa using hδ.ne' : δ + (1 + G)*0 ≠ 0)
  rw [mul_zero, add_zero, mul_div_cancel_right₀ _ hδ.ne'] at hc
  exact hc

/-- The factor removed from the flux vanishes at the centre, with logarithmic
derivative tending to 4. -/
private theorem derivative_x (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s => x (regularG G δ s))
      (logSlope G δ t * x (regularG G δ t)) t := by
  have form : (fun s => x (regularG G δ s)) =
      (fun s => (G * Real.exp (2*s) / (δ + (1+G)*Real.exp (2*s)))^2) := by
    funext s
    unfold x regularG
    have hu := Real.exp_pos (2*s)
    field_simp
    ring
  change HasDerivAt (fun s => x (regularG G δ s))
    (logSlope G δ t * (fun s => x (regularG G δ s)) t) t
  rw [form]
  have he := ((hasDerivAt_id' t).const_mul 2).exp
  have hu := Real.exp_pos (2*t)
  have heq := ((he.const_mul G).div ((he.const_mul (1+G)).const_add δ)
    (by positivity)).pow 2
  convert! heq using 1
  unfold logSlope
  simp only [Pi.div_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- The positive regular root, equal to `ℓ - 1` for `L = (ℓ - 1)(ℓ + 2)`. -/
def centralRoot (L : ℝ) := (Real.sqrt (9 + 4*L) - 3) / 2

theorem centralRoot_pos (hL : 0 < L) : 0 < centralRoot L := by
  have hs : 3 < Real.sqrt (9 + 4*L) :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)).mpr (by linarith)
  unfold centralRoot
  linarith

theorem centralRoot_eq (hL : 0 < L) : (centralRoot L)^2 + 3 * centralRoot L = L := by
  unfold centralRoot
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 9 + 4*L)]

theorem centralRoot_order {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    centralRoot ((ℓ - 1) * (ℓ + 2)) = ℓ - 1 := by
  unfold centralRoot
  rw [show 9 + 4 * ((ℓ - 1) * (ℓ + 2)) = (2 * ℓ + 1)^2 by ring,
    Real.sqrt_sq (by linarith : 0 ≤ 2 * ℓ + 1)]
  ring

private def ceiling (G L : ℝ) := N (x G) L (h0 G) / x G

private def reaction (L H r : ℝ) := L / Real.sqrt H + r - (Real.sqrt H)^3 * r^2

private def rhs (G δ L : ℝ) (h : ℝ → ℝ) (t r : ℝ) :=
  (1 + regularG G δ t) * reaction L (h t) r - logSlope G δ t * r

private structure FluxData (G δ L : ℝ) (h : ℝ → ℝ) : Prop where
  pos : 0 < G
  cap : G ≤ 2
  smoothing : 0 < δ
  order : 0 < L
  bg : Regular G δ h

private theorem FluxData.metric (H : FluxData G δ L h) (ht : t ≤ 0) : h t ∈ Icc (h0 G) 1 :=
  H.bg.range H.pos H.cap H.smoothing ht

private theorem FluxData.hpos (H : FluxData G δ L h) (ht : t ≤ 0) : 0 < h t :=
  (h0_pos H.pos H.cap).trans_le (H.metric ht).1

private theorem FluxData.gpos (H : FluxData G δ L h) (t : ℝ) : 0 < regularG G δ t :=
  (regularG_range H.pos H.smoothing t).1

private theorem reaction_anti (hL : 0 < L) {H J : ℝ} (hH : 0 < H)
    (hj : H ≤ J) (r : ℝ) : reaction L J r ≤ reaction L H r := by
  have hs := Real.sqrt_le_sqrt hj
  have h1 := div_le_div_of_nonneg_left hL.le (Real.sqrt_pos.mpr hH) hs
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3) (sq_nonneg r)
  unfold reaction
  linarith only [h1, h2]

private theorem reaction_root (hL : 0 < L) : reaction L 1 (centralRoot L) = 4 * centralRoot L := by
  unfold reaction
  rw [Real.sqrt_one]
  linarith only [centralRoot_eq hL]

private theorem reaction_flux {g : ℝ} (hg : 0 < g) {H : ℝ} (hH : 0 < H) (L r : ℝ) :
    flux L H (x g) (r * x g) = reaction L H r * x g := by
  have hx := x_pos hg
  have hs := Real.sqrt_pos.mpr hH
  unfold flux reaction
  rw [pow_succ (Real.sqrt H) 2, Real.sq_sqrt hH.le]
  field_simp

private theorem left_mem (H : FluxData G δ L h) : h0 G ∈ Ioo 0 1 :=
  ⟨h0_pos H.pos H.cap, (h0_lt_hs H.pos).trans (hs_lt_one H.pos)⟩

private theorem full_cap (hG : 0 < G) : z (x G) (h0 G) = x G := by
  unfold z h0
  exact min_eq_left (by linarith [x_pos hG])

private theorem reaction_ceiling (H : FluxData G δ L h) :
    reaction L (h0 G) (ceiling G L) = 0 := by
  have hx := x_pos H.pos
  have he := flux_N hx H.order (left_mem H)
  have heq : ceiling G L * x G = N (x G) L (h0 G) := div_mul_cancel₀ _ hx.ne'
  rw [full_cap H.pos, ← heq, reaction_flux H.pos (left_mem H).1] at he
  exact (mul_eq_zero.mp he).resolve_right hx.ne'

private theorem FluxData.root_lt (H : FluxData G δ L h) : centralRoot L < ceiling G L := by
  have hx := x_pos H.pos
  have hc := centralRoot_pos H.order
  have hu := mul_pos hc hx
  have h1 := reaction_anti H.order (left_mem H).1 (left_mem H).2.le (centralRoot L)
  rw [reaction_root H.order] at h1
  have hp := mul_pos (lt_of_lt_of_le (by positivity : 0 < 4 * centralRoot L) h1) hx
  rw [← reaction_flux H.pos (left_mem H).1] at hp
  have he := flux_factor hx H.order (left_mem H) (centralRoot L * x G)
  have hq := flux_factor_pos hx H.order (left_mem H) hu
  rw [full_cap H.pos] at he hq
  rw [he] at hp
  exact (lt_div_iff₀ hx).mpr (sub_pos.mp (pos_of_mul_pos_left hp hq.le))

private theorem FluxData.lower (H : FluxData G δ L h) (ht : t ≤ 0) :
    0 < rhs G δ L h t (centralRoot L) := by
  have hc := centralRoot_pos H.order
  have hf := reaction_anti H.order (H.hpos ht) (H.metric ht).2 (centralRoot L)
  rw [reaction_root H.order] at hf
  have hg := H.gpos t
  have h1 := (logSlope_range H.pos H.smoothing t).2
  have h2 : 4 * centralRoot L ≤ (1 + regularG G δ t) * reaction L (h t) (centralRoot L) :=
    hf.trans (le_mul_of_one_le_left ((by positivity : 0 < 4 * centralRoot L).le.trans hf)
      (by linarith))
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right h1 hc).trans_le h2)

private theorem FluxData.upper (H : FluxData G δ L h) (ht : t ≤ 0) :
    rhs G δ L h t (ceiling G L) < 0 := by
  have hc := (centralRoot_pos H.order).trans H.root_lt
  have hf := reaction_anti H.order (left_mem H).1 (H.metric ht).1 (ceiling G L)
  rw [reaction_ceiling H] at hf
  have hg := H.gpos t
  have hp := (logSlope_range H.pos H.smoothing t).1
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hf).trans_lt
    (mul_pos hp hc))

private theorem FluxData.near (H : FluxData G δ L h) {r : ℝ} (hr : centralRoot L < r) :
    ∀ᶠ t in atBot, rhs G δ L h t r < 0 := by
  have hc := H.bg.metric_centre H.pos H.cap H.smoothing
  have hf : ContinuousAt (fun m => reaction L m r) 1 := by
    unfold reaction
    fun_prop (disch := norm_num)
  have he := ((regularG_centre G H.smoothing).const_add 1).mul (hf.tendsto.comp hc)
  have hl := he.sub ((logSlope_centre G H.smoothing).mul_const r)
  have hh : (1 + 0) * reaction L 1 r - 4 * r < 0 := by
    have hc0 := centralRoot_pos H.order
    unfold reaction
    rw [Real.sqrt_one]
    nlinarith only [centralRoot_eq H.order, hr, hc0,
      mul_pos (sub_pos.mpr hr) (hc0.trans hr), mul_pos (sub_pos.mpr hr) hc0]
  exact hl.eventually_lt_const hh

private def clip (C u : ℝ) := min C (max u 0)

private theorem clip_mem {C : ℝ} (hC : 0 ≤ C) (u : ℝ) : clip C u ∈ Icc 0 C :=
  ⟨le_min hC (le_max_right _ _), min_le_left _ _⟩

private theorem clip_eq {C u : ℝ} (hu : u ∈ Icc 0 C) : clip C u = u := by
  unfold clip
  rw [max_eq_left hu.1, min_eq_right hu.2]

private theorem clip_lip (C : ℝ) : LipschitzWith 1 (clip C) :=
  (LipschitzWith.id.max_const 0).const_min C

private def clipped (G δ L : ℝ) (h : ℝ → ℝ) (t r : ℝ) :=
  rhs G δ L h t (clip (ceiling G L) r)

private def linearCoeff (G δ : ℝ) (h : ℝ → ℝ) (t r : ℝ) :=
  (1 + regularG G δ t) * (1 - (Real.sqrt (h t))^3 * r) - logSlope G δ t

private theorem rhs_sub (G δ L : ℝ) (h : ℝ → ℝ) (t r s : ℝ) :
    rhs G δ L h t r - rhs G δ L h t s = (r - s) * linearCoeff G δ h t (r+s) := by
  unfold rhs reaction linearCoeff
  ring

variable {a : ℝ}

private theorem FluxData.hcont (H : FluxData G δ L h) : ContinuousOn h (Iic 0) :=
  fun t ht => (H.bg.ode t ht).continuousWithinAt

private theorem FluxData.Kpos (H : FluxData G δ L h) : 0 < ceiling G L :=
  (centralRoot_pos H.order).trans H.root_lt

private theorem rhs_continuous (H : FluxData G δ L h) (a C : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => rhs G δ L h p.1 p.2) (Icc a 0 ×ˢ Icc 0 C) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => h p.1) (Icc a 0 ×ˢ Icc 0 C) :=
    H.hcont.comp continuous_fst.continuousOn (fun _ hp => hp.1.2)
  have hd := H.smoothing
  have hg := H.pos
  have h1 := (continuousOn_const (c := L)).div hc.sqrt
    (fun p hp => (Real.sqrt_pos.mpr (H.hpos hp.1.2)).ne')
  have hf : ContinuousOn (fun p : ℝ × ℝ => reaction L (h p.1) p.2) (Icc a 0 ×ˢ Icc 0 C) :=
    (h1.add continuous_snd.continuousOn).sub
      ((hc.sqrt.pow 3).mul (continuous_snd.pow 2).continuousOn)
  have hg1 : Continuous (fun p : ℝ × ℝ => 1 + regularG G δ p.1) := by
    unfold regularG
    fun_prop (disch := intro; positivity)
  have hg2 : Continuous (fun p : ℝ × ℝ => logSlope G δ p.1 * p.2) := by
    unfold logSlope
    fun_prop (disch := intro; positivity)
  exact (hg1.continuousOn.mul hf).sub hg2.continuousOn

private theorem coeff_bound (H : FluxData G δ L h) (a C : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a 0, ∀ w ∈ Icc 0 (C+C), ‖linearCoeff G δ h t w‖ ≤ K := by
  let box := Icc a 0 ×ˢ Icc 0 (C+C)
  have hc : ContinuousOn (fun p : ℝ × ℝ => h p.1) box :=
    H.hcont.comp continuous_fst.continuousOn (fun _ hp => hp.1.2)
  have hd := H.smoothing
  have hg := H.pos
  have hg1 : Continuous (fun p : ℝ × ℝ => 1 + regularG G δ p.1) := by
    unfold regularG
    fun_prop (disch := intro; positivity)
  have hg2 : Continuous (fun p : ℝ × ℝ => logSlope G δ p.1) := by
    unfold logSlope
    fun_prop (disch := intro; positivity)
  have he : ContinuousOn (fun p : ℝ × ℝ => linearCoeff G δ h p.1 p.2) box :=
    (hg1.continuousOn.mul (continuousOn_const.sub
      ((hc.sqrt.pow 3).mul continuous_snd.continuousOn))).sub hg2.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn he
  exact ⟨⟨max K 0, le_max_right _ _⟩, fun t ht w hw =>
    (hK (t, w) ⟨ht, hw⟩).trans (le_max_left _ _)⟩

private theorem clipped_lip (H : FluxData G δ L h) (a : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a 0, LipschitzWith K (clipped G δ L h t) := by
  obtain ⟨K, hK⟩ := coeff_bound H a (ceiling G L)
  refine ⟨K, fun t ht => LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  have hu := clip_mem H.Kpos.le u
  have hv := clip_mem H.Kpos.le v
  have hk := hK t ht (clip (ceiling G L) u + clip (ceiling G L) v)
    ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩
  have hl : dist (clip (ceiling G L) u) (clip (ceiling G L) v) ≤ dist u v := by
    simpa using (clip_lip (ceiling G L)).dist_le_mul u v
  unfold clipped
  rw [dist_eq_norm, rhs_sub, norm_mul, mul_comm, ← dist_eq_norm]
  exact mul_le_mul hk hl dist_nonneg K.coe_nonneg

private theorem clipped_exists (H : FluxData G δ L h) (ha : a ≤ 0) :
    ∃ R : ℝ → ℝ, R a = centralRoot L ∧
      ∀ t ∈ Icc a 0, HasDerivWithinAt R (clipped G δ L h t (R t)) (Icc a 0) t := by
  obtain ⟨K, hK⟩ := clipped_lip H a
  have hrc := rhs_continuous H a (ceiling G L)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hrc
  let V : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let D : ℝ≥0 := ⟨V * (0-a), mul_nonneg V.coe_nonneg (sub_nonneg.mpr ha)⟩
  let t₀ : Icc a 0 := ⟨a, left_mem_Icc.mpr ha⟩
  have hPL : IsPicardLindelof (clipped G δ L h) t₀ (centralRoot L) D 0 V K := by
    constructor
    · exact fun t ht => (hK t ht).lipschitzOnWith
    · intro u _
      have hm : MapsTo (fun t => (t, clip (ceiling G L) u)) (Icc a 0)
          (Icc a 0 ×ˢ Icc 0 (ceiling G L)) := fun _ ht => ⟨ht, clip_mem H.Kpos.le u⟩
      have hc : Continuous (fun t : ℝ => (t, clip (ceiling G L) u)) :=
        continuous_id.prodMk continuous_const
      have hcomp := hrc.comp hc.continuousOn hm
      simpa only [Function.comp_def, clipped] using hcomp
    · exact fun t ht u _ => (hM (t, clip (ceiling G L) u)
        ⟨ht, clip_mem H.Kpos.le u⟩).trans (le_max_left _ _)
    · change (V : ℝ) * max (0-a) (a-a) ≤ (V : ℝ) * (0-a) - (↑(0 : ℝ≥0) : ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr ha), NNReal.coe_zero, sub_zero]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private structure Annulus (G δ L : ℝ) (h : ℝ → ℝ) (a : ℝ) (R : ℝ → ℝ) : Prop where
  cont : ContinuousOn R (Icc a 0)
  start : R a = centralRoot L
  bounds : ∀ t ∈ Icc a 0, R t ∈ Icc (centralRoot L) (ceiling G L)
  ode : ∀ t ∈ Icc a 0, HasDerivWithinAt R (rhs G δ L h t (R t)) (Icc a 0) t

variable {R S : ℝ → ℝ} {b : ℝ}

private theorem Annulus.right (sol : Annulus G δ L h a R) (t : ℝ) (ht : t ∈ Ico a 0) :
    HasDerivWithinAt R (rhs G δ L h t (R t)) (Ici t) t :=
  (sol.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

private theorem annulus_exists (H : FluxData G δ L h) (ha : a ≤ 0) :
    ∃ R, Annulus G δ L h a R := by
  obtain ⟨R, hR, hd⟩ := clipped_exists H ha
  have hc : ContinuousOn R (Icc a 0) := fun t ht => (hd t ht).continuousWithinAt
  have hr (t : ℝ) (ht : t ∈ Ico a 0) :
      HasDerivWithinAt R (clipped G δ L h t (R t)) (Ici t) t :=
    (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  have hu : ∀ t ∈ Icc a 0, R t ≤ ceiling G L := by
    apply image_le_of_deriv_right_lt_deriv_boundary hc hr
      (B := fun _ => ceiling G L) (B' := fun _ => 0) (hR.le.trans H.root_lt.le)
      (fun t => hasDerivAt_const t _)
    intro t ht he
    unfold clipped
    rw [he, clip_eq (show ceiling G L ∈ Icc 0 (ceiling G L) from ⟨H.Kpos.le, le_rfl⟩)]
    exact H.upper ht.2.le
  have hl : ∀ t ∈ Icc a 0, centralRoot L ≤ R t := by
    apply image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => centralRoot L)
      (f' := fun _ => 0) continuousOn_const (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt)
      hR.ge hc hr
    intro t ht he
    have hm : centralRoot L ∈ Icc 0 (ceiling G L) :=
      ⟨(centralRoot_pos H.order).le, H.root_lt.le⟩
    unfold clipped
    rw [← he, clip_eq hm]
    exact H.lower ht.2.le
  refine ⟨R, hc, hR, fun t ht => ⟨hl t ht, hu t ht⟩, ?_⟩
  intro t ht
  have hm : R t ∈ Icc 0 (ceiling G L) :=
    ⟨(centralRoot_pos H.order).le.trans (hl t ht), hu t ht⟩
  have he := hd t ht
  unfold clipped at he
  rwa [clip_eq hm] at he

/-- All starts sufficiently far in the past lie below the same upper barrier
until a fixed early time. -/
private theorem Annulus.near (sol : Annulus G δ L h a R) {r : ℝ}
    (hr : centralRoot L < r) (ht : t ∈ Icc a 0)
    (hneg : ∀ s ≤ t, rhs G δ L h s r < 0) : R t ≤ r := by
  have hc := sol.cont.mono (Icc_subset_Icc le_rfl ht.2)
  have hd (s : ℝ) (hs : s ∈ Ico a t) := sol.right s ⟨hs.1, hs.2.trans_le ht.2⟩
  refine image_le_of_deriv_right_lt_deriv_boundary hc hd
    (B := fun _ => r) (B' := fun _ => 0) (sol.start.le.trans hr.le)
    (fun s => hasDerivAt_const s _) ?_ (right_mem_Icc.mpr ht.1)
  intro s hs he
  rw [he]
  exact hneg s hs.2.le

/-- Scaling a solution by any factor greater than 1 gives a strict upper
barrier. The linear part cancels, including the logarithmic derivative. -/
private theorem rhs_scale (H : FluxData G δ L h) {k : ℝ} (hk : 1 < k)
    (ht : t ≤ 0) (r : ℝ) : rhs G δ L h t (k*r) < k * rhs G δ L h t r := by
  have hl := H.order
  have hg := H.gpos t
  have hs := Real.sqrt_pos.mpr (H.hpos ht)
  have hk0 := zero_lt_one.trans hk
  have hk1 := sub_pos.mpr hk
  have hp : 0 < (1 + regularG G δ t) * (k-1) *
      (L / Real.sqrt (h t) + k * (Real.sqrt (h t))^3 * r^2) := by positivity
  unfold rhs reaction
  linarith only [hp]

private theorem scale_bound (H : FluxData G δ L h) (hR : Annulus G δ L h a R)
    (hS : Annulus G δ L h b S) {k T : ℝ} (hk : 1 < k) (ha : a ≤ T) (hb : b ≤ T)
    (hs : R T ≤ k * S T) (ht : t ∈ Icc T 0) : R t ≤ k * S t := by
  have hc := hR.cont.mono (Icc_subset_Icc ha le_rfl)
  have hd (s : ℝ) (hu : s ∈ Ico T 0) := hR.right s ⟨ha.trans hu.1, hu.2⟩
  have hc' : ContinuousOn (fun s => k * S s) (Icc T 0) :=
    continuousOn_const.mul (hS.cont.mono (Icc_subset_Icc hb le_rfl))
  have hd' (s : ℝ) (hu : s ∈ Ico T 0) := (hS.right s ⟨hb.trans hu.1, hu.2⟩).const_mul k
  refine image_le_of_deriv_right_lt_deriv_boundary' hc hd hs hc' hd' ?_ ht
  intro s hu he
  rw [he]
  exact rhs_scale H hk hu.2.le _

private def Family (G δ L : ℝ) (h : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ≤ 0, Annulus G δ L h a (F a)

private theorem family_exists (H : FluxData G δ L h) : ∃ F, Family G δ L h F := by
  have he (a : ℝ) : ∃ R, a ≤ 0 → Annulus G δ L h a R := by
    by_cases ha : a ≤ 0
    · obtain ⟨R, hR⟩ := annulus_exists H ha
      exact ⟨R, fun _ => hR⟩
    exact ⟨fun _ => 0, fun h => False.elim (ha h)⟩
  choose F hF using he
  exact ⟨F, hF⟩

variable {F : ℝ → ℝ → ℝ}

/-- Contraction in the relative difference gives uniform Cauchy convergence
on every annulus, including the surface. -/
private theorem family_cauchy (H : FluxData G δ L h) (hF : Family G δ L h F)
    (ht : t ≤ 0) : UniformCauchySeqOn F atBot (Icc t 0) := by
  intro s hs
  obtain ⟨ε, hε, hclose⟩ := Metric.mem_uniformity_dist.mp hs
  let k := 1 + (ε/2)/ceiling G L
  have hK := H.Kpos
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hc := centralRoot_pos H.order
  have hr : centralRoot L < k * centralRoot L := lt_mul_of_one_lt_left hc hk
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((H.near hr).and (eventually_le_atBot t))
  have hTt := (hT T le_rfl).2
  have hT0 := hTt.trans ht
  have hpair (a b : ℝ) (ha : a ≤ T) (hb : b ≤ T)
      (u : ℝ) (hu : u ∈ Icc t 0) : F a u - F b u < ε := by
    have hA := hF a (ha.trans hT0)
    have hB := hF b (hb.trans hT0)
    have hs := hA.near hr ⟨ha, hT0⟩ (fun u hu => (hT u hu).1)
    have hi := hs.trans (mul_le_mul_of_nonneg_left (hB.bounds T ⟨hb, hT0⟩).1
      (zero_lt_one.trans hk).le)
    have htu : T ≤ u := hTt.trans hu.1
    have hmul := scale_bound H hA hB hk ha hb hi ⟨htu, hu.2⟩
    have hh := (hB.bounds u ⟨hb.trans htu, hu.2⟩).2
    have hsmall := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hk.le)
    have he : (k-1) * ceiling G L = ε/2 := by
      unfold k
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hK.ne']
    linarith only [hε, hmul, hsmall, he]
  refine eventually_prod_iff.mpr ⟨_, eventually_le_atBot T, _, eventually_le_atBot T, ?_⟩
  intro a ha b hb u hu
  apply hclose
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hpair b a hb ha u hu], hpair a b ha hb u hu⟩

private def limitRatio (F : ℝ → ℝ → ℝ) (t : ℝ) := limUnder atBot (fun a => F a t)

private theorem ratio_limit (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t ≤ 0) :
    Tendsto (fun a => F a t) atBot (𝓝 (limitRatio F t)) :=
  ((family_cauchy H hF ht).cauchy_map (left_mem_Icc.mpr ht)).le_nhds_lim

private theorem ratio_uniform (H : FluxData G δ L h) (hF : Family G δ L h F) (ha : a ≤ 0) :
    TendstoUniformlyOn F (limitRatio F) atBot (Icc a 0) :=
  (family_cauchy H hF ha).tendstoUniformlyOn_of_tendsto
    (fun _ ht => ratio_limit H hF ht.2)

private theorem ratio_bounds (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t ≤ 0) :
    limitRatio F t ∈ Icc (centralRoot L) (ceiling G L) := by
  apply isClosed_Icc.mem_of_tendsto (ratio_limit H hF ht)
  filter_upwards [eventually_le_atBot t] with a ha
  exact (hF a (ha.trans ht)).bounds t ⟨ha, ht⟩

private theorem ratio_centre (H : FluxData G δ L h) (hF : Family G δ L h F) :
    Tendsto (limitRatio F) atBot (𝓝 (centralRoot L)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr : centralRoot L < centralRoot L + ε/2 := lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨T, hT⟩ := eventually_atBot.1 (H.near hr)
  filter_upwards [eventually_le_atBot T, eventually_le_atBot 0] with t ht ht0
  have hu : limitRatio F t ≤ centralRoot L + ε/2 := by
    apply le_of_tendsto (ratio_limit H hF ht0)
    filter_upwards [eventually_le_atBot t] with a ha
    exact (hF a (ha.trans ht0)).near hr ⟨ha, ht0⟩ (fun _ hs => hT _ (hs.trans ht))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ratio_bounds H hF ht0).1)]
  linarith

private theorem ratio_cont (H : FluxData G δ L h) (hF : Family G δ L h F) :
    ContinuousOn (limitRatio F) (Iic 0) := by
  intro t ht
  have ha : t - 1 < t := by linarith
  have ht0 : t ≤ 0 := ht
  have h0 := ha.le.trans ht0
  have hc : ContinuousOn (limitRatio F) (Icc (t-1) 0) := by
    apply (ratio_uniform H hF h0).continuousOn
    apply Eventually.frequently
    filter_upwards [eventually_le_atBot (t-1)] with a hle
    exact (hF a (hle.trans h0)).cont.mono (Icc_subset_Icc hle le_rfl)
  apply (hc t ⟨ha.le, ht0⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem_nhdsWithin (Iic 0) (Ici_mem_nhds ha)) (by
    intro x hx
    exact ⟨hx.2, hx.1⟩)

private theorem rhs_uniform (H : FluxData G δ L h) (hF : Family G δ L h F) (ha : a ≤ 0) :
    TendstoUniformlyOn (fun b t => clipped G δ L h t (F b t))
      (fun t => clipped G δ L h t (limitRatio F t)) atBot (Ioo a 0) := by
  obtain ⟨K, hK⟩ := clipped_lip H a
  have hc := ratio_uniform H hF ha
  rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
  intro ε hε
  have hk : 0 < (K : ℝ) + 1 := by positivity
  filter_upwards [hc (ε / (K + 1)) (div_pos hε hk)] with b hb t ht
  have ht' := Ioo_subset_Icc_self ht
  apply lt_of_le_of_lt ((hK t ht').dist_le_mul _ _)
  have he := (lt_div_iff₀ hk).mp (hb t ht')
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt he

private theorem ratio_deriv (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t < 0) :
    HasDerivAt (limitRatio F) (rhs G δ L h t (limitRatio F t)) t := by
  have ha : t-1 < t := by linarith
  have ha0 := ha.le.trans ht.le
  have hc := centralRoot_pos H.order
  have hd : ∀ᶠ b in atBot, ∀ s ∈ Ioo (t-1) 0,
      HasDerivAt (F b) (clipped G δ L h s (F b s)) s := by
    filter_upwards [eventually_le_atBot (t-1)] with b hb s hs
    have sol := hF b (hb.trans ha0)
    have hbs := hb.trans_lt hs.1
    have hm := sol.bounds s ⟨hbs.le, hs.2.le⟩
    have hmem : F b s ∈ Icc 0 (ceiling G L) := ⟨hc.le.trans hm.1, hm.2⟩
    unfold clipped
    rw [clip_eq hmem]
    exact (sol.ode s ⟨hbs.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hbs hs.2)
  have he := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (rhs_uniform H hF ha0) hd (fun _ hs => ratio_limit H hF hs.2.le) ⟨ha, ht⟩
  have hm := ratio_bounds H hF ht.le
  have hmem : limitRatio F t ∈ Icc 0 (ceiling G L) := ⟨hc.le.trans hm.1, hm.2⟩
  unfold clipped at he
  rwa [clip_eq hmem] at he

private theorem ratio_ode (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t ≤ 0) :
    HasDerivWithinAt (limitRatio F) (rhs G δ L h t (limitRatio F t)) (Iic 0) t := by
  rcases ht.eq_or_lt with he | hlt
  · subst t
    have hu : ContinuousOn (fun t => rhs G δ L h t (limitRatio F t)) (Icc (-1) 0) := by
      have hm : MapsTo (fun t => (t, limitRatio F t)) (Icc (-1) 0)
          (Icc (-1) 0 ×ˢ Icc 0 (ceiling G L)) := by
        intro s hs
        have hR := ratio_bounds H hF hs.2
        exact ⟨hs, (centralRoot_pos H.order).le.trans hR.1, hR.2⟩
      have hp := continuousOn_id.prodMk ((ratio_cont H hF).mono
        (show Icc (-1 : ℝ) 0 ⊆ Iic 0 from Icc_subset_Iic_self))
      have hx := (rhs_continuous H (-1) (ceiling G L)).comp hp hm
      simpa only [Function.comp_def, id_eq] using hx
    have hd : DifferentiableOn ℝ (limitRatio F) (Iio 0) :=
      fun s hs => (ratio_deriv H hF hs).differentiableAt.differentiableWithinAt
    apply hasDerivWithinAt_Iic_of_tendsto_deriv hd
      ((ratio_cont H hF 0 (mem_Iic.mpr le_rfl)).mono Iio_subset_Iic_self) self_mem_nhdsWithin
    have hl := (hu 0 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))
    exact hl.congr' (eventually_of_mem self_mem_nhdsWithin
      (fun s hs => (ratio_deriv H hF hs).deriv.symm))
  exact (ratio_deriv H hF hlt).hasDerivWithinAt

private def physical (G δ : ℝ) (R : ℝ → ℝ) (t : ℝ) := R t * x (regularG G δ t)

private theorem physical_ode (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t ≤ 0) :
    HasDerivWithinAt (physical G δ (limitRatio F))
      (rate L (regularG G δ t) (h t) (physical G δ (limitRatio F) t)) (Iic 0) t := by
  have he := (ratio_ode H hF ht).fun_mul
    (derivative_x H.pos H.smoothing t).hasDerivWithinAt
  have hx := x_pos (H.gpos t)
  have hs := Real.sqrt_pos.mpr (H.hpos ht)
  unfold physical
  convert! he using 1
  unfold rate rhs reaction
  field_simp
  ring

private theorem x_below (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    x (regularG G δ t) < x G := by
  obtain ⟨hl, hu⟩ := regularG_range hG hδ t
  have hr : regularG G δ t / (1 + regularG G δ t) < G / (1 + G) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  unfold x
  exact pow_lt_pow_left₀ hr (by positivity) (by decide)

private theorem physical_bounds (H : FluxData G δ L h) (hF : Family G δ L h F) (ht : t ≤ 0) :
    physical G δ (limitRatio F) t ∈ Ioo 0 (N (x G) L (h0 G)) := by
  have hm := ratio_bounds H hF ht
  have hx := x_pos (H.gpos t)
  have hp := (centralRoot_pos H.order).trans_le hm.1
  have hu := mul_lt_mul_of_pos_left (x_below H.pos H.smoothing t) H.Kpos
  have he : ceiling G L * x G = N (x G) L (h0 G) := div_mul_cancel₀ _ (x_pos H.pos).ne'
  rw [he] at hu
  exact ⟨mul_pos hp hx, (mul_le_mul_of_nonneg_right hm.2 hx.le).trans_lt hu⟩

private theorem physical_centre (H : FluxData G δ L h) (hF : Family G δ L h F) :
    Tendsto (fun t => (1 + regularG G δ t) * (Real.sqrt (h t))^3 *
      physical G δ (limitRatio F) t / x (regularG G δ t)) atBot (𝓝 (centralRoot L)) := by
  have hg := (regularG_centre G H.smoothing).const_add 1
  have hh := (H.bg.metric_centre H.pos H.cap H.smoothing).sqrt.pow 3
  have he := (hg.mul hh).mul (ratio_centre H hF)
  rw [add_zero, Real.sqrt_one, one_pow, mul_one, one_mul] at he
  apply he.congr'
  exact Eventually.of_forall fun t => by
    have hx := x_pos (H.gpos t)
    unfold physical
    field_simp

/-- A positive tidal flux with the central regular root, differentiable from
inside at the surface. The bound is the same `N(h₀)` as for the limiting
reference and is independent of the regularization parameter `δ`. -/
theorem Regular.tide_exists (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ U : ℝ → ℝ, Evolves L (regularG G δ) h U ∧
      (∀ t ≤ 0, U t ∈ Ioo 0 (N (x G) L (h0 G))) ∧
      (∀ t ≤ 0, HasDerivWithinAt U (rate L (regularG G δ t) (h t) (U t)) (Iic 0) t) ∧
      Tendsto (fun t => (1 + regularG G δ t) * (Real.sqrt (h t))^3 * U t /
        x (regularG G δ t)) atBot (𝓝 (centralRoot L)) := by
  have H : FluxData G δ L h := ⟨hG, hcap, hδ, hL, sol⟩
  obtain ⟨F, hF⟩ := family_exists H
  refine ⟨physical G δ (limitRatio F), ?_, fun _ ht => physical_bounds H hF ht,
    fun _ ht => physical_ode H hF ht, physical_centre H hF⟩
  exact ⟨fun _ ht => (physical_ode H hF ht).continuousWithinAt,
    fun _ ht => ((physical_ode H hF ht.le).hasDerivAt (Iic_mem_nhds ht)).hasDerivWithinAt⟩

/-- The input required by `surface_flux` for one regular background. -/
theorem Regular.flux_exists (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ U : ℝ → ℝ, Evolves L (regularG G δ) h U ∧
      ∀ t ≤ 0, U t ∈ Icc 0 (N (x G) L (h0 G)) := by
  obtain ⟨U, he, hb, _⟩ := sol.tide_exists hG hcap hδ hL
  exact ⟨U, he, fun t ht => Ioo_subset_Icc_self (hb t ht)⟩

end
end TidalGravity.Background
