import TidalGravity.Background
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Set MeasureTheory TidalGravity.Background
open scoped Topology
namespace TidalGravity.Family
noncomputable section

/-!
For t = log r ≤ 0 the inverse metric coefficient solves v' = a v - b
with prescribed terminal data. Finite interval integrals suffice to construct
one solution on the whole half-line, without any condition at minus infinity.
-/

private def prim (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, f s

private theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private def weight (a : ℝ → ℝ) (t : ℝ) := Real.exp (-prim a t)

private theorem weight_pos (a : ℝ → ℝ) (t : ℝ) : 0 < weight a t := Real.exp_pos _

private theorem weight_deriv {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (weight a) (weight a t * (-a t)) t := (prim_deriv ha t).neg.exp

private def solve (a b : ℝ → ℝ) (v t : ℝ) :=
  (v - prim (fun s => weight a s * b s) t) / weight a t

private theorem solve_zero (a b : ℝ → ℝ) (v : ℝ) : solve a b v 0 = v := by
  simp [solve, prim, weight]

private theorem solve_pos {a b : ℝ → ℝ} {v t : ℝ}
    (hv : 0 < v) (hb : ∀ s, 0 ≤ b s) (ht : t ≤ 0) : 0 < solve a b v t := by
  have hn : 0 ≤ ∫ s in t..0, weight a s * b s :=
    intervalIntegral.integral_nonneg ht (fun s _ => mul_nonneg (weight_pos a s).le (hb s))
  unfold solve prim
  rw [intervalIntegral.integral_symm]
  exact div_pos (by linarith) (weight_pos a t)

private theorem solve_deriv {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (v t : ℝ) : HasDerivAt (solve a b v) (a t * solve a b v t - b t) t := by
  have hw : Continuous (weight a) := continuous_iff_continuousAt.mpr fun s =>
    (weight_deriv ha s).continuousAt
  have c : Continuous (fun s => weight a s * b s) := hw.mul hb
  have hp := weight_pos a t
  convert! ((prim_deriv c t).const_sub v).div (weight_deriv ha t) hp.ne' using 1
  unfold solve
  field_simp
  ring

variable {G δ t : ℝ}

theorem continuous_g (G : ℝ) (hδ : 0 < δ) : Continuous (regularG G δ) := by
  unfold regularG
  fun_prop (disch := intro t; positivity)

private def recip (G δ : ℝ) :=
  solve (fun s => alpha (regularG G δ s)) (fun s => 2 * (1 + regularG G δ s))
    (hs (regularG G δ 0))⁻¹

/-- A single explicit witness for the regular background, at each positive δ. -/
def metric (G δ t : ℝ) : ℝ := (recip G δ t)⁻¹

private theorem recip_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < recip G δ t := by
  obtain ⟨hg,hu⟩ := regularG_range hG hδ 0
  have hspos := (h0_pos hg (hu.le.trans hcap)).trans (h0_lt_hs hg)
  apply solve_pos (inv_pos.mpr hspos) _ ht
  intro s
  have h := (regularG_range hG hδ s).1
  positivity

private theorem recip_deriv (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (recip G δ) (linear (regularG G δ t) (recip G δ t)) t := by
  have hc := continuous_g G hδ
  have ha : Continuous (fun s => alpha (regularG G δ s)) := by
    have hg (s : ℝ) := (regularG_range hG hδ s).1
    unfold alpha h0 TidalGravity.Limit.x
    fun_prop (disch := intro s; have := hg s; positivity)
  have hb : Continuous (fun s => 2 * (1 + regularG G δ s)) := by fun_prop
  convert! solve_deriv ha hb (hs (regularG G δ 0))⁻¹ t using 1
  change linear _ _ = alpha _ * recip G δ t - _
  unfold linear alpha
  ring

theorem metric_regular (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    Regular G δ (metric G δ) := by
  constructor
  · simp only [metric, recip, solve_zero, inv_inv]
  · intro s hs
    have hp := recip_pos hG hcap hδ hs
    apply HasDerivAt.hasDerivWithinAt
    convert! (recip_deriv hG hδ s).inv hp.ne' using 1
    unfold metric geomRate linear
    field_simp
    ring

theorem exists_regular (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, Regular G δ h := ⟨metric G δ, metric_regular hG hcap hδ⟩

theorem regular_family (hG : 0 < G) (hcap : G ≤ 2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Regular G δ (metric G δ) := by
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact pos.mono fun _ hδ => metric_regular hG hcap hδ

/-! ## Fluid reconstruction in the same log-radius coordinate -/

def k (G : ℝ) : ℝ := 2/G - 1

def gRate (G g : ℝ) : ℝ := 2*g*(1-g/G)

def f (G δ t : ℝ) : ℝ := recip G δ t / (1 + regularG G δ t)^2

def u (G δ t : ℝ) : ℝ := (1 - f G δ t)/2

def P (G δ t : ℝ) : ℝ := regularG G δ t * f G δ t - u G δ t

def gap (G δ t : ℝ) : ℝ :=
  1 - (1 + k G * (regularG G δ t)^2) * f G δ t

def uRate (G δ t : ℝ) : ℝ := gap G δ t / (1 + regularG G δ t)

def E (G δ t : ℝ) : ℝ := u G δ t + uRate G δ t

theorem k_nonneg (hG : 0 < G) (hcap : G ≤ 2) : 0 ≤ k G :=
  sub_nonneg.mpr ((le_div_iff₀ hG).mpr (by simpa using hcap))

theorem gRate_pos (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    0 < gRate G (regularG G δ t) := by
  obtain ⟨hg,hu⟩ := regularG_range hG hδ t
  exact mul_pos (mul_pos (by norm_num) hg) (sub_pos.mpr ((div_lt_one hG).mpr hu))

theorem g_deriv (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (regularG G δ) (gRate G (regularG G δ t)) t := by
  have he := ((hasDerivAt_id' t).const_mul 2).exp
  have hp : 0 < δ + Real.exp (2*t) := by positivity
  convert! (he.const_mul G).div (he.const_add δ) hp.ne' using 1
  unfold gRate regularG
  field_simp

theorem f_eq (G δ t : ℝ) :
    f G δ t = 1 / (metric G δ t * (1 + regularG G δ t)^2) := by
  simp only [f, metric, mul_inv, inv_inv, div_eq_mul_inv, one_mul]

theorem f_surface (hG : 0 < G) (hδ : 0 < δ) :
    f G δ 0 = 1 / (1 + 2 * regularG G δ 0) := by
  have hg := (regularG_range hG hδ 0).1
  simp only [f, recip, solve_zero, hs, TidalGravity.Limit.x]
  rw [← one_div, div_div]
  congr 1
  field_simp
  ring

theorem f_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < f G δ t := by
  have hv := recip_pos hG hcap hδ ht
  have hg := (regularG_range hG hδ t).1
  unfold f
  positivity

theorem f_deriv (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (f G δ) (-2 * uRate G δ t) t := by
  have hg := (regularG_range hG hδ t).1
  have hn : (1 + regularG G δ t)^2 ≠ 0 := by positivity
  convert! (recip_deriv hG hδ t).div (((g_deriv hG hδ t).const_add 1).pow 2) hn using 1
  simp only [Pi.pow_apply]
  unfold uRate gap f linear h0 TidalGravity.Limit.x gRate k
  norm_num
  field_simp
  ring

theorem u_deriv (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (u G δ) (uRate G δ t) t := by
  convert! ((f_deriv hG hδ t).const_sub 1).div_const 2 using 1
  ring

theorem P_deriv (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (P G δ) (2 * P G δ t - regularG G δ t * (E G δ t + P G δ t)) t := by
  have hg := (regularG_range hG hδ t).1
  convert! ((g_deriv hG hδ t).fun_mul (f_deriv hG hδ t)).fun_sub
    (u_deriv hG hδ t) using 1
  unfold P E u uRate gap k gRate
  field_simp
  ring

theorem P_surface (hG : 0 < G) (hδ : 0 < δ) : P G δ 0 = 0 := by
  have hg := (regularG_range hG hδ 0).1
  unfold P u
  rw [f_surface hG hδ]
  field_simp
  ring

private theorem weighted_antitone {a y : ℝ → ℝ} (ha : Continuous a)
    (rate : ∀ t ≤ 0, ∃ d : ℝ, HasDerivAt y d t ∧ d ≤ a t * y t) :
    AntitoneOn (fun s => weight a s * y s) (Iic 0) := by
  let v (s : ℝ) := weight a s * y s
  have der (s : ℝ) (hs : s ≤ 0) : ∃ d : ℝ, HasDerivAt v d s ∧ d ≤ 0 := by
    obtain ⟨d,hd,le⟩ := rate s hs
    refine ⟨_,(weight_deriv ha s).fun_mul hd, ?_⟩
    linarith [mul_le_mul_of_nonneg_left le (weight_pos a s).le]
  have hc : ContinuousOn v (Iic 0) := by
    intro s hs
    obtain ⟨_,hd,_⟩ := der s hs
    exact hd.continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Iic _) hc
  · intro s hs
    obtain ⟨_,hd,_⟩ := der s (mem_Iic.mp (interior_subset hs))
    exact hd.differentiableAt.differentiableWithinAt
  · intro s hs
    obtain ⟨_,hd,le⟩ := der s (mem_Iic.mp (interior_subset hs))
    exact hd.deriv.symm ▸ le

private def coeff (G δ t : ℝ) : ℝ :=
  2 * (1 + k G * (regularG G δ t)^2) / (1 + regularG G δ t)

private theorem gap_surface (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    0 < gap G δ 0 := by
  obtain ⟨hg,hu⟩ := regularG_range hG hδ 0
  have hk : k G * G = 2 - G := by unfold k; field_simp
  have hp : k G * regularG G δ 0 < 2 := by
    linarith [mul_le_mul_of_nonneg_left hu.le (k_nonneg hG hcap)]
  unfold gap
  rw [f_surface hG hδ, ← mul_div_assoc, mul_one, sub_pos,
    div_lt_one (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hp hg]

/-- At the endpoint G = 2 the forcing vanishes identically.
The positive terminal gap still propagates strictly. -/
theorem gap_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < gap G δ t := by
  have hg (s : ℝ) := (regularG_range hG hδ s).1
  have hc : Continuous (coeff G δ) := by
    have hg' := continuous_g G hδ
    unfold coeff
    fun_prop (disch := intro s; have := hg s; positivity)
  have ant : AntitoneOn (fun s => weight (coeff G δ) s * gap G δ s) (Iic 0) := by
    apply weighted_antitone hc
    intro s hs
    have d := (((((g_deriv hG hδ s).pow 2).const_mul (k G)).const_add 1).fun_mul
      (f_deriv hG hδ s)).const_sub 1
    refine ⟨_,d,?_⟩
    have good : 0 ≤ k G * (2 * regularG G δ s * gRate G (regularG G δ s)) * f G δ s :=
      mul_nonneg (mul_nonneg (k_nonneg hG hcap)
        (mul_nonneg (by have := hg s; positivity) (gRate_pos hG hδ s).le))
          (f_pos hG hcap hδ hs).le
    simp only [Pi.pow_apply]
    norm_num
    unfold uRate coeff
    simp only [div_eq_mul_inv]
    linarith
  have p := mul_pos (weight_pos (coeff G δ) 0) (gap_surface hG hcap hδ)
  exact pos_of_mul_pos_right (p.trans_le (ant (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht)) (weight_pos _ _).le

theorem f_bounds (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < f G δ t ∧ f G δ t < 1 / (1 + k G * (regularG G δ t)^2) ∧
      1 / (1 + k G * (regularG G δ t)^2) ≤ 1 := by
  have hk := k_nonneg hG hcap
  have hd : 0 < 1 + k G * (regularG G δ t)^2 := by positivity
  have pos := gap_pos hG hcap hδ ht
  unfold gap at pos
  refine ⟨f_pos hG hcap hδ ht, (lt_div_iff₀ hd).mpr (by linarith), ?_⟩
  apply (div_le_one hd).mpr
  exact le_add_of_nonneg_right (by positivity)

theorem u_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < u G δ t := by
  obtain ⟨_,h₁,h₂⟩ := f_bounds hG hcap hδ ht
  exact half_pos (sub_pos.mpr (h₁.trans_le h₂))

theorem uRate_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < uRate G δ t := by
  have hg := (regularG_range hG hδ t).1
  exact div_pos (gap_pos hG hcap hδ ht) (by positivity)

theorem E_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < E G δ t := add_pos (u_pos hG hcap hδ ht) (uRate_pos hG hcap hδ ht)

/-- Pressure with the common factor 4π, after division by r². -/
def pressure (G δ t : ℝ) : ℝ := P G δ t / Real.exp (2*t)

theorem pressure_decreases (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    StrictAntiOn (pressure G δ) (Iic 0) := by
  have der (s : ℝ) (hs : s ≤ 0) : ∃ d : ℝ, HasDerivAt (pressure G δ) d s ∧ d < 0 := by
    have hg := (regularG_range hG hδ s).1
    have hp : 0 < E G δ s + P G δ s := by
      unfold E P
      linarith [uRate_pos hG hcap hδ hs, mul_pos hg (f_pos hG hcap hδ hs)]
    have he := ((hasDerivAt_id' s).const_mul 2).exp
    have hpos := Real.exp_pos (2*s)
    refine ⟨_,(P_deriv hG hδ s).div he hpos.ne', div_neg_of_neg_of_pos ?_ (by positivity)⟩
    linarith [mul_pos (mul_pos hg hp) hpos]
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · intro s hs
    obtain ⟨_,hd,_⟩ := der s hs
    exact hd.continuousAt.continuousWithinAt
  · intro s hs
    obtain ⟨_,hd,lt⟩ := der s (mem_Iic.mp (interior_subset hs))
    exact hd.deriv.symm ▸ lt

theorem P_pos (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t < 0) :
    0 < P G δ t := by
  have h := pressure_decreases hG hcap hδ (mem_Iic.mpr ht.le) (mem_Iic.mpr le_rfl) ht
  unfold pressure at h
  rw [P_surface hG hδ, zero_div] at h
  exact (div_pos_iff_of_pos_right (Real.exp_pos _)).mp h

/-! ## Finite central limits

Dividing u and P by exp(2t) gives the scaled mean density and pressure.
Both decrease outwards. Their sum is bounded by G/δ, and the density
limit follows from the mass equation.
-/

def mean (G δ t : ℝ) : ℝ := u G δ t / Real.exp (2*t)

def density (G δ t : ℝ) : ℝ := E G δ t / Real.exp (2*t)

private theorem uRate_eq (G δ t : ℝ) :
    uRate G δ t =
      (2 * u G δ t - k G * (regularG G δ t)^2 * f G δ t) / (1 + regularG G δ t) := by
  unfold uRate gap u
  ring

theorem mean_decreases (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    StrictAntiOn (mean G δ) (Iic 0) := by
  have der (s : ℝ) (hs : s ≤ 0) : ∃ d : ℝ, HasDerivAt (mean G δ) d s ∧ d < 0 := by
    have hg := (regularG_range hG hδ s).1
    have hp : uRate G δ s < 2 * u G δ s := by
      rw [uRate_eq, div_lt_iff₀ (by positivity)]
      have hk := k_nonneg hG hcap
      have hf := f_pos hG hcap hδ hs
      have good : 0 ≤ k G * (regularG G δ s)^2 * f G δ s := by positivity
      linarith [mul_pos (u_pos hG hcap hδ hs) hg]
    have he := ((hasDerivAt_id' s).const_mul 2).exp
    have hpos := Real.exp_pos (2*s)
    refine ⟨_,(u_deriv hG hδ s).div he hpos.ne', div_neg_of_neg_of_pos ?_ (by positivity)⟩
    linarith [mul_lt_mul_of_pos_right hp hpos]
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · intro s hs
    obtain ⟨_,hd,_⟩ := der s hs
    exact hd.continuousAt.continuousWithinAt
  · intro s hs
    obtain ⟨_,hd,lt⟩ := der s (mem_Iic.mp (interior_subset hs))
    exact hd.deriv.symm ▸ lt

private theorem mean_pressure (G δ t : ℝ) :
    mean G δ t + pressure G δ t = G / (δ + Real.exp (2*t)) * f G δ t := by
  have hp := Real.exp_pos (2*t)
  unfold mean pressure P regularG
  rw [← add_div]
  simp only [add_sub_cancel]
  field_simp

private theorem bounded (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    mean G δ t ≤ G/δ ∧ pressure G δ t ≤ G/δ := by
  obtain ⟨hf,h₁,h₂⟩ := f_bounds hG hcap hδ ht
  have sum : mean G δ t + pressure G δ t ≤ G/δ := by
    rw [mean_pressure]
    apply (mul_le_of_le_one_right (by positivity) (h₁.le.trans h₂)).trans
    exact div_le_div_of_nonneg_left hG.le hδ (le_add_of_nonneg_right (by positivity))
  have p := (pressure_decreases hG hcap hδ).antitoneOn
    (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  have p0 : pressure G δ 0 = 0 := by simp [pressure, P_surface hG hδ]
  have mu : 0 < mean G δ t := div_pos (u_pos hG hcap hδ ht) (Real.exp_pos _)
  constructor <;> linarith

private theorem bounded_limit {y : ℝ → ℝ} {M : ℝ} (anti : AntitoneOn y (Iic 0))
    (top : ∀ t ≤ 0, y t ≤ M) (pos : 0 < y (-1)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto y atBot (𝓝 c) := by
  let z (s : ℝ) := y (min s 0)
  have ant : Antitone z := fun i j hij =>
    anti (mem_Iic.mpr (min_le_right i 0)) (mem_Iic.mpr (min_le_right j 0))
      (min_le_min_right 0 hij)
  have hb : BddAbove (range z) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact top _ (min_le_right s 0)
  refine ⟨⨆ i, z i, ?_, (tendsto_atBot_ciSup ant hb).congr' ?_⟩
  · have hz : z (-1) = y (-1) := by simp [z]
    exact pos.trans_le (hz ▸ le_ciSup hb (-1))
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    exact congrArg y (min_eq_left hs)

private theorem density_eq (G δ t : ℝ) :
    density G δ t = mean G δ t +
      (2 * mean G δ t - k G * regularG G δ t * (mean G δ t + pressure G δ t)) /
        (1 + regularG G δ t) := by
  unfold density E mean pressure P
  rw [uRate_eq]
  simp only [div_eq_mul_inv]
  ring

/-- The nonzero central trace X is the limit of u/g. The physical density
and pressure in the last two limits include the common 4π factor. -/
theorem central_limits (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) :
    ∃ X ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun s => u G δ s / regularG G δ s) atBot (𝓝 X) ∧
      Tendsto (f G δ) atBot (𝓝 1) ∧
      Tendsto (density G δ) atBot (𝓝 (3*G*X/δ)) ∧
      Tendsto (pressure G δ) atBot (𝓝 (G*(1-X)/δ)) := by
  obtain ⟨μ,hμ,lμ⟩ := bounded_limit (mean_decreases hG hcap hδ).antitoneOn
    (fun s hs => (bounded hG hcap hδ hs).1)
    (div_pos (u_pos hG hcap hδ (by norm_num : (-1:ℝ) ≤ 0)) (Real.exp_pos _))
  obtain ⟨p,hp,lp⟩ := bounded_limit (pressure_decreases hG hcap hδ).antitoneOn
    (fun s hs => (bounded hG hcap hδ hs).2)
    (div_pos (P_pos hG hcap hδ (by norm_num : (-1:ℝ) < 0)) (Real.exp_pos _))
  have lr : Tendsto (fun s : ℝ => Real.exp (2*s)) atBot (𝓝 0) := by
    have dt : Tendsto (fun t : ℝ => 2*t) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
    exact Real.tendsto_exp_atBot.comp dt
  have lg : Tendsto (fun s => G / (δ + Real.exp (2*s))) atBot (𝓝 (G/δ)) := by
    simpa only [Pi.div_def, add_zero] using
      (tendsto_const_nhds (x := G)).div (lr.const_add δ) (by linarith)
  have lg0 : Tendsto (regularG G δ) atBot (𝓝 0) := by
    have step := ((lr.const_mul G).div (lr.const_add δ) (by linarith : δ + 0 ≠ 0))
    unfold regularG
    simpa only [Pi.div_def, mul_zero, zero_div] using step
  have lu : Tendsto (u G δ) atBot (𝓝 0) := by
    have step := (lμ.mul lr).congr' (f₂ := u G δ) (Eventually.of_forall fun s =>
      div_mul_cancel₀ _ (Real.exp_pos (2*s)).ne')
    simpa only [mul_zero] using step
  have lf : Tendsto (f G δ) atBot (𝓝 1) := by
    have step := ((lu.const_mul 2).const_sub 1).congr' (f₂ := f G δ)
      (Eventually.of_forall fun s => by unfold u; ring)
    simpa using step
  have sum : μ + p = G/δ := by
    have step := (lμ.add lp).congr' (f₂ := fun s => G / (δ + Real.exp (2*s)) * f G δ s)
      (Eventually.of_forall (mean_pressure G δ))
    simpa using tendsto_nhds_unique step (lg.mul lf)
  have ld : Tendsto (density G δ) atBot (𝓝 (3*μ)) := by
    have q := (lμ.const_mul 2).sub ((lg0.const_mul (k G)).mul (lμ.add lp))
    have step := (lμ.add (q.div (lg0.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0))).congr'
      (f₂ := density G δ) (Eventually.of_forall (fun s => (density_eq G δ s).symm))
    convert! step using 2
    ring
  have hg := div_pos hG hδ
  refine ⟨μ/(G/δ), ⟨div_pos hμ hg, (div_lt_one hg).mpr (by linarith)⟩,
    ?_, lf, ?_, ?_⟩
  · apply (lμ.div lg hg.ne').congr'
    exact Eventually.of_forall fun s => by
      simp only [Pi.div_apply, mean, regularG]
      have h := Real.exp_pos (2*s)
      field_simp
  · convert! ld using 2
    field_simp
  · convert! lp using 2
    rw [show p = G/δ - μ by linarith]
    field_simp

/-- The surface limit specialized to the constructed backgrounds.
Only the flux equations and their comparison bounds are inputs here. -/
theorem regular_flux_limit {L b N : ℝ} {V : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hG : 0 < G) (hcap : G ≤ 2) (hb : 0 < b)
    (ref : TidalGravity.Limit.Evolves L (fun _ => G) (hStar G) V)
    (bounds : ∀ s ≤ 0, V s ∈ Icc b N)
    (family : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      TidalGravity.Limit.Evolves L (regularG G δ) (metric G δ) (U δ) ∧
        ∀ s ≤ 0, U δ s ∈ Icc 0 N) :
    Tendsto (fun δ => U δ 0) (𝓝[>] 0) (𝓝 (V 0)) :=
  surface_flux hL hG hcap hb ref bounds (regular_family hG hcap) family

end
end TidalGravity.Family
