import TidalGravity.Family
import Mathlib.Analysis.Calculus.LHopital

/-!
# Strict subluminality of the regular comparison family

The independent variable is t = log r. The factors 4π in the pressure and
density cancel in their derivative ratio. The symbol u here denotes m/r,
as in Family. The interpolation variable in the two polynomials is
y = 1 - g/G = δ/(δ + exp(2t)).
-/

open Filter Set TidalGravity.Background TidalGravity.Family
open scoped Topology
namespace TidalGravity.SoundSpeed
noncomputable section

def V₀ (G y : ℝ) : ℝ :=
  (1-G)*(1+2*G) + (4-2*G+4*G^2)*y + 2*G*(1-G)*y^2

def V₁ (G y : ℝ) : ℝ :=
  (1-G)*(1+4*G) + (4*(1-G)^2+2*G^2)*y + 2*G*(1-G)*y^2

variable {G δ t y : ℝ}

theorem V₀_pos (hG : 0 < G) (hcap : G ≤ 1) (hy : 0 < y) : 0 < V₀ G y := by
  have hc : 0 ≤ 1 - G := sub_nonneg.mpr hcap
  have hm : 0 < 4 - 2*G + 4*G^2 := by nlinarith
  unfold V₀
  positivity

theorem V₁_pos (hG : 0 < G) (hcap : G ≤ 1) (hy : 0 < y) : 0 < V₁ G y := by
  have hc : 0 ≤ 1 - G := sub_nonneg.mpr hcap
  unfold V₁
  positivity

theorem E_rate (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    let g := regularG G δ t
    let a := gRate G g
    HasDerivAt (E G δ)
      (uRate G δ t + ((-(k G * (2*g*a) * f G δ t +
        (1 + k G * g^2) * (-2 * uRate G δ t))) * (1+g) - gap G δ t * a) / (1+g)^2) t := by
  have hg := (regularG_range hG hδ t).1
  have dg := g_deriv hG hδ t
  have dgap := ((((dg.fun_pow 2).const_mul (k G)).const_add 1).fun_mul
    (f_deriv hG hδ t)).const_sub 1
  have du := dgap.fun_div (dg.const_add 1) (show 1 + regularG G δ t ≠ 0 by positivity)
  apply ((u_deriv hG hδ t).fun_add du).congr_deriv
  dsimp only [gap]
  norm_num

/-- This is the polynomial certificate before removing the r² factors.
The quantities u and P are the two nonnegative weights. -/
theorem scaled_identity (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    let g := regularG G δ t
    let y := 1 - g/G
    2 * E G δ t - deriv (E G δ) t - g * (E G δ t + P G δ t) =
      2 * (g/G) * (u G δ t * V₀ G y + P G δ t * V₁ G y) / (1+g)^2 := by
  have hg := (regularG_range hG hδ t).1
  dsimp only
  rw [(E_rate hG hδ t).deriv]
  unfold E P u uRate gap k gRate V₀ V₁
  field_simp
  ring

theorem pressure_rate (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (pressure G δ)
      (-(regularG G δ t * (density G δ t + pressure G δ t))) t := by
  have de := ((hasDerivAt_id' t).const_mul 2).exp
  have hp := Real.exp_pos (2*t)
  apply ((P_deriv hG hδ t).fun_div de hp.ne').congr_deriv
  unfold pressure density
  field_simp
  ring

theorem density_rate (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (density G δ) ((deriv (E G δ) t - 2 * E G δ t) / Real.exp (2*t)) t := by
  have de := ((hasDerivAt_id' t).const_mul 2).exp
  have hp := Real.exp_pos (2*t)
  apply ((E_rate hG hδ t).differentiableAt.hasDerivAt.fun_div de hp.ne').congr_deriv
  field_simp

/-- Coefficient of g in the physical pressure-minus-density derivative. -/
def excess (G δ t : ℝ) : ℝ :=
  let g := regularG G δ t
  let y := 1 - g/G
  2 / G * (mean G δ t * V₀ G y + pressure G δ t * V₁ G y) / (1+g)^2

theorem derivative_gap (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    deriv (pressure G δ) t - deriv (density G δ) t = regularG G δ t * excess G δ t := by
  have hg := (regularG_range hG hδ t).1
  have hp := Real.exp_pos (2*t)
  rw [(pressure_rate hG hδ t).deriv, (density_rate hG hδ t).deriv]
  change -(regularG G δ t * (density G δ t + pressure G δ t)) -
    (deriv (E G δ) t - 2 * E G δ t) / Real.exp (2*t) = _
  unfold excess density pressure mean
  have h := scaled_identity hG hδ t
  dsimp only at h ⊢
  field_simp at h ⊢
  linarith only [h]

private theorem pressure_nonneg (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 ≤ pressure G δ t := by
  rcases ht.eq_or_lt with rfl | lt
  · simp [pressure, P_surface hG hδ]
  exact (div_pos (P_pos hG (by linarith) hδ lt) (Real.exp_pos _)).le

private theorem density_pos (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < density G δ t :=
  div_pos (E_pos hG (by linarith) hδ ht) (Real.exp_pos _)

theorem excess_pos (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < excess G δ t := by
  obtain ⟨hg,hu⟩ := regularG_range hG hδ t
  have hy : 0 < 1 - regularG G δ t/G := sub_pos.mpr ((div_lt_one hG).mpr hu)
  have hm : 0 < mean G δ t := div_pos (u_pos hG (by linarith) hδ ht) (Real.exp_pos _)
  have h₀ := mul_pos hm (V₀_pos hG hcap hy)
  have h₁ := mul_nonneg (pressure_nonneg hG hcap hδ ht) (V₁_pos hG hcap hy).le
  exact div_pos (mul_pos (by positivity) (add_pos_of_pos_of_nonneg h₀ h₁)) (by positivity)

/-- Strict derivative ordering at every positive radius, up to the surface. -/
theorem derivative_order (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    deriv (density G δ) t < deriv (pressure G δ) t ∧ deriv (pressure G δ) t < 0 := by
  have hg := (regularG_range hG hδ t).1
  constructor
  · apply sub_pos.mp
    rw [derivative_gap hG hδ]
    exact mul_pos hg (excess_pos hG hcap hδ ht)
  · rw [(pressure_rate hG hδ t).deriv]
    exact neg_neg_of_pos (mul_pos hg (add_pos_of_pos_of_nonneg (density_pos hG hcap hδ ht)
      (pressure_nonneg hG hcap hδ ht)))

/-- The adiabatic sound speed squared on the fluid profile. -/
def speedSq (G δ t : ℝ) : ℝ := deriv (pressure G δ) t / deriv (density G δ) t

theorem subluminal (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 < speedSq G δ t ∧ speedSq G δ t < 1 := by
  obtain ⟨hd,hp⟩ := derivative_order hG hcap hδ ht
  exact ⟨div_pos_of_neg_of_neg hp (hd.trans hp), (div_lt_one_of_neg (hd.trans hp)).mpr hd⟩

theorem density_decreases (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) :
    StrictAntiOn (density G δ) (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
    (fun s _ => (density_rate hG hδ s).continuousAt.continuousWithinAt)
  intro s hs
  obtain ⟨hd,hp⟩ := derivative_order hG hcap hδ (mem_Iic.mp (interior_subset hs))
  exact hd.trans hp

theorem difference_decreases (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) :
    StrictAntiOn (fun s => density G δ s - pressure G δ s) (Iic 0) := by
  have der (s : ℝ) :=
    (density_rate hG hδ s).differentiableAt.hasDerivAt.fun_sub
      (pressure_rate hG hδ s).differentiableAt.hasDerivAt
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
    (fun s _ => (der s).continuousAt.continuousWithinAt)
  intro s hs
  rw [(der s).deriv]
  exact sub_neg.mpr (derivative_order hG hcap hδ (mem_Iic.mp (interior_subset hs))).1

/-- On every density interval the reconstructed pressure is single-valued
and increases by strictly less than the density. -/
theorem secant_subluminal (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) {s : ℝ}
    (hst : s < t) (ht : t ≤ 0) :
    0 < (pressure G δ s - pressure G δ t) / (density G δ s - density G δ t) ∧
    (pressure G δ s - pressure G δ t) / (density G δ s - density G δ t) < 1 := by
  have hs' := mem_Iic.mpr (hst.le.trans ht)
  have ht' := mem_Iic.mpr ht
  have hd := sub_pos.mpr (density_decreases hG hcap hδ hs' ht' hst)
  have hp := sub_pos.mpr (pressure_decreases hG (by linarith) hδ hs' ht' hst)
  refine ⟨div_pos hp hd, (div_lt_one hd).mpr ?_⟩
  have h := difference_decreases hG hcap hδ hs' ht' hst
  dsimp only at h
  linarith

theorem dominant_energy (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    0 ≤ pressure G δ t ∧ pressure G δ t < density G δ t := by
  have h := (difference_decreases hG hcap hδ).antitoneOn
    (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  have surf : pressure G δ 0 = 0 := by simp [pressure, P_surface hG hδ]
  exact ⟨pressure_nonneg hG hcap hδ ht, by linarith [density_pos hG hcap hδ (le_refl 0)]⟩

/-- Cancel the vanishing field before taking the centre limit. -/
theorem speedSq_eq (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    speedSq G δ t = (density G δ t + pressure G δ t) /
      (density G δ t + pressure G δ t + excess G δ t) := by
  have hg := (regularG_range hG hδ t).1
  have hp := (pressure_rate hG hδ t).deriv
  have hd : deriv (density G δ) t =
      -(regularG G δ t * (density G δ t + pressure G δ t + excess G δ t)) := by
    linarith only [derivative_gap hG hδ t, hp]
  rw [speedSq, hd, hp, neg_div_neg_eq, mul_div_mul_left _ _ hg.ne']

/-- The central sound speed squared for a fixed regular member, where X is
the central trace of u/g. -/
def centralSq (G X : ℝ) : ℝ := G * (1 + 2*X) / (5 * (2 - G + 2*G*X))

theorem central_bounds {X : ℝ} (hG : 0 < G) (hcap : G ≤ 1) (hX : 0 < X) :
    0 < centralSq G X ∧ centralSq G X ≤ 1/5 := by
  have h : 0 < 2-G := by linarith
  unfold centralSq
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

private theorem field_limits (hG : 0 < G) (hδ : 0 < δ) {X : ℝ}
    (hX : Tendsto (fun s => u G δ s / regularG G δ s) atBot (𝓝 X)) :
    Tendsto (regularG G δ) atBot (𝓝 0) ∧ Tendsto (mean G δ) atBot (𝓝 (G*X/δ)) := by
  have lr : Tendsto (fun s : ℝ => Real.exp (2*s)) atBot (𝓝 0) := by
    have dt : Tendsto (fun t : ℝ => 2*t) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
    exact Real.tendsto_exp_atBot.comp dt
  have lc : Tendsto (fun s => G / (δ + Real.exp (2*s))) atBot (𝓝 (G/δ)) := by
    simpa only [Pi.div_def, add_zero] using
      (tendsto_const_nhds (x := G)).div (lr.const_add δ) (by linarith)
  constructor
  · have step := ((lr.const_mul G).div (lr.const_add δ) (by linarith : δ + 0 ≠ 0))
    unfold regularG
    simpa only [Pi.div_def, mul_zero, zero_div] using step
  · rw [show G*X/δ = G/δ*X by ring]
    apply (lc.mul hX).congr'
    exact Eventually.of_forall fun s => by
      unfold regularG mean
      have := Real.exp_pos (2*s)
      field_simp

private theorem excess_limit {X : ℝ} (hG : 0 < G) (hδ : 0 < δ)
    (hX : Tendsto (fun s => u G δ s / regularG G δ s) atBot (𝓝 X))
    (lp : Tendsto (pressure G δ) atBot (𝓝 (G*(1-X)/δ))) :
    Tendsto (excess G δ) atBot (𝓝 (2*(5-3*G+4*G*X)/δ)) := by
  obtain ⟨lg,lm⟩ := field_limits hG hδ hX
  have ly : Tendsto (fun s => 1 - regularG G δ s/G) atBot (𝓝 1) := by
    simpa using (lg.div_const G).const_sub 1
  have cv₀ : Continuous (V₀ G) := by unfold V₀; fun_prop
  have cv₁ : Continuous (V₁ G) := by unfold V₁; fun_prop
  have sum := (lm.mul (cv₀.continuousAt.tendsto.comp ly)).add
    (lp.mul (cv₁.continuousAt.tendsto.comp ly))
  have hd := (lg.const_add 1).pow 2
  have q := (sum.const_mul (2/G)).div hd (by norm_num : ((1 : ℝ) + 0)^2 ≠ 0)
  convert! q using 2
  unfold V₀ V₁
  field_simp
  ring

/-- At the centre, both radial derivatives vanish. Their ratio and the secant
from the central pressure-density pair converge to the same positive value. -/
theorem central_subluminal (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) :
    ∃ X ∈ Ioo (0:ℝ) 1,
      Tendsto (fun s => u G δ s / regularG G δ s) atBot (𝓝 X) ∧
      Tendsto (density G δ) atBot (𝓝 (3*G*X/δ)) ∧
      Tendsto (pressure G δ) atBot (𝓝 (G*(1-X)/δ)) ∧
      0 < centralSq G X ∧ centralSq G X ≤ 1/5 ∧
      Tendsto (speedSq G δ) atBot (𝓝 (centralSq G X)) ∧
      Tendsto (fun s => (pressure G δ s - G*(1-X)/δ) / (density G δ s - 3*G*X/δ))
        atBot (𝓝 (centralSq G X)) := by
  obtain ⟨X,hX,lX,_,ld,lp⟩ := central_limits hG (by linarith) hδ
  obtain ⟨lo,hi⟩ := central_bounds hG hcap hX.1
  refine ⟨X,hX,lX,ld,lp,lo,hi,?_⟩
  have ls : Tendsto (speedSq G δ) atBot (𝓝 (centralSq G X)) := by
    have lm := ld.add lp
    have le := excess_limit hG hδ lX lp
    have hd : 0 < 2-G := by linarith
    have hx := hX.1
    have hden : 3*G*X/δ + G*(1-X)/δ + 2*(5-3*G+4*G*X)/δ =
        5*(2-G+2*G*X)/δ := by ring
    have hn : 3*G*X/δ + G*(1-X)/δ + 2*(5-3*G+4*G*X)/δ ≠ 0 := by
      rw [hden]
      positivity
    have lr := lm.div (lm.add le) hn
    rw [hden, show 3*G*X/δ + G*(1-X)/δ = G*(1+2*X)/δ by ring,
      div_div_div_cancel_right₀ hδ.ne'] at lr
    exact lr.congr' (Eventually.of_forall fun s => (speedSq_eq hG hδ s).symm)
  refine ⟨ls, ?_⟩
  apply HasDerivAt.lhopital_zero_atBot_on_Iio (a := 0)
    (f' := deriv (pressure G δ)) (g' := deriv (density G δ))
    (fun s _ => (pressure_rate hG hδ s).differentiableAt.hasDerivAt.sub_const _)
    (fun s _ => (density_rate hG hδ s).differentiableAt.hasDerivAt.sub_const _)
    _ _ _ ls
  · intro s hs
    obtain ⟨d,p⟩ := derivative_order hG hcap hδ (mem_Iio.mp hs).le
    exact (d.trans p).ne
  · simpa only [sub_self] using lp.sub_const (G*(1-X)/δ)
  · simpa only [sub_self] using ld.sub_const (3*G*X/δ)

/-- For each interior radius, density parametrizes a neighborhood of its own value. -/
private theorem nearby_density (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t < 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 t) :
    ∀ᶠ ρ in 𝓝 (density G δ t), ∃ s ∈ S, s ≤ 0 ∧ density G δ s = ρ := by
  obtain ⟨l,r,ht',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hS (Iio_mem_nhds ht))
  obtain ⟨a,hal,hat⟩ := exists_between ht'.1
  obtain ⟨b,hbt,hbr⟩ := exists_between ht'.2
  have ha := (mem_Iio.mp (sub (show a ∈ Ioo l r from ⟨hal,hat.trans ht'.2⟩)).2).le
  have hb := (mem_Iio.mp (sub (show b ∈ Ioo l r from ⟨ht'.1.trans hbt,hbr⟩)).2).le
  have anti := density_decreases hG hcap hδ
  have le := anti (mem_Iic.mpr ht.le) (mem_Iic.mpr hb) hbt
  have ge := anti (mem_Iic.mpr ha) (mem_Iic.mpr ht.le) hat
  have cont : ContinuousOn (density G δ) (Icc a b) :=
    fun s _ => (density_rate hG hδ s).continuousAt.continuousWithinAt
  filter_upwards [Icc_mem_nhds le ge] with ρ hρ
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' (hat.trans hbt).le cont hρ
  exact ⟨s,(sub (Icc_subset_Ioo hal hbr hs)).1,hs.2.trans hb,eq⟩

/-- One pressure law for each regular member. Values away from its sampled
density range are arbitrary and have no physical significance. -/
def barotrope (G δ : ℝ) : ℝ → ℝ :=
  pressure G δ ∘ Function.invFunOn (density G δ) (Iic 0)

theorem barotrope_on_profile (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t ≤ 0) :
    barotrope G δ (density G δ t) = pressure G δ t :=
  congrArg (pressure G δ)
    ((density_decreases hG hcap hδ).injOn.leftInvOn_invFunOn (mem_Iic.mpr ht))

/-- The subluminal ratio is an actual derivative of pressure with respect
to density throughout the open fluid phase. -/
theorem barotrope_subluminal (hG : 0 < G) (hcap : G ≤ 1) (hδ : 0 < δ) (ht : t < 0) :
    HasDerivAt (barotrope G δ) (speedSq G δ t) (density G δ t) ∧
    0 < speedSq G δ t ∧ speedSq G δ t < 1 := by
  let R := Function.invFunOn (density G δ) (Iic 0)
  have left : ∀ s ≤ 0, R (density G δ s) = s :=
    fun _ hs => (density_decreases hG hcap hδ).injOn.leftInvOn_invFunOn (mem_Iic.mpr hs)
  have right : ∀ᶠ ρ in 𝓝 (density G δ t), density G δ (R ρ) = ρ := by
    filter_upwards [nearby_density hG hcap hδ ht univ_mem] with ρ hρ
    obtain ⟨s,_,hs,rfl⟩ := hρ
    rw [left s hs]
  have cont : ContinuousAt R (density G δ t) := by
    rw [continuousAt_def, left t ht.le]
    intro S hS
    change ∀ᶠ ρ in 𝓝 (density G δ t), R ρ ∈ S
    filter_upwards [nearby_density hG hcap hδ ht hS] with ρ hρ
    obtain ⟨s,hs,h0,rfl⟩ := hρ
    rwa [left s h0]
  have dd : HasDerivAt (density G δ) (deriv (density G δ) t) (R (density G δ t)) := by
    rw [left t ht.le]
    exact (density_rate hG hδ t).differentiableAt.hasDerivAt
  obtain ⟨hd,hp⟩ := derivative_order hG hcap hδ ht.le
  have inv := HasDerivAt.of_local_left_inverse cont dd (hd.trans hp).ne right
  refine ⟨?_, subluminal hG hcap hδ ht.le⟩
  rw [speedSq, div_eq_mul_inv]
  exact (pressure_rate hG hδ t).differentiableAt.hasDerivAt.comp_of_eq _
    inv (left t ht.le).symm

end
end TidalGravity.SoundSpeed
