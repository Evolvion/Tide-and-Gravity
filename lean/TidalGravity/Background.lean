import TidalGravity.Limit

/-!
# Annular background convergence

Time t is log radius, with the surface at t = 0. For the regularizing
family we assume only the geometric flow and its value at the surface.
The bounds on the solution follow by comparison going inwards.
The reciprocal metric coefficient solves a linear equation. Its rate
difference is damped when followed from the surface inwards.
-/

open Filter Set TidalGravity.Limit
open scoped Topology
namespace TidalGravity.Background
noncomputable section

def regularG (G δ t : ℝ) : ℝ := G * Real.exp (2*t) / (δ + Real.exp (2*t))

def h0 (G : ℝ) : ℝ := 1 - 2 * x G

def hs (G : ℝ) : ℝ := 1 - x G

def geomRate (g h : ℝ) : ℝ := 2 * (1 + g) * h * (h - h0 g)

/-- Natural one-sided derivative at the surface, and the ODE in the interior. -/
structure Regular (G δ : ℝ) (h : ℝ → ℝ) : Prop where
  surface : h 0 = hs (regularG G δ 0)
  ode : ∀ t ≤ 0, HasDerivWithinAt h (geomRate (regularG G δ t) (h t)) (Iic 0) t

variable {G δ t : ℝ}

theorem h0_pos (hG : 0 < G) (hcap : G ≤ 2) : 0 < h0 G := by
  have pos : 0 < G / (1 + G) := by positivity
  have bound : G / (1 + G) ≤ 2 / 3 :=
    (div_le_iff₀ (by positivity : 0 < 1 + G)).mpr (by linarith)
  unfold h0 x
  nlinarith

theorem h0_lt_hs (hG : 0 < G) : h0 G < hs G := by
  unfold h0 hs
  linarith [x_pos hG]

theorem hs_lt_one (hG : 0 < G) : hs G < 1 := by
  exact sub_lt_self _ (x_pos hG)

theorem regularG_range (hG : 0 < G) (hδ : 0 < δ) (t : ℝ) :
    regularG G δ t ∈ Ioo 0 G := by
  unfold regularG
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

private theorem h0_anti {g : ℝ} (pos : 0 < g) (lt : g < G) : h0 G < h0 g := by
  have hG := pos.trans lt
  have r : g / (1+g) < G / (1+G) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have rg : 0 < g / (1+g) := by positivity
  unfold h0 x
  nlinarith

/-- Linear equation for the reciprocal on the constant-G profile. -/
def linear (g v : ℝ) : ℝ := 2 * (1+g) * (h0 g * v - 1)

def alpha (G : ℝ) : ℝ := 2 * (1+G) * h0 G

def invStar (G t : ℝ) : ℝ :=
  (h0 G)⁻¹ + ((hs G)⁻¹ - (h0 G)⁻¹) * Real.exp (alpha G * t)

def hStar (G t : ℝ) : ℝ := (invStar G t)⁻¹

@[simp] theorem hStar_surface (G : ℝ) : hStar G 0 = hs G := by
  simp [hStar, invStar]

theorem alpha_pos (hG : 0 < G) (hcap : G ≤ 2) : 0 < alpha G := by
  have hp := h0_pos hG hcap
  unfold alpha
  positivity

theorem invStar_range (hG : 0 < G) (hcap : G ≤ 2) (ht : t ≤ 0) :
    invStar G t ∈ Ico (hs G)⁻¹ (h0 G)⁻¹ := by
  have neg : (hs G)⁻¹ - (h0 G)⁻¹ < 0 :=
    sub_neg.mpr ((inv_lt_inv₀ ((h0_pos hG hcap).trans (h0_lt_hs hG))
      (h0_pos hG hcap)).mpr (h0_lt_hs hG))
  have small := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (alpha_pos hG hcap).le ht)
  unfold invStar
  exact ⟨by linarith [mul_le_mul_of_nonpos_left small neg.le],
    by linarith [mul_neg_of_neg_of_pos neg (Real.exp_pos (alpha G * t))]⟩

private theorem invStar_pos (hG : 0 < G) (hcap : G ≤ 2) (ht : t ≤ 0) :
    0 < invStar G t :=
  (inv_pos.mpr ((h0_pos hG hcap).trans (h0_lt_hs hG))).trans_le
    (invStar_range hG hcap ht).1

theorem hStar_range (hG : 0 < G) (hcap : G ≤ 2) (ht : t ≤ 0) :
    hStar G t ∈ Ioc (h0 G) (hs G) := by
  obtain ⟨lo,hi⟩ := invStar_range hG hcap ht
  have vp := invStar_pos hG hcap ht
  have hp := h0_pos hG hcap
  unfold hStar
  constructor
  · simpa only [inv_inv] using
      (inv_lt_inv₀ (inv_pos.mpr hp) vp).mpr hi
  · simpa only [inv_inv] using
      (inv_le_inv₀ vp (inv_pos.mpr (hp.trans (h0_lt_hs hG)))).mpr lo

theorem hStar_interior (hG : 0 < G) (hcap : G ≤ 2) (ht : t < 0) :
    hStar G t ∈ Ioo (h0 G) (hs G) := by
  have hp := h0_pos hG hcap
  have hspos := hp.trans (h0_lt_hs hG)
  have neg : (hs G)⁻¹ - (h0 G)⁻¹ < 0 :=
    sub_neg.mpr ((inv_lt_inv₀ hspos hp).mpr (h0_lt_hs hG))
  have small := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (alpha_pos hG hcap) ht)
  have lower : (hs G)⁻¹ < invStar G t := by
    unfold invStar
    linarith [mul_lt_mul_of_neg_left small neg]
  refine ⟨(hStar_range hG hcap ht.le).1, ?_⟩
  unfold hStar
  simpa only [inv_inv] using
    (inv_lt_inv₀ (invStar_pos hG hcap ht.le) (inv_pos.mpr hspos)).mpr lower

theorem invStar_ode (hG : 0 < G) (hcap : G ≤ 2) (t : ℝ) :
    HasDerivAt (invStar G) (linear G (invStar G t)) t := by
  have hp := h0_pos hG hcap
  have de := ((hasDerivAt_id' t).const_mul (alpha G)).exp
  convert! (de.const_mul ((hs G)⁻¹ - (h0 G)⁻¹)).const_add (h0 G)⁻¹ using 1
  unfold linear invStar alpha
  field_simp
  ring

theorem hStar_ode (hG : 0 < G) (hcap : G ≤ 2) (ht : t ≤ 0) :
    HasDerivAt (hStar G) (geomRate G (hStar G t)) t := by
  have vp := invStar_pos hG hcap ht
  convert! (invStar_ode hG hcap t).inv vp.ne' using 1
  unfold hStar geomRate linear
  field_simp
  ring

theorem hStar_cont (hG : 0 < G) (hcap : G ≤ 2) : ContinuousOn (hStar G) (Iic 0) :=
  fun _ ht => (hStar_ode hG hcap ht).continuousAt.continuousWithinAt

theorem hStar_centre (hG : 0 < G) (hcap : G ≤ 2) :
    Tendsto (hStar G) atBot (𝓝 (h0 G)) := by
  have h : Tendsto (fun t : ℝ => alpha G * t) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (alpha_pos hG hcap)).mpr tendsto_id
  have lim : Tendsto (invStar G) atBot (𝓝 (h0 G)⁻¹) := by
    unfold invStar
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((Real.tendsto_exp_atBot.comp h).const_mul ((hs G)⁻¹ - (h0 G)⁻¹)).const_add (h0 G)⁻¹
  unfold hStar
  simpa only [inv_inv] using lim.inv₀ (inv_ne_zero (h0_pos hG hcap).ne')

/-- A constant barrier followed from the surface backwards to t. -/
private theorem inward_upper {f d : ℝ → ℝ} {C : ℝ} (ht : t ≤ 0)
    (ode : ∀ s ≤ 0, HasDerivWithinAt f (d s) (Iic 0) s)
    (start : f 0 ≤ C)
    (cross : ∀ s ∈ Icc t 0, f s = C → 0 < d s) : f t ≤ C := by
  have hc : ContinuousOn f (Iic 0) := fun s hs => (ode s hs).continuousWithinAt
  have cont : ContinuousOn (fun s => f (-s)) (Icc 0 (-t)) :=
    hc.comp (continuous_id.neg.continuousOn) (fun _ hs => neg_nonpos.mpr hs.1)
  have rhs (s : ℝ) (hs : s ∈ Ico 0 (-t)) :
      HasDerivWithinAt (fun u => f (-u)) (-d (-s)) (Ici s) s := by
    have hn : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Ici s) s :=
      (hasDerivAt_id' s).neg.hasDerivWithinAt
    have maps : MapsTo (fun u : ℝ => -u) (Ici s) (Iic 0) :=
      fun _ hu => neg_nonpos.mpr (hs.1.trans hu)
    simpa only [Function.comp_def, mul_neg_one] using
      (ode (-s) (neg_nonpos.mpr hs.1)).comp s hn maps
  have last : f (- -t) ≤ C := by
    apply image_le_of_deriv_right_lt_deriv_boundary cont rhs (B := fun _ => C)
      (B' := fun _ => 0) (by simpa using start) (fun s => hasDerivAt_const s C)
    · intro s hs hit
      exact neg_neg_of_pos (cross (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩ hit)
    · exact ⟨neg_nonneg.mpr ht, le_rfl⟩
  simpa using last

private theorem inward_lower {f d : ℝ → ℝ} {C : ℝ} (ht : t ≤ 0)
    (ode : ∀ s ≤ 0, HasDerivWithinAt f (d s) (Iic 0) s)
    (start : C ≤ f 0)
    (cross : ∀ s ∈ Icc t 0, f s = C → d s < 0) : C ≤ f t := by
  apply neg_le_neg_iff.mp
  apply inward_upper (f := -f) (d := -d) ht (fun s hs => (ode s hs).neg) (neg_le_neg start)
  intro s hs hit
  exact neg_pos.mpr (cross s hs (neg_injective hit))

/-- The uniform metric bounds follow from the regular flow alone. -/
theorem Regular.range {h : ℝ → ℝ} (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    h t ∈ Icc (h0 G) 1 := by
  have hg := regularG_range hG hδ
  have low (s : ℝ) := h0_anti (hg s).1 (hg s).2
  constructor
  · apply inward_lower ht sol.ode
    · rw [sol.surface]
      exact ((low 0).trans (h0_lt_hs (hg 0).1)).le
    · intro s _ hit
      unfold geomRate
      rw [hit]
      have hpos := (hg s).1
      have hp := h0_pos hG hcap
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (low s))
  · apply inward_upper ht sol.ode
    · rw [sol.surface]
      exact (hs_lt_one (hg 0).1).le
    · intro s _ hit
      unfold geomRate
      rw [hit]
      have hpos := (hg s).1
      have pos := (h0_lt_hs hpos).trans (hs_lt_one hpos)
      exact mul_pos (by positivity) (sub_pos.mpr pos)

theorem Regular.inverse_ode {h : ℝ → ℝ} (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) :
    HasDerivWithinAt (fun s => (h s)⁻¹) (linear (regularG G δ t) (h t)⁻¹) (Iic 0) t := by
  have hp := (h0_pos hG hcap).trans_le (sol.range hG hcap hδ ht).1
  convert! (sol.ode t ht).inv hp.ne' using 1
  unfold linear geomRate
  field_simp
  ring

/-- The prescribed lapse derivative converges uniformly on each fixed annulus. -/
theorem regularG_uniform (hG : 0 < G) (a : ℝ) :
    TendstoUniformlyOn (regularG G) (fun _ => G) (𝓝[>] 0) (Icc a 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε * Real.exp (2*a) / G :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [small, pos] with δ hsmall hδ
  intro t ht
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (regularG_range hG hδ t).2)]
  have he : Real.exp (2*a) ≤ Real.exp (2*t) :=
    Real.exp_le_exp.mpr (by linarith [ht.1])
  have hd : 0 < δ + Real.exp (2*t) := by positivity
  unfold regularG
  rw [sub_lt_comm, lt_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left he hε.le, (lt_div_iff₀ hG).mp hsmall,
    mul_pos hε hδ]

private theorem linear_uniform {N ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g v : ℝ, g ∈ Icc 0 G → v ∈ Icc 0 N →
      dist G g < η → |linear g v - linear G v| < ε := by
  let box := Icc (0 : ℝ) G ×ˢ Icc (0 : ℝ) N
  let F : ℝ × ℝ → ℝ := fun y => linear y.1 y.2
  have hc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn F box := by
    intro y hy
    have hg : 0 ≤ y.1 := hy.1.1
    apply ContinuousAt.continuousWithinAt
    unfold F linear h0 x
    fun_prop (disch := positivity)
  obtain ⟨η, hp, close⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨η, hp, ?_⟩
  intro g v hg hv hnear
  have ht : dist (g,v) (G,v) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [dist_comm] using hnear, by simpa using hp⟩
  have hG : G ∈ Icc 0 G := ⟨hg.1.trans hg.2, le_rfl⟩
  simpa only [F, Real.dist_eq] using close (g,v) ⟨hg,hv⟩ (G,v) ⟨hG,hv⟩ ht

private theorem alpha_bound (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (s : ℝ) :
    h0 G ≤ alpha (regularG G δ s) := by
  obtain ⟨hg,hg'⟩ := regularG_range hG hδ s
  have hp := h0_pos hG hcap
  have hm := h0_anti hg hg'
  unfold alpha
  nlinarith

/-- Inward damping of the reciprocal. The forcing only tests the linear
coefficient perturbation along the known limiting profile. -/
theorem Regular.inverse_bound {h : ℝ → ℝ} {ε : ℝ} (sol : Regular G δ h)
    (hG : 0 < G) (hcap : G ≤ 2) (hδ : 0 < δ) (ht : t ≤ 0) (hε : 0 < ε)
    (terminal : |(h 0)⁻¹ - invStar G 0| ≤ ε)
    (forcing : ∀ s ∈ Icc t 0,
      |linear (regularG G δ s) (invStar G s) - linear G (invStar G s)| < h0 G * ε) :
    |(h t)⁻¹ - invStar G t| ≤ ε := by
  let w (s : ℝ) := (h s)⁻¹ - invStar G s
  let d (s : ℝ) := linear (regularG G δ s) (h s)⁻¹ - linear G (invStar G s)
  let e (s : ℝ) := linear (regularG G δ s) (invStar G s) - linear G (invStar G s)
  have ode (s : ℝ) (hs : s ≤ 0) : HasDerivWithinAt w (d s) (Iic 0) s :=
    (sol.inverse_ode hG hcap hδ hs).sub (invStar_ode hG hcap s).hasDerivWithinAt
  have rate (s : ℝ) : d s = alpha (regularG G δ s) * w s + e s := by
    unfold d w e alpha linear
    ring
  have lower (s : ℝ) := mul_le_mul_of_nonneg_right (alpha_bound hG hcap hδ s) hε.le
  change |w t| ≤ ε
  refine abs_le.mpr ⟨inward_lower (f := w) ht ode (abs_le.mp terminal).1 ?_,
    inward_upper (f := w) ht ode (abs_le.mp terminal).2 ?_⟩
  · intro s hs hit
    have small : e s < h0 G * ε := (abs_lt.mp (forcing s hs)).2
    rw [rate, hit]
    linarith [lower s]
  · intro s hs hit
    have small : -(h0 G * ε) < e s := (abs_lt.mp (forcing s hs)).1
    rw [rate, hit]
    linarith [lower s]

private theorem inverse_control {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) : |a - b| ≤ |a⁻¹ - b⁻¹| := by
  have eq : a - b = -(a * b * (a⁻¹ - b⁻¹)) := by field_simp; ring
  rw [eq, abs_neg, abs_mul, abs_of_pos (mul_pos ha hb)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left hb.le ha1).trans hb1)

/-- Only one terminal value is required at the outer boundary. -/
private theorem terminal_near (hG : 0 < G) (hcap : G ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : ℝ, dist G g < η → |(hs g)⁻¹ - invStar G 0| < ε := by
  have hp := (h0_pos hG hcap).trans (h0_lt_hs hG)
  have hc : ContinuousAt (fun g => (hs g)⁻¹) G := by
    apply ContinuousAt.inv₀ _ hp.ne'
    unfold hs x
    fun_prop (disch := positivity)
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨η, hη, ?_⟩
  intro g hdist
  rw [dist_comm] at hdist
  simpa [Real.dist_eq, invStar] using hnear hdist

/-- Uniform convergence of the two geometry variables. This has exactly
the form of the annular hypothesis of 'TidalGravity.Limit.surface_limit'. -/
theorem annular_convergence {h : ℝ → ℝ → ℝ}
    (hG : 0 < G) (hcap : G ≤ 2)
    (solutions : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Regular G δ (h δ))
    (a : ℝ) (ha : a < 0) :
    TendstoUniformlyOn (fun δ t => (regularG G δ t, h δ t))
      (fun t => (G, hStar G t)) (𝓝[>] 0) (Icc a 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hp := h0_pos hG hcap
  have he := half_pos hε
  obtain ⟨u, hu, terminal⟩ := terminal_near hG hcap he
  obtain ⟨v, hv, perturb⟩ :=
    linear_uniform (G := G) (N := (h0 G)⁻¹) (mul_pos hp he)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have uniform := Metric.tendstoUniformlyOn_iff.mp (regularG_uniform hG a)
    (min ε (min u v)) (lt_min hε (lt_min hu hv))
  filter_upwards [solutions, pos, uniform] with δ sol hδ near
  intro t ht
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨(lt_min_iff.mp (near t ht)).1, ?_⟩
  have init : |(h δ 0)⁻¹ - invStar G 0| ≤ ε / 2 := by
    rw [sol.surface]
    exact (terminal _ (lt_min_iff.mp (lt_min_iff.mp (near 0 ⟨ha.le,le_rfl⟩)).2).1).le
  have force (s : ℝ) (hs : s ∈ Icc t 0) :
      |linear (regularG G δ s) (invStar G s) - linear G (invStar G s)| < h0 G * (ε/2) := by
    have hg := regularG_range hG hδ s
    have hz : invStar G s ∈ Icc 0 (h0 G)⁻¹ :=
      ⟨(invStar_pos hG hcap hs.2).le,(invStar_range hG hcap hs.2).2.le⟩
    exact perturb _ _ ⟨hg.1.le,hg.2.le⟩ hz
      (lt_min_iff.mp (lt_min_iff.mp (near s ⟨ht.1.trans hs.1, hs.2⟩)).2).2
  have bound := sol.inverse_bound hG hcap hδ ht.2 he init force
  have hreg := sol.range hG hcap hδ ht.2
  have href := hStar_range hG hcap ht.2
  rw [dist_comm, Real.dist_eq]
  have estimate := inverse_control (hp.trans_le hreg.1) hreg.2
    (hp.trans href.1) (href.2.trans (hs_lt_one hG).le)
  rw [show (hStar G t)⁻¹ = invStar G t from inv_inv _] at estimate
  exact (estimate.trans bound).trans_lt (half_lt_self hε)

/-- Specialize the annular damping theorem to the regular approximants.
The only remaining comparison inputs are the bounds on the two fluxes. -/
theorem surface_flux {L b N : ℝ} {V : ℝ → ℝ} {h U : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hG : 0 < G) (hcap : G ≤ 2) (hb : 0 < b)
    (ref : Evolves L (fun _ => G) (hStar G) V)
    (bounds : ∀ t ≤ 0, V t ∈ Icc b N)
    (solutions : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Regular G δ (h δ))
    (family : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Evolves L (regularG G δ) (h δ) (U δ) ∧
      ∀ t ≤ 0, U δ t ∈ Icc 0 N) :
    Tendsto (fun δ => U δ 0) (𝓝[>] 0) (𝓝 (V 0)) := by
  refine TidalGravity.Limit.surface_limit (N := N) hL hG (h0_pos hG hcap) hb
    ref ?_ ?_ (annular_convergence hG hcap solutions)
  · intro t ht
    have hr := hStar_range hG hcap ht
    exact ⟨⟨hr.1.le, hr.2.trans (hs_lt_one hG).le⟩, bounds t ht⟩
  · have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [solutions, family, pos] with δ sol star hδ
    exact ⟨star.1, fun t ht => ⟨(regularG_range hG hδ t).2.le,
      sol.range hG hcap hδ ht, star.2 t ht⟩⟩

end
end TidalGravity.Background
