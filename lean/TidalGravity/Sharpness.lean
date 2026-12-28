import TidalGravity.Theorem
import TidalGravity.Realization
import TidalGravity.SoundSpeed

/-!
Sharpness is an infimum over regular profiles. The singular constant-slope
reference is never inserted as an admissible star. For G ≤ 1 even the
subclass with a single strictly subluminal barotrope has this infimum.
-/

open Filter Set
open scoped Topology
namespace TidalGravity
open Background Reference Realization
noncomputable section

variable {G L δ : ℝ} {B : ℝ → ℝ}

/-- The original log-radius coordinate is t, in units R = 1. Its rate
refers to differentiation with respect to the profile's coordinate log ρ. -/
def Profile.Radial (p : Profile) (t : ℝ ≃o ℝ) : Prop :=
  t 0 = 0 ∧ ∀ w ≤ 0, HasDerivAt t (1 + p.g w)⁻¹ w

def Profile.density (p : Profile) (t : ℝ ≃o ℝ) (w : ℝ) := p.E w / Real.exp (2*t w)
def Profile.pressure (p : Profile) (t : ℝ ≃o ℝ) (w : ℝ) := p.P w / Real.exp (2*t w)

/-- Physical density and pressure are scaled by the same constant 4πR². -/
def Profile.Fluid (p : Profile) (L : ℝ) : Prop :=
  p.Regular L ∧ (∀ w ≤ 0, 0 ≤ p.E w) ∧ Tendsto p.Y atBot (𝓝 (centralRoot L)) ∧
  ∃ (t : ℝ ≃o ℝ) (ε₀ p₀ : ℝ), p.Radial t ∧ 0 < ε₀ ∧ 0 < p₀ ∧
    Tendsto (p.density t) atBot (𝓝 ε₀) ∧ Tendsto (p.pressure t) atBot (𝓝 p₀)

/-- One pressure law, with positive subluminal slope in the open fluid phase. -/
def Profile.Subluminal (p : Profile) : Prop :=
  ∃ (t : ℝ ≃o ℝ) (law : ℝ → ℝ), p.Radial t ∧
    (∀ w ≤ 0, law (p.density t w) = p.pressure t w) ∧
    ∀ w < 0, ∃ c ∈ Ioo (0:ℝ) 1, HasDerivAt law c (p.density t w)

private theorem radial (hG : 0 < G) (htop : G ≤ 2) (hδ : 0 < δ) (U : ℝ → ℝ) :
    (profile hG hδ U).Radial (time hG hδ) := by
  refine ⟨time_zero hG hδ,fun w hw => ?_⟩
  rw [profile_g hG htop hδ U hw]
  exact time_deriv hG hδ w

private theorem causal (hG : 0 < G) (htop : G ≤ 1) (hδ : 0 < δ) (U : ℝ → ℝ) :
    (profile hG hδ U).Subluminal := by
  refine ⟨time hG hδ, SoundSpeed.barotrope G δ, radial hG (by linarith) hδ U,
    fun _ hw => SoundSpeed.barotrope_on_profile hG htop hδ (time_nonpos hG hδ hw),?_⟩
  intro w hw
  obtain ⟨hd,hb⟩ := SoundSpeed.barotrope_subluminal hG htop hδ (time_neg hG hδ hw)
  exact ⟨_,hb,hd⟩

private theorem reference_evolves (s : Branch (Limit.x G) L B)
    (hG : 0 < G) (htop : G ≤ 2) :
    Limit.Evolves L (fun _ => G) (hStar G) (B ∘ hStar G) := by
  have int : ∀ t ≤ 0, hStar G t ∈ Ioo (h0 G) 1 := fun _ ht =>
    ⟨(hStar_range hG htop ht).1,(hStar_range hG htop ht).2.trans_lt (hs_lt_one hG)⟩
  refine ⟨s.continuous.comp (hStar_cont hG htop) (fun _ ht => Ioo_subset_Ico_self (int _ ht)),?_⟩
  intro t ht
  have hh := int t ht.le
  have hp := (h0_pos hG htop).trans hh.1
  have hz : z (Limit.x G) (hStar G t) = Limit.x G := by
    have := (hStar_range hG htop ht.le).2
    unfold hs at this
    exact min_eq_left (by linarith)
  have he : geomRate G (hStar G t) = (1 + G) * speed (Limit.x G) (hStar G t) := by
    unfold geomRate h0 speed
    rw [hz]
    ring
  have der := (s.ode _ hh).comp t (hStar_ode hG htop ht.le)
  rw [he,hz,← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (speed_pos hp hh).ne',mul_comm] at der
  unfold Limit.rate
  rw [pow_succ (√(hStar G t)) 2,Real.sq_sqrt hp.le]
  exact der.hasDerivWithinAt

private theorem reference_bounds (s : Branch (Limit.x G) L B)
    (hG : 0 < G) (htop : G ≤ 2) (hL : 0 < L) (t : ℝ) (ht : t ≤ 0) :
    (B ∘ hStar G) t ∈ Icc (B (hs G)) (N (Limit.x G) L (h0 G)) := by
  have anti := (s.strictAnti (Limit.x_pos hG) hL (h0_pos hG htop) le_rfl).antitoneOn
  obtain ⟨lo,hi⟩ := hStar_range hG htop ht
  have ht' : hStar G t ∈ Ico (h0 G) 1 := ⟨lo.le,hi.trans_lt (hs_lt_one hG)⟩
  have hs' : hs G ∈ Ico (h0 G) 1 := ⟨(h0_lt_hs hG).le,hs_lt_one hG⟩
  have h₀ : h0 G ∈ Ico (h0 G) 1 := ⟨le_rfl, lo.trans ht'.2⟩
  exact ⟨anti ht' hs' hi, (anti h₀ ht' lo.le).trans s.start.le⟩

private def Approximant (G L δ : ℝ) (U : ℝ → ℝ) : Prop :=
  Limit.Evolves L (regularG G δ) (Family.metric G δ) U ∧
  (∀ t ≤ 0, U t ∈ Icc 0 (N (Limit.x G) L (h0 G))) ∧
  ∃ p : Profile, p.Fluid L ∧ p.peak < G ∧ (G ≤ 1 → p.Subluminal) ∧
    p.h 0 = Family.metric G δ 0 ∧ p.U 0 = U 0 ∧
    ∃ (hg : 0 < G) (hd : 0 < δ), p = profile hg hd U

private theorem approximant_exists (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2) (δ : ℝ) :
    ∃ U, 0 < δ → Approximant G L δ U := by
  by_cases hδ : 0 < δ
  · obtain ⟨U,p,ev,bounds,reg,cap,gap,h₁,h₂,energy,centre,rfl⟩ :=
      regular_exists hG htop hδ hL
    obtain ⟨X,hx,_,_,hd,hp⟩ := Family.central_limits hG htop hδ
    have hx' := hx.1
    have hx'' := sub_pos.mpr hx.2
    have ht := (time hG hδ).tendsto_atBot
    exact ⟨U,fun _ => ⟨ev,bounds,profile hG hδ U,
      ⟨reg,fun w hw => (energy w hw).le,centre,time hG hδ,3*G*X/δ,G*(1-X)/δ,
       radial hG htop hδ U,by positivity,by positivity,hd.comp ht,hp.comp ht⟩,
      (reg.cap_iff.mpr cap).trans_lt gap,fun h => causal hG h hδ U,h₁,h₂,hG,hδ,rfl⟩⟩
  exact ⟨fun _ => 0,fun h => (hδ h).elim⟩

/-- A single family with strict cap and positive density realizes the
threshold as a limit. The limit statement requires no assumption that
the central values of the tide converge to those of the singular star. -/
theorem approaching (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 (Lstar e G)) ∧
      ∀ δ, ∀ hd : 0 < δ, ∃ p : Profile, p.Fluid L ∧ p.peak < G ∧
        (G ≤ 1 → p.Subluminal) ∧ deform e p = f δ ∧ ∃ U, p = profile hG hd U := by
  choose U hu using approximant_exists hL hG htop
  let B := branch (Limit.x G) L
  have s : Branch (Limit.x G) L B := branch_spec hG htop hL
  have hs' : hs G ∈ Ioo (h0 G) 1 := ⟨h0_lt_hs hG,hs_lt_one hG⟩
  have hb : 0 < B (hs G) :=
    s.pos (Limit.x_pos hG) (cap_range hG htop).2 hL hs'
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hU := Family.regular_flux_limit (U := U) hL hG htop hb (reference_evolves s hG htop)
    (reference_bounds s hG htop hL) (pos.mono fun δ hd => ⟨(hu δ hd).1,(hu δ hd).2.1⟩)
  have hgeom := ((annular_convergence hG htop (Family.regular_family hG htop) (-1)
      (by norm_num)).tendsto_at (show (0:ℝ) ∈ Icc (-1) 0 by norm_num)).snd_nhds
  simp only [Function.comp_apply, hStar_surface] at hU hgeom
  have pair := hgeom.prodMk_nhds hU
  have c := e.continuousAt_response ⟨(h0_pos hG htop).trans hs'.1,hs'.2⟩ hb
  refine ⟨fun δ => e.response (Family.metric G δ 0) (U δ 0),c.tendsto.comp pair,?_⟩
  intro δ hd
  obtain ⟨p,hp,hg,hc,hm,hu',_,_,eq⟩ := (hu δ hd).2.2
  exact ⟨p,hp,hg,hc,by rw [deform,hm,hu'],U δ,eq⟩

private theorem infimum (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2)
    (S : Set ℝ)
    (upper : ∀ p : Profile, p.Fluid L → p.peak < G → (G ≤ 1 → p.Subluminal) → deform e p ∈ S)
    (lower : ∀ y ∈ S, ∃ p : Profile, p.Regular L ∧ p.peak ≤ G ∧ deform e p = y) :
    IsGLB S (Lstar e G) ∧ Lstar e G ∉ S := by
  have lt : ∀ y ∈ S, Lstar e G < y := by
    intro y hy
    obtain ⟨p,reg,cap,rfl⟩ := lower y hy
    exact tidal_bound reg e hL hG htop cap
  refine ⟨⟨fun {y} hy => (lt y hy).le,?_⟩,fun h => (lt _ h).false⟩
  intro y hy
  obtain ⟨f,lim,realize⟩ := approaching e hL hG htop
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨p,hp,hg,hc,eq,_⟩ := realize δ hd
  exact hy (eq ▸ upper p hp hg hc)

/-- The greatest lower bound is unattained even with a non-strict cap. -/
theorem sharp (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2) :
    let S := {y | ∃ p : Profile, p.Fluid L ∧ p.peak ≤ G ∧ deform e p = y}
    IsGLB S (Lstar e G) ∧ Lstar e G ∉ S :=
  infimum e hL hG htop _ (fun p hp hg _ => ⟨p,hp,hg.le,rfl⟩)
    (by rintro _ ⟨p,reg,hg,rfl⟩; exact ⟨p,reg.1,hg,rfl⟩)

/-- The same infimum with a strict cap. -/
theorem sharp_strict (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2) :
    let S := {y | ∃ p : Profile, p.Fluid L ∧ p.peak < G ∧ deform e p = y}
    IsGLB S (Lstar e G) ∧ Lstar e G ∉ S :=
  infimum e hL hG htop _ (fun p hp hg _ => ⟨p,hp,hg,rfl⟩)
    (by rintro _ ⟨p,reg,hg,rfl⟩; exact ⟨p,reg.1,hg.le,rfl⟩)

/-- The sharp threshold survives a subluminal barotrope restriction for G ≤ 1. -/
theorem sharp_subluminal (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 1) :
    let S := {y | ∃ p : Profile, p.Fluid L ∧ p.Subluminal ∧ p.peak < G ∧ deform e p = y}
    IsGLB S (Lstar e G) ∧ Lstar e G ∉ S :=
  infimum e hL hG (by linarith) _ (fun p hp hg hc => ⟨p,hp,hc htop,hg,rfl⟩)
    (by rintro _ ⟨p,reg,_,hg,rfl⟩; exact ⟨p,reg.1,hg.le,rfl⟩)

end
end TidalGravity
