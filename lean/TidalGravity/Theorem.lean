import TidalGravity.Star
import TidalGravity.Existence
import TidalGravity.Schwarzschild
import TidalGravity.Binary
import TidalGravity.Optics

/-!
The comparison stated in terms of the two observables. The cap, multipole
order and exterior fix a single number `Lstar`. The solution of the singular
initial-value problem is constructed inside the proof.
-/

open Filter Set
open scoped Topology Classical
namespace TidalGravity
open Reference TidalGravity.Field Schwarzschild
noncomputable section

variable {p p₁ p₂ : Profile} {G L q : ℝ}

/-- Canonical reference flux. Values outside the proved parameter range
are immaterial. The branch is unique on its physical interval. -/
def branch (a L : ℝ) : ℝ → ℝ :=
  if h : 0 < a ∧ 2*a < 1 ∧ 0 < L then
    Classical.choose (reference_exists h.1 h.2.1 h.2.2)
  else fun _ => 0

theorem branch_spec (hG : 0 < G) (htop : G ≤ 2) (hL : 0 < L) :
    Branch (slopeSq G) L (branch (slopeSq G) L) := by
  obtain ⟨ha,hb⟩ := cap_range hG htop
  unfold branch
  rw [dite_eq_left (show 0 < slopeSq G ∧ 2*slopeSq G < 1 ∧ 0 < L from ⟨ha,hb,hL⟩)]
  exact ⟨(Classical.choose_spec (reference_exists ha hb hL)).1,
    (Classical.choose_spec (reference_exists ha hb hL)).2⟩

def Lstar (e : Exterior L) (G : ℝ) : ℝ :=
  e.threshold (slopeSq G) (branch (slopeSq G) L)

def deform (e : Exterior L) (p : Profile) : ℝ := e.response (p.h 0) (p.U 0)

def Profile.peak (p : Profile) : ℝ := sSup (p.g '' Iic 0)

/-- The supremum is attained at a finite radius, possibly the surface. -/
theorem Profile.Regular.peak_attained (r : p.Regular L) :
    IsGreatest (p.g '' Iic 0) p.peak := by
  have hc := r.centre_field.2.2.eventually (gt_mem_nhds (r.g_pos le_rfl))
  obtain ⟨s,hs'⟩ := eventually_atBot.1 (hc.and (eventually_le_atBot (0:ℝ)))
  have hs := (hs' s le_rfl).2
  have c := (r.g_ac hs).continuousOn
  rw [uIcc_of_le hs] at c
  obtain ⟨x,hx,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hs,le_rfl⟩ c
  have h : IsGreatest (p.g '' Iic 0) (p.g x) := by
    refine ⟨⟨x,hx.2,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total s t with hst|hts
    · exact maximal ⟨hst,ht⟩
    exact (hs' t hts).1.le.trans (maximal ⟨hs,le_rfl⟩)
  rwa [peak,h.csSup_eq]

theorem Profile.Regular.cap_iff (r : p.Regular L) :
    p.peak ≤ G ↔ ∀ t ≤ 0, p.g t ≤ G := by
  constructor
  · exact fun hg t ht => (r.peak_attained.2 ⟨t,ht,rfl⟩).trans hg
  · intro h
    obtain ⟨t,ht,eq⟩ := r.peak_attained.1
    exact eq ▸ h t ht

theorem Lstar_pos (e : Exterior L) (hL : 0 < L) (hG : 0 < G) (htop : G ≤ 2) :
    0 < Lstar e G :=
  e.threshold_pos (branch_spec hG htop hL) (cap_range hG htop).1 (cap_range hG htop).2 hL

theorem Lstar_decreases (e : Exterior L) (hL : 0 < L) :
    StrictAntiOn (Lstar e) (Ioc 0 2) := by
  intro g hg G hG h
  have step : g / (1 + g) < G / (1 + G) := by
    rw [div_lt_div_iff₀ (by linarith [hg.1] : 0 < 1 + g) (by linarith [hG.1] : 0 < 1 + G)]
    linarith
  exact e.threshold_strictAnti (branch_spec hg.1 hg.2 hL) (branch_spec hG.1 hG.2 hL)
    (cap_range hg.1 hg.2).1 (cap_range hG.1 hG.2).2
    (pow_lt_pow_left₀ step (div_nonneg hg.1.le (by linarith [hg.1])) (by decide)) hL

/-- Main strict inequality for a star, with no supplied barrier or trajectory. -/
theorem tidal_bound (r : p.Regular L) (e : Exterior L) (hL : 0 < L)
    (hG : 0 < G) (htop : G ≤ 2) (cap : p.peak ≤ G) :
    Lstar e G < deform e p :=
  r.tidal_bound hL hG htop (r.cap_iff.mp cap) (branch_spec hG htop hL) e

theorem multipole_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (r : p.Regular (((ℓ:ℝ)-1)*((ℓ:ℝ)+2)))
    (e : Exterior (((ℓ:ℝ)-1)*((ℓ:ℝ)+2)))
    (hG : 0 < G) (htop : G ≤ 2) (cap : p.peak ≤ G) :
    Lstar e G < deform e p :=
  tidal_bound r e (order_pos hℓ) hG htop cap

theorem unit_value :
    Lstar quadrupole 1 = Unit.threshold ∧
    2.40020944961962586 < Lstar quadrupole 1 ∧
    Lstar quadrupole 1 < 2.40020944961962587 := by
  have s := branch_spec (G := 1) (L := 4) (by norm_num) (by norm_num) (by norm_num)
  unfold Lstar
  rw [show slopeSq 1 = 1/4 by norm_num [slopeSq]] at s ⊢
  exact unit_threshold s

/-- A tide at or below the unit threshold forces an interior g = 1.
If the surface is outside 3M, two distinct interior solutions exist. -/
theorem light_orbits (r : p.Regular 4) (obs : deform quadrupole p ≤ Unit.threshold) :
    ∃ a < 0, p.g a = 1 ∧ (p.g 0 < 1 → ∃ b ∈ Ioo a 0, p.g b = 1) := by
  rw [← unit_value.1] at obs
  have above : 1 < p.peak := lt_of_not_ge fun cap =>
    (tidal_bound r quadrupole (by norm_num) (by norm_num) (by norm_num) cap).not_ge obs
  obtain ⟨t,ht,eq⟩ := r.peak_attained.1
  obtain ⟨s,hs,low⟩ := ((eventually_le_atBot t).and
    (r.centre_field.2.2.eventually (gt_mem_nhds zero_lt_one))).exists
  have c := (r.g_ac (hs.trans ht)).continuousOn
  rw [uIcc_of_le (hs.trans ht)] at c
  obtain ⟨a,ha,h₁,h₂⟩ := Optics.crossing c low
    (fun h => above.not_ge (eq ▸ h t ⟨hs,ht⟩))
  exact ⟨a,ha.2,h₁,h₂⟩

open Binary in
theorem binary_bound (r₁ : p₁.Regular 4) (r₂ : p₂.Regular 4)
    (hq : 0 < q) (hG : 0 < G) (htop : G ≤ 2)
    (obs : w₁ q * deform quadrupole p₁ + w₂ q * deform quadrupole p₂ ≤
      (w₁ q + w₂ q) * Lstar quadrupole G) :
    G < max p₁.peak p₂.peak :=
  binary hq (tidal_bound r₁ quadrupole (by norm_num) hG htop)
    (tidal_bound r₂ quadrupole (by norm_num) hG htop) obs

open Binary in
theorem binary_unknown_ratio (r₁ : p₁.Regular 4) (r₂ : p₂.Regular 4)
    (hq : 0 < q) (hG : 0 < G) (htop : G ≤ 2)
    (obs : w₁ q * deform quadrupole p₁ + w₂ q * deform quadrupole p₂ ≤ Lstar quadrupole G) :
    G < max p₁.peak p₂.peak :=
  unknown_ratio hq (Lstar_pos quadrupole (by norm_num) hG htop).le
    (tidal_bound r₁ quadrupole (by norm_num) hG htop)
    (tidal_bound r₂ quadrupole (by norm_num) hG htop) obs

end
end TidalGravity
