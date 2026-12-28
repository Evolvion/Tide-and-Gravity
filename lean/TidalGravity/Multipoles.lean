import TidalGravity.Decaying
import TidalGravity.Sharpness
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
The normalized Schwarzschild exterior for every integer ℓ≥2.
The two basis functions are constructed here. The threshold and
greatest-lower-bound theorems below require no exterior hypotheses.
-/

open Filter Set
open scoped Topology
namespace TidalGravity.Vacuum
open Reference
noncomputable section

def X (h : ℝ) : ℝ := (√(1-h))⁻¹
def odd (n : ℕ) : ℝ := Nat.doubleFactorial (2*n+3)

def fluxOf (b : Mode) (h : ℝ) :=
  (1-h)*X h*b.V (X h)/(Real.sqrt h*b.W (X h))

def amplitude (n : ℕ) (h : ℝ) :=
  (grow n).W (X h)/(odd n * (decay n).W (X h))

variable {h : ℝ}

theorem odd_pos (n : ℕ) : 0 < odd n := by unfold odd; positivity

theorem X_gt (hh : h ∈ Ioo (0:ℝ) 1) : 1 < X h := by
  apply (one_lt_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr hh.2))).mpr
  exact (Real.sqrt_lt (sub_nonneg.mpr hh.2.le) zero_le_one).mpr (by linarith [hh.1])

theorem X_rate (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt X (X h / (2*(1-h))) h := by
  have hh' := sub_pos.mpr hh.2
  have hr := Real.sqrt_pos.mpr hh'
  apply ((((hasDerivAt_id' h).const_sub 1).sqrt hh'.ne').fun_inv hr.ne').congr_deriv
  unfold X
  rw [Real.sq_sqrt hh'.le]
  field_simp

theorem D_X (hh : h ∈ Ioo (0:ℝ) 1) : D (X h) = h*X h^2 := by
  have h' := sub_pos.mpr hh.2
  unfold X D
  rw [inv_pow,Real.sq_sqrt h'.le]
  field_simp
  ring

private theorem vz (hh : h ∈ Ioo (0:ℝ) 1) : z 1 h = 1-h :=
  min_eq_right (by linarith [hh.1])

private theorem vs (hh : h ∈ Ioo (0:ℝ) 1) : speed 1 h = 2*h*(1-h) := by
  rw [speed,vz hh]
  ring

private theorem vacuum_flux {n : ℕ} {b : Mode} (sol : Solves b n)
    (hh : h ∈ Ioo (0:ℝ) 1) (pos : 0 < b.W (X h)) :
    HasDerivAt (fluxOf b) (flux (index n) h (z 1 h) (fluxOf b h) / speed 1 h) h := by
  have hx := X_gt hh
  have xp := zero_lt_one.trans hx
  have dh := (hasDerivAt_id' h).sqrt hh.1.ne'
  have hv := (sol.second _ hx).comp h (X_rate hh)
  have hw := (sol.first _ hx).comp h (X_rate hh)
  have hr := Real.sqrt_pos.mpr hh.1
  have hp := hh.1
  have ha := sub_pos.mpr hh.2
  have numer := (((hasDerivAt_id' h).const_sub 1).fun_mul (X_rate hh)).fun_mul hv
  apply (numer.fun_div (dh.fun_mul hw) (mul_pos hr pos).ne').congr_deriv
  simp only [Function.comp_apply,fluxOf,flux,vz hh,vs hh,D_X hh]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

theorem amplitude_pos (n : ℕ) (hh : h ∈ Ioo (0:ℝ) 1) : 0 < amplitude n h :=
  div_pos (grow_pos _ (X_gt hh)).1 (mul_pos (odd_pos _) (decay_pos _ (X_gt hh)))

theorem amplitude_rate (n : ℕ) (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (amplitude n)
      (amplitude n h * (h * √h / z 1 h) *
        (fluxOf (grow n) h - fluxOf (decay n) h) / speed 1 h) h := by
  have hx := X_gt hh
  have hg := (grow_pos n hx).1
  have hd := decay_pos n hx
  have hp := hh.1
  have hr := Real.sqrt_pos.mpr hp
  have ha := sub_pos.mpr hh.2
  have ho := odd_pos n
  have dg := ((grow_ode n).first _ hx).comp h (X_rate hh)
  have dd := ((decay_ode n).first _ hx).comp h (X_rate hh)
  apply (dg.fun_div (dd.const_mul (odd n)) (mul_pos ho hd).ne').congr_deriv
  simp only [Function.comp_apply, amplitude, fluxOf, vz hh, vs hh]
  field_simp

theorem horizon (n : ℕ) :
    Tendsto (fun h => h * √h * fluxOf (grow n) h / z 1 h) (𝓝[>] 0) (𝓝 4) := by
  have good : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have c : ContinuousAt X 0 := by unfold X; fun_prop (disch := norm_num)
  have x : Tendsto X (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,good.mono (fun _ hh => X_gt hh)⟩
    rw [← show X 0 = 1 by simp [X]]
    exact c.continuousWithinAt
  apply ((horizon_limit n).comp x).congr'
  filter_upwards [good] with h hh
  have hp := hh.1
  have ha := sub_pos.mpr hh.2
  have hx := zero_lt_one.trans (X_gt hh)
  have hg := (grow_pos n (X_gt hh)).1
  simp only [Function.comp_apply,horizonRatio,fluxOf,vz hh,D_X hh]
  field_simp

/-- Vacuum modes with precisely the normalization used for Λℓ. -/
def exterior (n : ℕ) : Exterior (index n) where
  T := fluxOf (grow n)
  D := fluxOf (decay n)
  A := amplitude n
  grow _ hh := vacuum_flux (grow_ode n) hh (grow_pos n (X_gt hh)).1
  decay _ hh := vacuum_flux (decay_ode n) hh (decay_pos n (X_gt hh))
  basis _ hh := amplitude_rate n hh
  pos _ hh := amplitude_pos n hh
  neg _ hh := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hh.2) (zero_lt_one.trans (X_gt hh)))
      (decay_neg n (X_gt hh)))
    (mul_pos (Real.sqrt_pos.mpr hh.1) (decay_pos n (X_gt hh)))
  horizon := horizon n

theorem index_pos (n : ℕ) : 0 < index n := by unfold index; positivity

theorem index_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    index (ℓ-2) = ((ℓ:ℝ)-1)*((ℓ:ℝ)+2) := by
  rw [index,Nat.cast_sub hℓ]
  norm_num
  ring

/-- ℓ = n+2. The deformation and sharp threshold are both defined
from the actual normalized vacuum solutions, including the factor (2ℓ−1)!!. -/
theorem electric (n : ℕ) {G : ℝ} (hG : 0 < G) (htop : G ≤ 2) :
    let e := exterior n
    let S := {y | ∃ p : Profile, p.Fluid (index n) ∧ p.peak < G ∧ deform e p = y}
    0 < Lstar e G ∧ StrictAntiOn (Lstar e) (Ioc 0 2) ∧
    (∀ p : Profile, p.Regular (index n) → p.peak ≤ G → Lstar e G < deform e p) ∧
    IsGLB S (Lstar e G) ∧ Lstar e G ∉ S :=
  ⟨Lstar_pos _ (index_pos n) hG htop, Lstar_decreases _ (index_pos n),
    fun _ r => tidal_bound r _ (index_pos n) hG htop,
    sharp_strict _ (index_pos n) hG htop⟩

end
end TidalGravity.Vacuum
