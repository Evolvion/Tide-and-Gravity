import TidalGravity.Ordering
import TidalGravity.Comparison

/-!
Schwarzschild matching in the radial coordinate h. The input is two
normalized exterior basis functions, specified by their flux ODEs, signs
and horizon behavior. Transport through vacuum is proved here.
-/
open Set Filter
open scoped Topology
namespace TidalGravity
open Reference
noncomputable section

/-- h ranges over (0,1). T and D are fluxes, not unscaled slopes.
A is the growing metric basis divided by the decaying one and (2ℓ−1)!!. -/
structure Exterior (L : ℝ) where
  T : ℝ → ℝ
  D : ℝ → ℝ
  A : ℝ → ℝ
  grow : ∀ h ∈ Ioo (0:ℝ) 1, HasDerivAt T (flux L h (z 1 h) (T h) / speed 1 h) h
  decay : ∀ h ∈ Ioo (0:ℝ) 1, HasDerivAt D (flux L h (z 1 h) (D h) / speed 1 h) h
  basis : ∀ h ∈ Ioo (0:ℝ) 1, HasDerivAt A
    (A h * (h * √h / z 1 h) * (T h - D h) / speed 1 h) h
  pos : ∀ h ∈ Ioo (0:ℝ) 1, 0 < A h
  neg : ∀ h ∈ Ioo (0:ℝ) 1, D h < 0
  horizon : Tendsto (fun h => h * √h * T h / z 1 h) (𝓝[>] 0) (𝓝 4)

namespace Exterior
variable {L a b h u v : ℝ} {B C : ℝ → ℝ} (e : Exterior L)

def response (h U : ℝ) := e.A h * ((e.T h - U) / (U - e.D h))
def threshold (a : ℝ) (B : ℝ → ℝ) := e.response (1-a) (B (1-a))

/-- The growing Schwarzschild solution is a falling reference from
arbitrarily small positive h. No comparison at a horizon is assumed. -/
theorem start_growing (hd : 0 < h) :
    ∃ d ∈ Ioo (0:ℝ) h, Solution 1 L d e.T := by
  have cm : Continuous (m L) := by unfold m; fun_prop
  have lim : Tendsto (m L) (𝓝[>] 0) (𝓝 1) := by
    have eq : m L 0 = 1 := by norm_num [m]
    simpa only [eq] using (cm.continuousWithinAt (x := 0)
      (s := Ioi (0:ℝ))).tendsto
  have strict : ∀ᶠ t in 𝓝[>] (0:ℝ), m L t < t * √t * e.T t / z 1 t := by
    filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      e.horizon.eventually (lt_mem_nhds (by norm_num : (2:ℝ) < 4))]
      with t ht ht' using lt_trans ht ht'
  obtain ⟨d,hz,dt⟩ := (strict.and
    (Ioo_mem_nhdsGT (lt_min hd zero_lt_one))).exists
  have hp := dt.1
  have hv := dt.2.trans_le (min_le_right _ _)
  have he := z_pos (a := 1) one_pos hv
  refine ⟨d, ⟨hp,dt.2.trans_le (min_le_left _ _)⟩, ?_, ?_, ?_⟩
  · intro t ht
    exact (e.grow t ⟨hp.trans_le ht.1,ht.2⟩).continuousAt.continuousWithinAt
  · rw [← N_scaled (L := L) one_pos ⟨hp,hv⟩] at hz
    exact (lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right he).mp hz) (by positivity)).le
  · exact fun t ht => e.grow t ⟨hp.trans ht.1,ht.2⟩

theorem growing_pos (hL : 0 < L) (hh : h ∈ Ioo (0:ℝ) 1) : 0 < e.T h := by
  obtain ⟨d,hd,r⟩ := e.start_growing hh.1
  exact (N_pos one_pos hL hh).trans (r.above one_pos hL hd.1 (by linarith [hd.1])
    ⟨hd.2,hh.2⟩)

theorem growing_above (s : Branch a L B) (ha : 0 < a) (ha' : 2*a < 1)
    (hL : 0 < L) (hx : h ∈ Ioo (1 - 2*a) 1) : B h < e.T h := by
  obtain ⟨d,hd,r⟩ := e.start_growing (sub_pos.mpr ha')
  exact s.compare r ha ha' (by linarith) hL hd.1 (by linarith [hd.1]) hd.2 hx

theorem threshold_pos (s : Branch a L B) (ha : 0 < a) (ha' : 2*a < 1)
    (hL : 0 < L) : 0 < e.threshold a B := by
  have hx : 1-a ∈ Ioo (1-2*a) 1 := ⟨by linarith, by linarith⟩
  have hh : 1-a ∈ Ioo (0:ℝ) 1 := ⟨by linarith,hx.2⟩
  exact mul_pos (e.pos _ hh) (div_pos (sub_pos.mpr (e.growing_above s ha ha' hL hx))
    (sub_pos.mpr ((e.neg _ hh).trans (s.pos ha ha' hL hx))))

theorem reverses (hL : 0 < L) (hh : h ∈ Ioo (0:ℝ) 1) (hu : 0 < u) (hv : u < v) :
    e.response h v < e.response h u :=
  Comparison.matching (e.pos h hh) one_pos hu (e.neg h hh) (e.growing_pos hL hh)
    (u := u) (one_mul _).symm (by simpa)

theorem continuousAt_response (hh : h ∈ Ioo (0:ℝ) 1) (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ => e.response p.1 p.2) (h,u) := by
  have c := continuous_fst.continuousAt (x := (h,u))
  exact ((e.basis _ hh).continuousAt.comp c).mul
    ((((e.grow _ hh).continuousAt.comp c).sub continuous_snd.continuousAt).div
      (continuous_snd.continuousAt.sub ((e.decay _ hh).continuousAt.comp c))
      (sub_pos.mpr ((e.neg _ hh).trans hu)).ne')

private theorem ratio_cancels {s x R j t d y : ℝ} (h : y - d ≠ 0) :
    (j * (R/x) * (t-d) / s) * ((t-y)/(y-d)) +
    j * ((((t-y)*(1-R*(t+y)/x)/s)*(y-d) -
    (t-y)*((y-d)*(1-R*(y+d)/x)/s)) / (y-d)^2) = 0 := by
  field_simp
  ring

/-- A common Riccati flow keeps the matched amplitude ratio constant. -/
theorem vacuum_rate (hh : h ∈ Ioo (0:ℝ) 1) (hB : 0 < B h)
    (dB : HasDerivAt B (flux L h (z 1 h) (B h) / speed 1 h) h) :
    HasDerivAt (fun t => e.response t (B t)) 0 h := by
  have den := (sub_pos.mpr ((e.neg _ hh).trans hB)).ne'
  have top := (e.grow h hh).fun_sub dB
  have bot := dB.fun_sub (e.decay h hh)
  rw [← sub_div, flux_sub] at top bot
  apply ((e.basis h hh).fun_mul (top.fun_div bot den)).congr_deriv
  exact ratio_cancels den

/-- Every surface consistent with the cap lies on the vacuum part of B. -/
theorem transport (s : Branch a L B) (ha : 0 < a) (ha' : 2*a < 1)
    (hL : 0 < L) (hh : h ∈ Ico (1-a) 1) :
    e.response h (B h) = e.threshold a B := by
  have all (t : ℝ) (ht : t ∈ Icc (1-a) h) :
      HasDerivAt (fun r => e.response r (B r)) 0 t := by
    have hi : t ∈ Ioo (1-2*a) 1 := ⟨by linarith [ht.1],ht.2.trans_lt hh.2⟩
    refine e.vacuum_rate ⟨by linarith [hi.1],hi.2⟩ (s.pos ha ha' hL hi) ?_
    have he : z a t = z 1 t := by
      unfold z
      rw [min_eq_right (by linarith [ht.1] : 1-t ≤ a),
          min_eq_right (by linarith [hi.1] : 1-t ≤ 1)]
    have d := s.ode t hi
    unfold speed at *
    rwa [he] at d
  rcases hh.1.eq_or_lt with he|hl
  · rw [← he]; rfl
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope (fun t => e.response t (B t))
    (fun _ => 0) hl (fun t ht => (all t ht).continuousAt.continuousWithinAt)
    (fun t ht => all t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_pos.mpr hl).ne')

theorem threshold_strictAnti (s : Branch a L B) (r : Branch b L C)
    (ha : 0 < a) (hb : 2*b < 1) (hab : a < b) (hL : 0 < L) :
    e.threshold b C < e.threshold a B := by
  have hi : 1-a ∈ Ioo (1-2*a) 1 := ⟨by linarith,by linarith⟩
  rw [← e.transport r (by linarith) hb hL ⟨by linarith,hi.2⟩]
  exact e.reverses hL ⟨by linarith,hi.2⟩ (s.pos ha (by linarith) hL hi)
    (s.ordered r ha hb hab hL hi)

end Exterior
end
end TidalGravity
