import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace TidalGravity.Optics
open Set

/-- A violation of the unit cap forces an interior light orbit, and
two distinct interior orbits if the surface lies outside the photon radius.
The metric characterization of light rings is a physical input. -/
theorem crossing {g : ℝ → ℝ} {r₀ R : ℝ}
    (hcont : ContinuousOn g (Icc r₀ R)) (h0 : g r₀ < 1)
    (violation : ¬ ∀ r ∈ Icc r₀ R, g r ≤ 1) :
    ∃ a ∈ Ioo r₀ R, g a = 1 ∧ (g R < 1 → ∃ b ∈ Ioo a R, g b = 1) := by
  obtain ⟨x,hx⟩ := not_forall.mp violation
  obtain ⟨hx',hg⟩ := not_imp.mp hx
  have above := lt_of_not_ge hg
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo hx'.1
    (hcont.mono (Icc_subset_Icc_right hx'.2)) (show (1:ℝ) ∈ Ioo (g r₀) (g x) from ⟨h0,above⟩)
  refine ⟨a,⟨ha.1,ha.2.trans_le hx'.2⟩,ea,?_⟩
  intro out
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' hx'.2
    (hcont.mono (Icc_subset_Icc_left hx'.1)) (show (1:ℝ) ∈ Ioo (g R) (g x) from ⟨out,above⟩)
  exact ⟨b,⟨ha.2.trans hb.1,hb.2⟩,eb⟩

end TidalGravity.Optics
