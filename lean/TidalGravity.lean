import TidalGravity.Consequences
import TidalGravity.Hinderer
import TidalGravity.Radial
import TidalGravity.Reconstruction
import TidalGravity.Shell

/-!
# A sharp lower bound on interior gravity from a star's tidal deformability

Here ℓ = n + 2. See `MetricTide.Input` for the unprojected stellar
equations and `MetricTide.Matches` for the raw exterior boundary conditions.
The comparison and the approximating sequence use the same equations.
-/

open Set
namespace TidalGravity
noncomputable section

/-- All responses at order ℓ under the non-strict cap. -/
def responses (n : ℕ) (G : ℝ) : Set ℝ :=
  {y | ∃ d : MetricTide, d.Input n ∧ d.star.peak ≤ G ∧ d.Matches n y}

/-- Main theorem. The bound is strict, positive, strictly decreasing
and the greatest lower bound for each cap in (0, 2]. The subclass
sharpness with strict cap and subluminal EOS is `MetricTide.sharp`. -/
theorem mainBound (n : ℕ) {G : ℝ} (hG : 0 < G) (htop : G ≤ 2) :
    let lim := Lstar (Vacuum.exterior n)
    0 < lim G ∧ StrictAntiOn lim (Ioc 0 2) ∧
    (∀ y ∈ responses n G, lim G < y) ∧
    IsGLB (responses n G) (lim G) ∧ lim G ∉ responses n G := by
  intro lim
  have lower : ∀ y ∈ responses n G, lim G < y := by
    rintro y ⟨d,m,cap,hm⟩
    rw [← (m.matches_iff y).mp hm]
    exact m.electric hG htop (m.project.cap_iff.mp cap)
  refine ⟨Lstar_pos _ (Vacuum.index_pos n) hG htop,Lstar_decreases _ (Vacuum.index_pos n),
    lower,⟨fun {y} hy => (lower y hy).le,?_⟩,fun h => (lower _ h).false⟩
  intro b hb
  apply (MetricTide.sharp n hG htop).1.2
  rintro y ⟨d,m,_,hg,_,eq⟩
  exact hb ⟨d,m,hg.le,(m.matches_iff y).mpr eq⟩

/-- The conservative decimal printed in the abstract. For the stronger
non-strict inequality at the exact threshold use `MetricTide.Input.optical_test`. -/
theorem opticalCorollary {d : MetricTide} {y : ℝ} (m : d.Input 0)
    (matched : d.Matches 0 y) (obs : y ≤ 2.4002094496) :
    1 < d.star.peak ∧ ∃ a < 0, d.star.Circular a ∧
    (d.u 0 < 1/3 → ∃ b ∈ Ioo a 0, d.star.Circular b) :=
  m.optical_test (by
    rw [(m.matches_iff y).mp matched]
    exact obs.trans ((by norm_num : (2.4002094496:ℝ) ≤ 2.40020944961962586).trans
      Vacuum.optical_value.2.1.le))

open Binary in
/-- Use either the observed mass ratio or the weaker ratio-free test.
There is no requirement that the two inputs share an equation of state. -/
theorem binaryCorollary {a b : MetricTide} (ma : a.Input 0) (mb : b.Input 0)
    {x y G q : ℝ} (xa : a.Matches 0 x) (yb : b.Matches 0 y)
    (hq : 0 < q) (hG : 0 < G) (htop : G ≤ 2) :
    let e := Vacuum.exterior 0
    let obs := w₁ q * x + w₂ q * y
    (obs ≤ (w₁ q + w₂ q) * Lstar e G ∨ obs ≤ Lstar e G) →
      G < max a.star.peak b.star.peak := by
  have h := (mainBound 0 hG htop).2.2.1
  have ha (p : a.star.peak ≤ G) := h x ⟨a,ma,p,xa⟩
  have hb (p : b.star.peak ≤ G) := h y ⟨b,mb,p,yb⟩
  rintro e obs (measured|unweighted)
  · exact binary hq ha hb measured
  · exact unknown_ratio hq (mainBound 0 hG htop).1.le ha hb unweighted

end
end TidalGravity
