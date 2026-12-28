import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Eliminate the material derivative on a phase and the trace jump at an interface.
Use D in log radius, c = (E+3P)/s, a = (E+P)/s and F = 1/f.
-/
namespace TidalGravity.Projection

/-- A jump, including one at the vacuum surface, acts equally on y and c. -/
theorem continuous_trace {y c y' c' g : ℝ} (step : y' - y = c' - c) :
    (y' - c' + 2 + 2*g) = (y - c + 2 + 2*g) := by linarith

/-- k = dε/dp disappears. F denotes 1/f. -/
theorem projection (ℓ a c g k F y : ℝ) (hf : F = 1 + (2+a-c)*g) :
    let Y := y-c+2+2*g
    let dy := -y^2 - (1+(2-a)*g)*y + ℓ*(ℓ+1)*F - (3*a+2*c+k*a)*g + 4*g^2
    let dc := 3*c-c^2+a*g*(c-k-3)
    let dg := g*(c-1+(a-2)*g)
    dy-dc+2*dg = (ℓ-1)*(ℓ+2)*F + Y*(3-2*c+(2+a)*g-Y) := by
  subst F
  dsimp
  ring

end TidalGravity.Projection
