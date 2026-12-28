import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push

namespace TidalGravity.Binary
noncomputable section

/-- The sum of the two weights need not be one. -/
def w₁ (q : ℝ) := 16*(1+12*q)/(13*(1+q)^5)
def w₂ (q : ℝ) := 16*(12+q)*q^4/(13*(1+q)^5)

theorem weight_sum {q : ℝ} (hq : 0 < q) :
    w₁ q + w₂ q - 1 = (1-q)^2*(3+130*q+3*q^2)/(13*(1+q)^4) := by
  unfold w₁ w₂
  field_simp
  ring

theorem binary {q L G g₁ g₂ A B : ℝ} (hq : 0 < q)
    (h₁ : g₁ ≤ G → L < A) (h₂ : g₂ ≤ G → L < B)
    (obs : w₁ q*A+w₂ q*B ≤ (w₁ q+w₂ q)*L) : G < max g₁ g₂ := by
  by_contra! h
  obtain ⟨hg₁,hg₂⟩ := max_le_iff.mp h
  rw [add_mul] at obs
  exact (not_lt.mpr obs) (add_lt_add
    (mul_lt_mul_of_pos_left (h₁ hg₁) (by unfold w₁; positivity))
    (mul_lt_mul_of_pos_left (h₂ hg₂) (by unfold w₂; positivity)))

theorem unknown_ratio {q L G g₁ g₂ A B : ℝ} (hq : 0 < q) (hL : 0 ≤ L)
    (h₁ : g₁ ≤ G → L < A) (h₂ : g₂ ≤ G → L < B)
    (obs : w₁ q*A+w₂ q*B ≤ L) : G < max g₁ g₂ := by
  have hw : 1 ≤ w₁ q + w₂ q := by
    apply sub_nonneg.mp
    rw [weight_sum hq]
    positivity
  exact binary hq h₁ h₂ (obs.trans (le_mul_of_one_le_left hL hw))

end
end TidalGravity.Binary
