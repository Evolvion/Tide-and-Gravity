import TidalGravity.Propagation

/-!
Algebra for a static electric tide. The derivatives in `change_of_variables`
are with respect to log radius before changing to log (radius times lapse).
-/
namespace TidalGravity.Comparison
noncomputable section

/-- h is the radial metric coefficient after conformal rescaling. -/
def geom (h x : ℝ) : ℝ := 2*h*(h+2*x-1)

/-- r denotes √h in this formula. -/
def flow (L r x U : ℝ) : ℝ := L*x/r + U - r^3*U^2/x
def coeff (r x B U : ℝ) : ℝ := 1-r^3*(B+U)/x

/-- t = √f and q = (E+3P)/(m/r+P). The rates are divided by 1+g
when changing clocks. The two right sides eliminate both q and b. -/
theorem change_of_variables {t g : ℝ} (ht : 0 < t) (hg : 0 < g)
    (L Y q b : ℝ) (hs : t^2*(1+2*g) = 1+2*t^2*g*b) :
    let a := (q-1)+(q-2*b-2)*g
    let d := (1-q+2*b)*g
    let y := L/t^2 + Y*(3-2*q+(2+q-2*b)*g-Y)
    let r := 1/(t*(1+g))
    let x := (g/(1+g))^2
    let U := g^2*t^3*Y
    (-2*r^2*(d+g*a/(1+g)))/(1+g) = geom (r^2) x ∧
    g^2*t^3*((2*a+3*d)*Y+y)/(1+g) = flow L r x U := by
  dsimp only [geom, flow]
  constructor
  · field_simp
    linarith only [hs]
  · field_simp
    ring

/-- The reference-minus-star gap has this exact forcing. -/
theorem gap_identity {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hz : 0 < z)
    (L h B U d : ℝ) (ref : d*geom h z = flow L r z B) :
    d*geom h x - flow L r x U =
      coeff r x B U * (B-U) +
      (z-x)*(L/r+r^3*B^2/(x*z)-4*h*d) := by
  rw [show d*geom h x = flow L r z B - 4*h*d*(z-x) by
        rw [← ref]; unfold geom; ring]
  unfold coeff flow
  field_simp
  ring

/-- The prefactor includes the two unit-leading vacuum basis functions and
the odd double factorial. Increasing projected flux decreases the tide. -/
theorem matching {A S y d T u v : ℝ} (ha : 0 < A) (hs : 0 < S)
    (hpos : 0 < y) (hd : d < 0) (hg : 0 < T)
    (eq : u = S*y) (uv : u < S*v) :
    A*((T-v)/(v-d)) < A*((T-y)/(y-d)) := by
  rw [eq] at uv
  have yv := lt_of_mul_lt_mul_left uv hs.le
  apply mul_lt_mul_of_pos_left _ ha
  rw [div_lt_div_iff₀ (by linarith : 0 < v-d) (by linarith : 0 < y-d)]
  nlinarith only [mul_pos (sub_pos.mpr yv) (show 0 < T-d by linarith)]

end
end TidalGravity.Comparison
