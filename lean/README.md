# Lean proof of the tidal bound

Start with [TidalGravity.lean](TidalGravity.lean). The file states the results in terms of the metric perturbation and its vacuum-side derivative at the surface. The response is the ratio of the decaying and growing amplitudes divided by $(2\ell-1)!!$. The stellar order is $\ell=n+2$. With $n=0$ the observable is the usual dimensionless quadrupolar deformability. The star’s coordinate is $\tau=\log[(r\zeta)/(R\zeta_R)]$, increasing from minus infinity to the free surface at zero.

## Reproduce

Lean `v4.35.0-rc3` and mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e` are pinned by the toolchain and Lake manifest. Install [Elan](https://github.com/leanprover/elan) if needed. Run from this directory. The first command retrieves the dependency cache on a fresh checkout. Retain the supplied manifest.

```sh
lake exe cache get
make formal
```

The build treats warnings as errors. [Audit.lean](Audit.lean) checks that the project's modules are present, inspects the dependencies of each declaration including private proofs, and permits only `propext`, `Classical.choice` and `Quot.sound`. A placeholder proof would introduce an unapproved axiom. An all-project module list check is also in [the snapshot checker](../checks/verify.py).

### Additional kernel checks

```sh
LEAN_NUM_THREADS=2 lake env leanchecker --verbose TidalGravity
python3 -B replay.py
```

The first command asks Lean’s own kernel to replay the compiled project modules. The second runs the independently implemented Lean4Lean and Nanoda checkers on the same plain-text proof export. It needs Python 3.10+ and the toolchain binaries `leanexport`, `lean4lean` and `nanoda_bin`. The roughly 340 MB temporary export includes the named targets in [replay.py](replay.py), the `#print axioms` list and the dependencies these proofs use, including library declarations. It is regenerated on each run and is not included in the repository. This replay covers that dependency closure. The first command and the axiom audit cover the complete project.

## Read the proof

| Question | Entry points |
| --- | --- |
| What is assumed? | [MetricTide.Input](TidalGravity/MetricTide.lean) gives the sign, interface, central trace and differential hypotheses. The five rates are for mass, pressure, density, metric perturbation and its log-radius derivative. |
| Can the perturbation vanish? | `Input.no_node` and `Input.project` in the same file prove positivity and derive the regular projected equation. [NoNode](TidalGravity/NoNode.lean) handles first contact on a compact annulus. |
| How does gravity enter? | [Field](TidalGravity/Field.lean), [Interior](TidalGravity/Interior.lean) and [Star](TidalGravity/Star.lean) give the clock condition, change of variable, allowable metric range and strict comparison. |
| Where does the comparison curve come from? | [Reference](TidalGravity/Reference.lean), [Existence](TidalGravity/Existence.lean) and [Ordering](TidalGravity/Ordering.lean) construct and order the singular branches. [Shell](TidalGravity/Shell.lean) proves the positive weighted integral. |
| How are the exterior modes fixed? | [Growing](TidalGravity/Growing.lean), [Decaying](TidalGravity/Decaying.lean) and [Multipoles](TidalGravity/Multipoles.lean) construct both normalized modes. [Exterior](TidalGravity/Exterior.lean) proves vacuum transport and order reversal. |
| Does that match the measured tide? | [Matching](TidalGravity/Matching.lean) verifies the exterior metric equation and unit leading powers. `MetricTide.Matches` asks for a common normalization matching $H$ and $J_{\mathrm{out}}=J_{\mathrm{in}}-(E_{\mathrm{in}}/C)H$. `Input.matches_iff` proves equivalence to the flux formula, including a finite surface density. [Hinderer](TidalGravity/Hinderer.lean) proves equivalence to the [corrected Eq. 23](https://arxiv.org/abs/0711.2420) and positivity of its denominator. |
| Is the limit attained? | [Sharpness](TidalGravity/Sharpness.lean) constructs approximants, [SoundSpeed](TidalGravity/SoundSpeed.lean) proves subluminality for $G\le1$, and [Reconstruction](TidalGravity/Reconstruction.lean) lifts them back to the original equations. `mainBound` proves the strict inequality and unattained infimum. |
| What is special about one? | [Unit](TidalGravity/Unit.lean), [Schwarzschild](TidalGravity/Schwarzschild.lean) and [Normalization](TidalGravity/Normalization.lean) identify $L_{*,2}(1)$ and enclose it with rational endpoints. |
| What follows from an observation? | [Consequences](TidalGravity/Consequences.lean) proves the circular-orbit conditions and the stronger-than-surface inference. `binaryCorollary` in the root module includes the measured mass ratio and the weaker ratio-free test. |
| What does radial stability require? | [Radial](TidalGravity/Radial.lean) proves from the pulsation equation that a positive regular zero-frequency solution with positive surface flux excludes nonpositive squared frequencies. The example's two signs are checked in [S10's interval code](../validation/light/causal.cpp). |

## Boundary of the proof

The physical equations and equilibrium transmission rule are inputs. The criterion for a circular null orbit is expressed as the null condition and the radial Euler–Lagrange equation with fixed time and azimuthal velocities on the equator. The proof does not formalize Einstein’s equations from differential geometry, a gravitational-wave likelihood, the instability of the approximating sequence, nonradial stability or the numerical enclosures. The regular sequence establishes sharpness over the stated fluid class. Sharpness with a stability restriction remains open.
