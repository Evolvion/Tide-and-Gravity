import TidalGravity
import Lean.Util.CollectAxioms

/-! Inspect every loaded project declaration, including private proofs and
compiler-generated statements. Refuse an incomplete import list. -/
open Lean in
run_cmd do
  let env ← getEnv
  let safe : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `TidalGravity,
    `TidalGravity.Background,
    `TidalGravity.Binary,
    `TidalGravity.Comparison,
    `TidalGravity.Consequences,
    `TidalGravity.Decaying,
    `TidalGravity.Existence,
    `TidalGravity.Exterior,
    `TidalGravity.Family,
    `TidalGravity.Field,
    `TidalGravity.Growing,
    `TidalGravity.Hinderer,
    `TidalGravity.Interior,
    `TidalGravity.Limit,
    `TidalGravity.Matching,
    `TidalGravity.MetricTide,
    `TidalGravity.Multipoles,
    `TidalGravity.NoNode,
    `TidalGravity.Normalization,
    `TidalGravity.Optics,
    `TidalGravity.Ordering,
    `TidalGravity.Projection,
    `TidalGravity.Propagation,
    `TidalGravity.Radial,
    `TidalGravity.Realization,
    `TidalGravity.Reconstruction,
    `TidalGravity.Reference,
    `TidalGravity.RegularFlux,
    `TidalGravity.Schwarzschild,
    `TidalGravity.Sharpness,
    `TidalGravity.Shell,
    `TidalGravity.SoundSpeed,
    `TidalGravity.Star,
    `TidalGravity.Theorem,
    `TidalGravity.Unit]
  let mut seen : Array Name := #[]
  let mut inspected : Nat := 0
  let mut axioms : Array Name := #[]
  for moduleName in env.header.modules, entries in env.header.moduleData do
    let name := moduleName.module
    if name.getRoot != `TidalGravity then continue
    seen := seen.push name
    for declaration in entries.constants do
      inspected := inspected + 1
      for ax in (← collectAxioms declaration.name) do
        unless safe.contains ax do
          throwError m!"Unapproved dependency {ax} in {declaration.name}"
        unless axioms.contains ax do axioms := axioms.push ax
  for name in required do
    unless seen.contains name do throwError m!"Missing module {name}"
  logInfo m!"Checked {inspected} declarations across {seen.size} project modules."
  logInfo m!"Axioms in use {axioms}"

#print axioms TidalGravity.tidal_bound
#print axioms TidalGravity.multipole_bound
#print axioms TidalGravity.unit_value
#print axioms TidalGravity.light_orbits
#print axioms TidalGravity.binary_bound
#print axioms TidalGravity.binary_unknown_ratio
#print axioms TidalGravity.sharp
#print axioms TidalGravity.sharp_subluminal
#print axioms TidalGravity.shell_identity
#print axioms TidalGravity.Vacuum.electric
#print axioms TidalGravity.Vacuum.optical_value
#print axioms TidalGravity.Vacuum.same_response
#print axioms TidalGravity.Profile.Regular.shell_sign
#print axioms TidalGravity.sharp_strict
#print axioms TidalGravity.MetricTide.Input.no_node
#print axioms TidalGravity.MetricTide.Input.electric
#print axioms TidalGravity.MetricTide.Input.light_orbits
#print axioms TidalGravity.MetricTide.sharp
#print axioms TidalGravity.mainBound
#print axioms TidalGravity.opticalCorollary
#print axioms TidalGravity.binaryCorollary
#print axioms TidalGravity.MetricTide.Input.inside
#print axioms TidalGravity.MetricTide.Input.optical_test
#print axioms TidalGravity.MetricTide.Input.matches_iff
#print axioms TidalGravity.Vacuum.metric_rates
#print axioms TidalGravity.Vacuum.metric_normalization
#print axioms TidalGravity.MetricTide.Input.hinderer
#print axioms TidalGravity.Radial.positive_frequency
