import PhysicsLab

/-! Fails if a listed theorem is missing or uses any axiom other than Lean's three standard ones. -/

open Lean Elab Command

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``PhysicsLab.Repair.theorem_f,
      ``PhysicsLab.Repair.entropy_production,
      ``PhysicsLab.Repair.ball_flux,
      ``PhysicsLab.Repair.graph_exit_bound,
      ``PhysicsLab.Repair.path_flux,
      ``PhysicsLab.Repair.rail_transport,
      ``PhysicsLab.Repair.tether_separation,
      ``PhysicsLab.Repair.transport_views,
      ``PhysicsLab.Repair.central_rates,
      ``PhysicsLab.Repair.route_odds,
      ``PhysicsLab.Repair.marker_pair_count,
      ``PhysicsLab.Repair.rail_multiplicities,
      ``PhysicsLab.Repair.marker_routes,
      ``PhysicsLab.Repair.marker_flux,
      ``PhysicsLab.Repair.cycle_cover,
      ``PhysicsLab.Repair.eligible_density,
      ``PhysicsLab.Repair.patch_minimum,
      ``PhysicsLab.Repair.advance_attachment,
      ``PhysicsLab.Repair.patch_line,
      ``PhysicsLab.Repair.patch_marker,
      ``PhysicsLab.Repair.short_marker,
      ``PhysicsLab.Repair.patch_multiplicities,
      ``PhysicsLab.Repair.eligible_flux] do
    let axioms ← liftCoreM (collectAxioms name)
    for a in axioms do
      unless allowed.contains a do throwError "{name} uses the axiom {a}"
    logInfo m!"ok {name}"
