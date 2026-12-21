import Detmc

/-!
# Axiom audit with hard whitelist check (first and second stage)

Run with `lake env lean Audit.lean`. The `run_cmd` below collects, for each of
the **35** audited declarations, the transitive axioms via `Lean.collectAxioms`,
enforces the whitelist `propext, Classical.choice, Quot.sound`, prints every
declaration name with its dependency list, and reports the total count. Any
axiom outside the whitelist makes the audit `throwError`, so
`lake env lean Audit.lean` exits non-zero and CI fails — this is the hard
check, not a passive `#print`.

The list is the **union** of the original sixteen first-stage declarations and
the nineteen second-stage entries: the assembled U-V-XYZ certificate, its
pipeline and exclusion, the consumed lemmas, the `densityProduct` regression
anchors, and the feasibility side of `UVJCone`. The 23 declarations audited
before are all contained (four of them are shared with the original sixteen).
-/

open Lean Elab Command

run_cmd
  let whitelist : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let decls : List Name :=
    [``DQMC.even_real_root,
     ``DQMC.kramers_det,
     ``DQMC.weight_nonneg,
     ``DQMC.Gaussian.hs,
     ``DQMC.fockTrace_eq_det,
     ``DQMC.Fock.rewrite_interaction,
     ``DQMC.Fock.gauge_unitary,
     ``DQMC.Fock.representative,
     ``DQMC.Cone.exists_iff,
     ``DQMC.Cone.isotropic_iff,
     ``DQMC.Rung.hopping_iff,
     ``DQMC.Rung.witness_iff,
     ``DQMC.Rung.sign,
     ``DQMC.Rung.Witness.sound,
     ``DQMC.Rung.bonding_det,
     ``DQMC.Rung.necessary_of_matches,
     -- second stage: assembled certificate, pipeline, exclusion
     ``DQMC.UVJ.Witness.sound,
     ``DQMC.UVJ.certified_of_region,
     ``DQMC.UVJ.excluded,
     ``DQMC.UVJ.excluded_axis_or_v,
     ``DQMC.UVJ.certified_zero,
     -- second stage: consumed lemmas and regression anchors
     ``DQMC.UVJ.rewrite_interaction,
     ``DQMC.UVJ.density_square_expand,
     ``DQMC.UVJ.density_square_eq,
     ``DQMC.UVJ.decomposition_eq,
     ``DQMC.UVJ.densityHSParameter_sq,
     ``DQMC.UVJ.density_field_invariant,
     ``DQMC.UVJ.generator_invariant,
     ``DQMC.UVJ.generator_dens,
     ``DQMC.UVJ.generator_aux,
     ``DQMC.UVJ.sign,
     ``DQMC.UVJ.densityProduct_anchors,
     -- feasibility side (UVJCone)
     ``DQMC.UVJ.witness_iff,
     ``DQMC.UVJ.Fits.region,
     ``DQMC.UVJ.witness_zero_iff]
  for declName in decls do
    let axioms ← collectAxioms declName
    let extra := axioms.filter (fun ax => !whitelist.contains ax)
    unless extra.isEmpty do
      throwError "{declName} depends on non-whitelisted axioms: {extra}"
    logInfo m!"{declName}: depends on axioms {axioms.toList}"
  logInfo m!"audit complete: {decls.length} declarations checked, \
    all within the standard whitelist [propext, Classical.choice, Quot.sound]"
