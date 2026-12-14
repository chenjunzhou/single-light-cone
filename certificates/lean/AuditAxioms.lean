module

-- `import all` loads actual declaration kinds instead of the public axiom stubs.
import all SingleLightConeV41Cert
import all GoldstoneMatching
import all FiniteRecord
import all JTAether
import all TT15
import all Trilemma

/-! Enumerate each certificate module's direct declarations, then query every public
certificate and helper definition with `#print axioms`. -/
run_cmd do
  let env ← Lean.getEnv
  for modName in [`SingleLightConeV41Cert, `GoldstoneMatching, `FiniteRecord, `JTAether, `TT15, `Trilemma] do
    let some idx := env.getModuleIdx? modName
      | throwError m!"Certificate module missing: {modName}"
    let mod := env.header.moduleData[idx.toNat]!
    for ci in mod.constants do
      let kind ← match ci with
        | .axiomInfo _ => throwError m!"Unexpected direct axiom: {ci.name}"
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "definition"
        | .opaqueInfo _ => pure "opaque"
        | _ => pure "other"
      unless ci.name.isInternal do
        Lean.logInfo m!"certificate-declaration {kind} {ci.name}"

#print axioms GoldstoneMatching.radial_resolvent_split
#print axioms GoldstoneMatching.cartesian_zero_momentum_cancellation
#print axioms GoldstoneMatching.parameter_null_projection
#print axioms GoldstoneMatching.resummation_ratio_bounds
#print axioms GoldstoneMatching.resummed_factor_pos
#print axioms GoldstoneMatching.quartic_projection_field_redefinition
#print axioms GoldstoneMatching.curvature_flip_threshold
#print axioms JTAether.future_aether_unit_norm
#print axioms JTAether.disformal_ef_determinant
#print axioms JTAether.split_positive_roots_same_surface_gravity
#print axioms SingleLightConeV41Cert.dual_speed_rotation_combination
#print axioms SingleLightConeV41Cert.sl2_basis_det_exact
#print axioms SingleLightConeV41Cert.alternating_boost_elliptic_interval
#print axioms SingleLightConeV41Cert.tolman_oneway_and_twoway_inversion
#print axioms SingleLightConeV41Cert.qca_cone_ordering_and_tolman_benchmark
#print axioms SingleLightConeV41Cert.rg_counterexample_exact_exposure
#print axioms SingleLightConeV41Cert.rg_generalized_marginal_exposure_exact
#print axioms SingleLightConeV41Cert.logistic_exposure_differential_identity
#print axioms SingleLightConeV41Cert.gny_global_velocity_beta_exact
#print axioms SingleLightConeV41Cert.gny_fixed_point_slope_N4
#print axioms SingleLightConeV41Cert.lyapunov_tanh_edge_lower_bound
#print axioms SingleLightConeV41Cert.lyapunov_network_four_thirds_exact
#print axioms SingleLightConeV41Cert.B_cross
#print axioms SingleLightConeV41Cert.B_cross_bounds
#print axioms SingleLightConeV41Cert.B_cross_sq
#print axioms SingleLightConeV41Cert.static_fold_thresholds_exact
#print axioms SingleLightConeV41Cert.static_fold_n_ge_4_positive
#print axioms SingleLightConeV41Cert.single_record_matter_obstruction
#print axioms SingleLightConeV41Cert.record_quotient_factorization_necessity
#print axioms SingleLightConeV41Cert.dewitt_rank_drop_mechanism
#print axioms SingleLightConeV41Cert.qfi_trace_mode_bound
#print axioms SingleLightConeV41Cert.disformal_rest_energy_exact
#print axioms SingleLightConeV41Cert.einstein_aether_healthy_open_ball
#print axioms SingleLightConeV41Cert.cherenkov_phase_space_integral_exact
#print axioms SingleLightConeV41Cert.graviton_decay_phase_space_integral_exact
#print axioms SingleLightConeV41Cert.one_loop_tt_uv_plateau_integral
#print axioms SingleLightConeV41Cert.donald_mixture_relative_entropy_bound
#print axioms SingleLightConeV41Cert.slice_entanglement_modular_ratio
#print axioms SingleLightConeV41Cert.ads2_isothermal_split_horizons
#print axioms SingleLightConeV41Cert.replica_branch_point_vanishing
#print axioms FiniteRecord.moment
#print axioms FiniteRecord.full_moment_record_injective
#print axioms FiniteRecord.response_gap_le_twice_uniform_error
#print axioms FiniteRecord.three_node_separation
#print axioms TT15.tt_plateau_moment
#print axioms TT15.threshold_rational_reduction
#print axioms TT15.threshold_angular_integral
#print axioms TT15.tt_plateau_normalization
#print axioms TT15.edge_subtracted_value_log_ratio
#print axioms TT15.edge_shell_product_tends_zero
#print axioms Trilemma.ball_weight_radial_integral
#print axioms Trilemma.uv_symplectic_product_speed_invariant
#print axioms Trilemma.equilibrium_forces_inverse_speed_coupling_and_eotvos
#print axioms Trilemma.bianchi_divergence_obstruction
#print axioms Trilemma.constrained_aether_lapse_identity
#print axioms Trilemma.conformal_dilaton_trace_sign_conflict
