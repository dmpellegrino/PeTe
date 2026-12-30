import Bayart69

/- Run with lake env lean Audit.lean after building the project.
   Check Helson and the operator and clock namespaces listed below. -/
open Lean

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (fun acc n info =>
    if #[`Helson, `Helson.ClockData, `Helson.CutData, `Helson.FirmSym, `Helson.ShortSym].contains n.getPrefix && info.isTheorem then acc.push n else acc) #[]
  unless names.contains `Helson.main69 && names.contains `Helson.helson69 && names.contains `Helson.lower69 && names.contains `Helson.bayart69 do
    throwError "Missing two-sided estimates"
  unless names.contains `Helson.scale_upper68 && names.contains `Helson.helson_upper68 && names.contains `Helson.lower68 && names.contains `Helson.flux_energy68 do
    throwError "Missing upper bound or lower reduction"
  unless names.contains `Helson.upper_of_flux67 && names.contains `Helson.kwapien_limit67 && names.contains `Helson.kwapien_L2_limit67 do
    throwError "Missing radial reduction or Kwapien estimates"
  unless names.contains `Helson.slice_bound65 && names.contains `Helson.radial_slice65 && names.contains `Helson.haar_slice65 do
    throwError "Missing radial slice bound"
  unless names.contains `Helson.contract65 && names.contains `Helson.bare_deriv65 && names.contains `Helson.bare_limit65 do
    throwError "Missing contractivity estimates"
  unless names.contains `Helson.endpoint_two64 && names.contains `Helson.path_lemma64 && names.contains `Helson.boundary_limit64 && names.contains `Helson.final_mass64 && names.contains `Helson.reduction64 do
    throwError "Missing weighted path lemma"
  unless names.contains `Helson.mass_deriv63 && names.contains `Helson.growth63 && names.contains `Helson.endpoint_coeff63 && names.contains `Helson.endpoint_limit63 do
    throwError "Missing path estimates"
  unless names.contains `Helson.averaged_multiplier62 && names.contains `Helson.decreasing62 && names.contains `Helson.orbit_bound62 && names.contains `Helson.weighted_identity62 do
    throwError "Missing averaged logarithmic multiplier"
  unless names.contains `Helson.section_average61 && names.contains `Helson.summed_loss61 && names.contains `Helson.section_orbit61 && names.contains `Helson.set_increment61 do
    throwError "Missing conditional marginal estimates"
  unless names.contains `Helson.fixed_multiplier && names.contains `Helson.disjoint_average && names.contains `Helson.averaged_reduction && names.contains `Helson.ell_average do
    throwError "Missing multiplier or averaging estimates"
  unless names.contains `Helson.polynomial_energy_bound && names.contains `Helson.polynomial_control && names.contains `Helson.local_residual do
    throwError "Missing polynomial energy bound"
  unless names.contains `Helson.polynomial_rotation_reduction && names.contains `Helson.pulled_motion && names.contains `Helson.concrete_fractional_sum && names.contains `Helson.fractional_poisson do
    throwError "Missing rotation reduction"
  unless names.contains `Helson.polynomial_remaining && names.contains `Helson.ClockData.kernel_uniform && names.contains `Helson.local_motion_gap && names.contains `Helson.ClockData.inner_mass do
    throwError "Missing full kernel estimate"
  unless names.contains `Helson.polynomial_early && names.contains `Helson.ClockData.kernel_tail_sum && names.contains `Helson.kernel_concentration && names.contains `Helson.ClockData.remainder_uniform do
    throwError "Missing kernel tail, concentration or radial bound"
  unless names.contains `Helson.integrated_projection_error && names.contains `Helson.original_sum && names.contains `Helson.original_weight && names.contains `Helson.projection_bound && names.contains `Helson.polynomial_projection do
    throwError "Missing transport or integrated projection estimate"
  unless names.contains `Helson.sum_slice_error do
    throwError "Missing summed slice estimate"
  unless names.contains `Helson.polynomial_concrete && names.contains `Helson.concrete_kernel_norm && names.contains `Helson.centerVector_small && names.contains `Helson.concrete_gap && names.contains `Helson.slice_remainder do
    throwError "Missing concrete kernel, slice or remainder bounds"
  unless names.contains `Helson.polynomial_two_energies && names.contains `Helson.ClockData.remainder_integrable && names.contains `Helson.ClockData.kernel_integrable && names.contains `Helson.marginal_escape_depth && names.contains `Helson.radial_time do
    throwError "Missing integrated energy or exceptional cost bounds"
  unless names.contains `Helson.polynomial_bounded_kernels && names.contains `Helson.ClockData.residual_moment && names.contains `Helson.ClockData.bad_integrable do
    throwError "Missing weighted integrability results"
  unless names.contains `Helson.polynomial_three_costs && names.contains `Helson.ClockData.projected_energy && names.contains `Helson.ClockData.exceptional_bound do
    throwError "Missing projected energy decomposition"
  unless names.contains `Helson.ClockData.total_loss_bound && names.contains `Helson.ClockData.budget do
    throwError "Missing projection error estimates"
  logInfo m!"Direct Helson declarations: {(names.filter (fun n => n.getPrefix == `Helson)).size}"
  unless names.contains `Helson.recentered_depth do
    throwError "Missing estimate for duration of outer region"
  unless names.contains `Helson.polynomial_budget && names.contains `Helson.weighted_window do
    throwError "Missing integrated estimates"
  unless names.contains `Helson.regular_commute && names.contains `Helson.family_tail_bound do
    throwError "Missing commutation or joint estimate"
  unless names.contains `Helson.cross_energy && names.contains `Helson.family_tail_of_commute do
    throwError "Missing cross-coordinate energy bound"
  unless names.contains `Helson.family_tail && names.contains `Helson.cross_cut && names.contains `Helson.rejected_mass do
    throwError "Missing coordinate family estimates"
  unless names.contains `Helson.bergman_tail && names.contains `Helson.joint_loss && names.contains `Helson.coordinate_order do
    throwError "Missing joint estimates"
  unless names.contains `Helson.coordinate_regular && names.contains `Helson.product_regular && names.contains `Helson.coord_ae do
    throwError "Missing product or Bergman coordinate estimates"
  unless names.contains `Helson.indicator_pair do
    throwError "Missing indicator operators"
  unless names.contains `Helson.cut_energy && names.contains `Helson.reg_loss && names.contains `Helson.reg_bounds do
    throwError "Missing cut or operator estimates"
  unless names.contains `Helson.raw_spectrum && names.contains `Helson.raw_disk_split do
    throwError "Missing measurable energy bounds"
  unless names.contains `Helson.mazur_spectrum && names.contains `Helson.disk_split do
    throwError "Missing Fourier representation or energy splitting"
  unless names.contains `Helson.regularized_stability do
    throwError "Missing the marginal stability theorem"
  unless names.contains `Helson.rotation_of_profile do
    throwError "Missing the rotation theorem from the differential profile"
  unless names.contains `Helson.joint_nonneg && names.contains `Helson.radial_comparison do
    throwError "Missing the joint deficit or radial comparison"
  unless names.contains `Helson.smooth_log_subharmonic && names.contains `Helson.band_energy do
    throwError "Missing the logarithmic Laplacian or energy estimate"
  unless names.contains `Helson.levels_of_isoperimetry &&
      names.contains `Helson.rotation_of_isoperimetry do
    throwError "Missing the reductions to hyperbolic isoperimetry"
  unless names.contains `Helson.isoperimetry_of_flux do
    throwError "Missing the reduction to divergence tests"
  unless names.contains `Helson.circle_flux && names.contains `Helson.disk_cheeger do
    throwError "Missing radial calibrations"
  unless names.contains `Helson.flux_remove_holes && names.contains `Helson.flux_ae_cover do
    throwError "Missing flux localization or exhaustion"
  unless names.contains `Helson.connected_levels && names.contains `Helson.rotation_of_connected do
    throwError "Missing the reduction to connected compact sets"
  unless names.contains `Helson.strip_integral && names.contains `Helson.strip_bound do
    throwError "Missing the strip integral or bound"
  unless names.contains `Helson.strip_rectangle do
    throwError "Missing the integrated strip inequality"
  unless names.contains `Helson.strip_limit do
    throwError "Missing the half-plane limit inequality"
  unless names.contains `Helson.half_plane_levels do
    throwError "Missing the connected level inequality in the half-plane"
  unless names.contains `Helson.half_plane_general do
    throwError "Missing the unrestricted half-plane inequality"
  unless names.contains `Helson.disk_levels && names.contains `Helson.disk_capacity do
    throwError "Missing the unconditional disk inequalities"
  unless names.contains `Helson.disk_log_levels && names.contains `Helson.disk_joint && names.contains `Helson.disk_rotation do
    throwError "Missing the applications to levels and rotations"
  unless names.contains `Helson.log_representation && names.contains `Helson.homogeneous_log_pair do
    throwError "Missing the logarithmic multiplier representation"
  unless names.contains `Helson.log_cut do
    throwError "Missing the logarithmic multiplier tail bound"
  unless names.contains `Helson.mazur_point && names.contains `Helson.energy_reverse do
    throwError "Missing the two angular comparisons"
  unless names.contains `Helson.energy_time_integrable && names.contains `Helson.angular_multiplier do
    throwError "Missing the integrated small-time estimate"
  unless names.contains `Helson.rejected_product_bound && names.contains `Helson.rejected_meas do
    throwError "Missing the integrated rejection estimate"
  unless names.contains `Helson.torus_split && names.contains `Helson.regular_error do
    throwError "Missing torus and regularization estimates"
  unless names.contains `Helson.escapeKL && names.contains `Helson.rejectionKL do
    throwError "Missing escape KL or its application to rejected mass"
  unless names.contains `Helson.escape_remainder && names.contains `Helson.radial_mass_bound do
    throwError "Missing estimates for the escape remainder"
  unless names.contains `Helson.part_bound && names.contains `Helson.rank_integral do
    throwError "Missing rank and mass estimates"
  unless names.contains `Helson.integrated_rejection && names.contains `Helson.full_bound do
    throwError "Missing integrated coordinate test"
  unless names.contains `Helson.polynomial_scale_gap && names.contains `Helson.orbit_entropy do
    throwError "Missing orbit estimates"
  let collect : Lean.CollectAxioms.M Unit := names.forM Lean.CollectAxioms.collect
  let (_, s) := ((collect.run env).run {})
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in s.axioms do
    unless allowed.contains a do
      throwError "Unexpected axiom: {a}"
  logInfo m!"Checked {names.size} Helson theorems. Axioms: {s.axioms}"
