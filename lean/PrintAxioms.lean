-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import ManifoldResults
import ManifoldSpeed
import ManifoldFocal
import MarkedFibres

-- Main manifold theorems (Main Theorems 1, 2, 3 and Theorem finitecodes)
#check @MarkedFibres.Marked.neighbourhood_both
#print axioms MarkedFibres.Marked.neighbourhood_both
#check @MarkedFibres.Marked.bounded_count
#print axioms MarkedFibres.Marked.bounded_count
#check @MarkedFibres.Marked.finite
#print axioms MarkedFibres.Marked.finite
#check @MarkedFibres.Marked.main_speed_lower
#print axioms MarkedFibres.Marked.main_speed_lower
#check @MarkedFibres.Marked.main_speed_gap
#print axioms MarkedFibres.Marked.main_speed_gap
#check @MarkedFibres.Marked.main_focal_gap
#print axioms MarkedFibres.Marked.main_focal_gap

-- Key structural and analytic theorems across the manuscript
#check @MarkedFibres.angular_criterion
#print axioms MarkedFibres.angular_criterion
#check @MarkedFibres.Focal.Data.determinant
#print axioms MarkedFibres.Focal.Data.determinant
#check @MarkedFibres.ConstantCurvature.sharp
#print axioms MarkedFibres.ConstantCurvature.sharp
#check @MarkedFibres.Crossing.Pencil.crossing
#print axioms MarkedFibres.Crossing.Pencil.crossing
#check @MarkedFibres.LowRank.no_intermediate_rank_pow_two
#print axioms MarkedFibres.LowRank.no_intermediate_rank_pow_two
#check @MarkedFibres.SmallRangeFull.lowrank_dim3_rigidity
#print axioms MarkedFibres.SmallRangeFull.lowrank_dim3_rigidity
#check @MarkedFibres.Moment.moment_identity
#print axioms MarkedFibres.Moment.moment_identity
#check @MarkedFibres.Spectral.Data.exact_remainder
#print axioms MarkedFibres.Spectral.Data.exact_remainder
#check @MarkedFibres.ExactMatrix.exactremainder_eigenvalues_bridge
#print axioms MarkedFibres.ExactMatrix.exactremainder_eigenvalues_bridge
#check @MarkedFibres.Cone.ConeData.pinch_eq_zero
#print axioms MarkedFibres.Cone.ConeData.pinch_eq_zero
#check @MarkedFibres.Definite.definite_forces_equality
#print axioms MarkedFibres.Definite.definite_forces_equality
#check @MarkedFibres.SmallRange.inRange_dim_four
#print axioms MarkedFibres.SmallRange.inRange_dim_four
#check @MarkedFibres.SmallRange.spectral_contradiction
#print axioms MarkedFibres.SmallRange.spectral_contradiction
#check @MarkedFibres.LargeC.largeC_integral_bound
#print axioms MarkedFibres.LargeC.largeC_integral_bound
#check @MarkedFibres.FamilyDeficit.max_diameter_deficit
#print axioms MarkedFibres.FamilyDeficit.max_diameter_deficit
#check @MarkedFibres.AngularEndToEnd.chainangular_end_to_end
#print axioms MarkedFibres.AngularEndToEnd.chainangular_end_to_end
#check @MarkedFibres.StretchGap.stretchgap_unnormalized
#print axioms MarkedFibres.StretchGap.stretchgap_unnormalized
#check @MarkedFibres.StretchGap.isCompact_unit_mean
#print axioms MarkedFibres.StretchGap.isCompact_unit_mean
#check @MarkedFibres.StretchGap.extract_limit_of_unit_mean
#print axioms MarkedFibres.StretchGap.extract_limit_of_unit_mean
#check @MarkedFibres.StretchGap.singular_limit_of_vanishing_min_sv
#print axioms MarkedFibres.StretchGap.singular_limit_of_vanishing_min_sv
#check @MarkedFibres.StretchGap.unit_normalize_lipschitz
#print axioms MarkedFibres.StretchGap.unit_normalize_lipschitz
#check @MarkedFibres.AngularMass.unweighted_slope_interpolation
#print axioms MarkedFibres.AngularMass.unweighted_slope_interpolation
#check @MarkedFibres.FocalSingular.crossing_quadratic_identity
#print axioms MarkedFibres.FocalSingular.crossing_quadratic_identity
#check @MarkedFibres.ThreeTime.optimize_r_cube_root
#print axioms MarkedFibres.ThreeTime.optimize_r_cube_root
#check @MarkedFibres.Compactness.global_riccati_abs
#print axioms MarkedFibres.Compactness.global_riccati_abs
#check @MarkedFibres.Compactness.orthogonal_strong_L2_of_weak
#print axioms MarkedFibres.Compactness.orthogonal_strong_L2_of_weak
#check @MarkedFibres.Compactness.abs_log_pow_le
#print axioms MarkedFibres.Compactness.abs_log_pow_le
#check @MarkedFibres.PatchAnalysis.openpatch_decay
#print axioms MarkedFibres.PatchAnalysis.openpatch_decay
#check @MarkedFibres.LocalSpreadFull.geometric_cauchy_limit
#print axioms MarkedFibres.LocalSpreadFull.geometric_cauchy_limit
#check @MarkedFibres.LocalSpreadFull.box_const_of_coord_superlinear
#print axioms MarkedFibres.LocalSpreadFull.box_const_of_coord_superlinear
#check @MarkedFibres.WeakRoundFull.vitali_sublinear_lp_bound
#print axioms MarkedFibres.WeakRoundFull.vitali_sublinear_lp_bound
