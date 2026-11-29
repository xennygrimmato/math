import PortsLean.FiltTheoremA

/-!
# Axiom check for the Theorem A files

`lake build PortsLean.FiltAxioms` (or `lake env lean PortsLean/FiltAxioms.lean`) prints, for each
theorem below, the axioms it depends on. Expected for every line:
`[propext, Classical.choice, Quot.sound]`.
-/

open PortsLean.FiltA

-- L1: arithmetic
#print axioms tendsto_sGen
#print axioms tendsto_sOne
#print axioms tendsto_sZero
#print axioms valA_eq
#print axioms valA_lt
#print axioms valA_lt_cap
#print axioms tendsto_valA_pow
#print axioms valA_le_limit
-- L3a: the filtration space
#print axioms isFiltration_stdFilt
#print axioms finrank_stdFilt_inf
#print axioms sum_eq_of_stdFilt_eq
#print axioms filtDist_stdFilt
-- L3b: distances
#print axioms filtDist_subFilt
#print axioms dist_point_point
#print axioms isDistOf_legGen
#print axioms isDistOf_legGen_point
#print axioms isDistOf_legOne
#print axioms isDistOf_legOne_point
#print axioms isDistOf_legOne_point_off
#print axioms isFiltration_leg3
#print axioms isFiltration_subFilt
-- L2: the net
#print axioms nodePlane_disjoint
#print axioms generic_iff_rank
#print axioms rk1_plane_le
#print axioms evalBij
#print axioms card_ker_slope
#print axioms card_generic
#print axioms card_rank_one
-- L4: placement, cap, Theorem A
#print axioms prop_2_1
#print axioms saving_gen
#print axioms saving_one
#print axioms saving_zero
#print axioms delta_placementA
#print axioms ratio_placementA
#print axioms theoremA_placement
#print axioms value_placementA_lt
#print axioms tendsto_value_placementA
#print axioms cap_two
#print axioms card_filter_eq_sum_deg
#print axioms cap_balanced_crossing
#print axioms net_balanced
#print axioms cap_net
#print axioms value_generic
#print axioms tendsto_value_generic
#print axioms genAll_balanced
#print axioms cap_genAll
#print axioms theoremA_lower
#print axioms theoremA_lower_filtDist
#print axioms theoremA_upper
#print axioms theoremA
#print axioms theoremA_iSup
#print axioms theoremA_F2
