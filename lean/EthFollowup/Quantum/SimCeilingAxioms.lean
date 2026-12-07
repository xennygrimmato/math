import EthFollowup.Quantum.SimCeiling

/-! Axiom audit for `EthFollowup.Quantum.SimCeiling`: each result should depend only on
`propext`, `Classical.choice`, `Quot.sound`. -/

open EthFollowup.Quantum

#print axioms sc_sqrt2_int
#print axioms sc_omega_indep
#print axioms sc_sum_re
#print axioms sc_sum_im
#print axioms sc_acc_eq
#print axioms sc_pacc_re
#print axioms sc_pacc_zero_iff
#print axioms sc_pacc_one_iff
#print axioms sc_twoCount_accCircuit_ge
#print axioms sc_gate_budget_le
#print axioms sc_ceiling_core
#print axioms sc_delta_exponent
#print axioms sc_delta_step_bound
