import EthFollowup.Quantum.DetectorCircuit

/-! Axiom audit for `EthFollowup.Quantum.DetectorCircuit`: each main result should depend only on
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms EthFollowup.Quantum.dc_perm_of_gates
#print axioms EthFollowup.Quantum.dc_X_perm
#print axioms EthFollowup.Quantum.dc_CNOT_perm
#print axioms EthFollowup.Quantum.dc_ccz_mono
#print axioms EthFollowup.Quantum.dc_toffoli_perm
#print axioms EthFollowup.Quantum.dc_perm_injective
#print axioms EthFollowup.Quantum.dc_pacc_after_perm
#print axioms EthFollowup.Quantum.dc_R_perm
#print axioms EthFollowup.Quantum.dc_Rfun_flag
#print axioms EthFollowup.Quantum.dc_detector_pacc
#print axioms EthFollowup.Quantum.dc_detector_amplitude
#print axioms EthFollowup.Quantum.dc_twoCount_detector
#print axioms EthFollowup.Quantum.dc_hcount_detector
#print axioms EthFollowup.Quantum.dc_sum_pD_eq_amplitude
#print axioms EthFollowup.Quantum.dc_twoCount_bigCircuit
#print axioms EthFollowup.Quantum.dc_hcount_bigCircuit
#print axioms EthFollowup.Quantum.dc_sum_pD_eq_zero_iff_amplitude
#print axioms EthFollowup.Quantum.dc_soundness_amplitude
#print axioms EthFollowup.Quantum.dc_completeness_amplitude
