import EthFollowup.Quantum.ReversibleEncoder

/-! Axiom audit for `EthFollowup.Quantum.ReversibleEncoder`: each main result should depend only on
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms EthFollowup.Quantum.rev_Perm_append
#print axioms EthFollowup.Quantum.rev_Perm_list
#print axioms EthFollowup.Quantum.rev_mono_X
#print axioms EthFollowup.Quantum.rev_mono_cnot
#print axioms EthFollowup.Quantum.rev_toffCore_mono
#print axioms EthFollowup.Quantum.rev_toffoliD_op
#print axioms EthFollowup.Quantum.rev_toffoli_op
#print axioms EthFollowup.Quantum.rev_toffoliD_twoCount
#print axioms EthFollowup.Quantum.rev_toffoliD_hcount
#print axioms EthFollowup.Quantum.rev_gateC_perm
#print axioms EthFollowup.Quantum.rev_gates_perm
#print axioms EthFollowup.Quantum.rev_F_spec
#print axioms EthFollowup.Quantum.rev_compile_spec
#print axioms EthFollowup.Quantum.rev_compile_twoCount
#print axioms EthFollowup.Quantum.rev_compile_hcount
#print axioms EthFollowup.Quantum.rev_det_EncSpec
#print axioms EthFollowup.Quantum.rev_det_counts
#print axioms EthFollowup.Quantum.rev_dc_EncSpec
#print axioms EthFollowup.Quantum.rev_dc_counts
