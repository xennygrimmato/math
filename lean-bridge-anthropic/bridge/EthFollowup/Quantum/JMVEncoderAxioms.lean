import EthFollowup.Quantum.JMVEncoder

open EthFollowup.Quantum

-- Task 1: decision-tree model and single-tree compiler
#print axioms jmv_build
#print axioms jmv_build_out
#print axioms jmv_build_pres
#print axioms jmv_sz_le

-- Task 2: family compiler and its correctness
#print axioms jmv_famWire_spec
#print axioms jmv_famSize_le

-- Task 3: capstone (the remaining hypothesis is ONLY JMVData)
#print axioms rowC_fromJMV
#print axioms rowC_fromJMV_soundness
#print axioms rowC_fromJMV_twoCount
