import EthFollowup.Quantum.JMVTight

open EthFollowup.Quantum

-- 1. sharper compiler count (only output slots with `outs r ≠ none` cost a CNOT)
#print axioms jt_nOut_le
#print axioms jt_outGate_twoCount
#print axioms jt_addOut_twoCount
#print axioms jt_compile_twoCount

-- 2. the dc_EncSpec output map has exactly 3v + 3 copying slots, for every w
#print axioms jt_nOut_append
#print axioms jt_nOut_blk
#print axioms jt_nOut_dcOuts
#print axioms jt_dc_twoCount

-- 3. tightened capstone (no w in the gate count)
#print axioms jt_rowC_twoCount
#print axioms rowC_fromJMV_twoCount'
