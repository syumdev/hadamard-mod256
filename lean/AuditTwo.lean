import Two

-- two-sided general lemmas: standard axioms only
#print axioms Hadamard128.isMH2_of_exact
#print axioms Hadamard128.gram_comm_of_exact
#print axioms Hadamard128.rowOnly_not_col
#print axioms Hadamard128.not_mh_imp_mh2
#print axioms Hadamard128.Qof_smul
#print axioms Hadamard128.Qof_mul_U
#print axioms Hadamard128.Qof_isCoupling
#print axioms Hadamard128.composed_transpose
#print axioms Hadamard128.composed_isMH2
#print axioms Hadamard128.coreData2_of_MH2
#print axioms Hadamard128.compose_from_inputs2
#print axioms Hadamard128.residue_induction2
#print axioms Hadamard128.mh2Exists_pow_two_mul
#print axioms Hadamard128.gsArray_transpose
#print axioms Hadamard128.gs_gram_col
#print axioms Hadamard128.gs_gram_gen_col
#print axioms Hadamard128.multigroup_exists2
#print axioms Hadamard256.checkGSN_sound2
#print axioms Hadamard256.universal_of_rules256_two
#print axioms Hadamard256.patch4_transpose
#print axioms Hadamard256.patch4_isMH2
#print axioms Hadamard256.bordered_isMH2
#print axioms Hadamard256.L4.checkAbel_sound2
#print axioms Hadamard256.L4.checkBord_sound2
#print axioms Hadamard256.L4.checkHad0_sound2
#print axioms Hadamard256.inflate_transpose
#print axioms Hadamard256.isMH2_inflate
#print axioms Hadamard256.corner_select_gen2
#print axioms Hadamard256.exact_corner4_2
#print axioms Hadamard256.exact_corner2_2
#print axioms Hadamard256.kitI_isMH2
#print axioms Hadamard256.kitII_isMH2
#print axioms Hadamard256.rank4_isMH2
#print axioms Hadamard256.rank4_of_hadamard2
#print axioms Hadamard256.rank2_step2
#print axioms Hadamard256.cpatch_isMH2
#print axioms Hadamard256.cpatch_step2
#print axioms Hadamard256.conf_mhExists2
#print axioms Hadamard256.complex_inflate2
#print axioms Paley.paley2_orders
#print axioms Hadamard256.remainingOrders5_eq
-- conditional two-sided theorem: only the couplings certificate
#print axioms Hadamard256.universal256_two_of
-- families
#print axioms Hadamard256.Words.mh2_gs
#print axioms Hadamard256.ClassicalGS.mh2_classical_gs
#print axioms Miyamoto.l5_orders2
#print axioms Hadamard256CW.l6_mh2
#print axioms Hadamard256.L4.l4_all_orders2
#print axioms Hadamard256.Dense.dense2_orders2
#print axioms Hadamard256.infl54_2
#print axioms Hadamard256.base_two
-- the main theorem
#check @Hadamard256.universal256_two
#check @Hadamard256.universal256_two_of
#check @Hadamard128.MH2Exists
#print Hadamard128.MH2Exists
#print Hadamard128.IsMH2
#print axioms Hadamard256.universal256_two
