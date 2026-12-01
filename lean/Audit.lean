import Hadamard256

-- general lemmas (M128 copies, any modulus) and new general results: standard axioms only
#print axioms Hadamard128.multigroup_exists
#print axioms Hadamard128.gs_gram
#print axioms Hadamard128.compose_from_inputs
#print axioms Hadamard128.coreData_of_MH
#print axioms Hadamard128.mhExists_pow_two_mul
#print axioms Hadamard128.residue_induction
#print axioms Hadamard256.checkGSN_sound
#print axioms Hadamard256.universal_of_rules256
-- ledger facts: kernel decide only
#print axioms Hadamard256.ledger_arith
#print axioms Hadamard256.baseOrders_mem
#print axioms Hadamard256.baseOrders_length
#print axioms Hadamard256.baseOrders_nodup
#print axioms Hadamard256.baseOrders_max
#print axioms Hadamard256.classes_length
#print axioms Hadamard256.classes_cover
#print axioms Hadamard256.classes_sub
#print axioms Hadamard256.classes_nodup
#print axioms Hadamard256.remainingOrders_length
-- certificates: native_decide axioms appear here
#print axioms Hadamard256.coupling_exists
#print axioms Hadamard256.Words.mh_gs
-- the conditional main theorems
#check @Hadamard256.universal256_of
#check @Hadamard256.universal256_of_remaining
#print axioms Hadamard256.universal256_of
#print axioms Hadamard256.universal256_of_remaining
-- Paley track (standard axioms only) and classical GS words
#print axioms Paley.paley_orders
#print axioms Hadamard256.ClassicalGS.mh_classical_gs
#check @Hadamard256.universal256_of_remaining2
#print axioms Hadamard256.universal256_of_remaining2
-- informational (evaluation, not a proof): size of the remaining hypothesis
#eval Hadamard256.remainingOrders2.length
-- Track L3: general lemmas (standard axioms only)
#print axioms Hadamard256.inflate_gram
#print axioms Hadamard256.isMH_inflate
#print axioms Hadamard256.exact_corner4
#print axioms Hadamard256.exact_corner2
#print axioms Hadamard256.rank4_step
#print axioms Hadamard256.rank2_step
#print axioms Hadamard256.cpatch_step
#print axioms Hadamard256.cpatch_isMH
#print axioms Hadamard256.hloc_of_check
#print axioms Hadamard256.bordered_isMH
#print axioms Hadamard256.conference_realify
#print axioms Hadamard256.complex_realify
#print axioms Hadamard256.conf_inflate
#print axioms Hadamard256.conf_corner_select
#print axioms Hadamard256.complex_inflate
#print axioms Hadamard256.kitI_isMH
#print axioms Hadamard256.kitII_isMH
#print axioms Hadamard256.kitConf_isConf
#print axioms Hadamard256.gs4_isMH
-- Track L3: the 54 witnesses, and the merged conditional theorem
#print axioms Hadamard256.infl54
#print axioms Hadamard256.remainingOrders3_classical
#check @Hadamard256.universal256_of_remaining3
#print axioms Hadamard256.universal256_of_remaining3
#eval Hadamard256.remainingOrders3.length
-- Track L4 (abelian-group / bordered GS) and Track L5 (Miyamoto I)
#print axioms Hadamard256.L4.patch4_isMH
#print axioms Hadamard256.L4.checkAbel_sound
#print axioms Hadamard256.L4.checkBord_sound
#print axioms Hadamard256.L4.checkHad_sound
#print axioms Hadamard256.L4.l4_all_orders
#print axioms Miyamoto.miy_gram
#print axioms Miyamoto.miy_pm
#print axioms Miyamoto.miyamoto_hadamard
#print axioms Miyamoto.miyamoto_pp
#print axioms Hadamard256.bordered_exact
#print axioms Hadamard256.circ_set_commZ
#print axioms Miyamoto.exact_of_gs
#print axioms Miyamoto.exact_of_bordered
#print axioms Miyamoto.l5_orders
#check @Hadamard256.universal256_of_remaining4
#print axioms Hadamard256.universal256_of_remaining4
#eval Hadamard256.remainingOrders4.length
-- Track L6 (Cooper–Wallis)
#print axioms Hadamard256CW.cw_hadamard
#print axioms Hadamard256CW.kron4_gram
#print axioms Hadamard256CW.gs_circ_gram
#print axioms Hadamard256CW.Cm_gram
#print axioms Hadamard256CW.turyn_W
#print axioms Hadamard256CW.cw_turyn
#print axioms Hadamard256CW.cw_explicit
#print axioms Hadamard256CW.amic_of_check
#print axioms Hadamard256CW.sum_of_check
#print axioms Hadamard256CW.pm_of_check
#print axioms Hadamard256CW.T_of_corr
#print axioms Hadamard256CW.l6_mh
#check @Hadamard256.universal256_of_remaining5
#print axioms Hadamard256.universal256_of_remaining5
#eval Hadamard256.remainingOrders5
-- the two dense certificates and the unconditional theorem
#print axioms Hadamard256.Dense.dense_orders2
#print axioms Hadamard256.remainingOrders5_eq
#check @Hadamard256.universal256
#print axioms Hadamard256.universal256
