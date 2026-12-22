import SVariationMultipliers

-- RandomSigns (17 declarations)
#print axioms SVariationMultipliers.sgn
#print axioms SVariationMultipliers.abs_sgn
#print axioms SVariationMultipliers.sgn_mul_self
#print axioms SVariationMultipliers.signMean
#print axioms SVariationMultipliers.signMean_mono
#print axioms SVariationMultipliers.signMean_nonneg
#print axioms SVariationMultipliers.signMean_const_mul
#print axioms SVariationMultipliers.signMean_add
#print axioms SVariationMultipliers.signMean_succ
#print axioms SVariationMultipliers.signMean_norm_sq
#print axioms SVariationMultipliers.signMean_exp_le
#print axioms SVariationMultipliers.rpow_le_exp
#print axioms SVariationMultipliers.khintchine_real
#print axioms SVariationMultipliers.khintchine
#print axioms SVariationMultipliers.RBoundedBy
#print axioms SVariationMultipliers.IsRBounded
#print axioms SVariationMultipliers.IsRBounded.subset

-- RudinShapiro (16 declarations)
#print axioms SVariationMultipliers.rsPair
#print axioms SVariationMultipliers.rsPair_sq
#print axioms SVariationMultipliers.rsSign
#print axioms SVariationMultipliers.rsSign_mul_self
#print axioms SVariationMultipliers.abs_rsSign
#print axioms SVariationMultipliers.rs_parallelogram
#print axioms SVariationMultipliers.rs_flat
#print axioms SVariationMultipliers.ex
#print axioms SVariationMultipliers.norm_ex
#print axioms SVariationMultipliers.ex_add
#print axioms SVariationMultipliers.ex_natCast_mul
#print axioms SVariationMultipliers.ex_int
#print axioms SVariationMultipliers.ex_add_int
#print axioms SVariationMultipliers.ex_re
#print axioms SVariationMultipliers.dirichlet_lower
#print axioms SVariationMultipliers.exists_shift

-- Variation (8 declarations)
#print axioms SVariationMultipliers.sVariation
#print axioms SVariationMultipliers.dyadicInterval
#print axioms SVariationMultipliers.sVariation_one
#print axioms SVariationMultipliers.rpow_sum_rpow_le
#print axioms SVariationMultipliers.sVariation_le
#print axioms SVariationMultipliers.sum_edist_le
#print axioms SVariationMultipliers.sVariation_step_le
#print axioms SVariationMultipliers.sVariation_zero

-- Packets (21 declarations)
#print axioms SVariationMultipliers.mulOp
#print axioms SVariationMultipliers.cutoff
#print axioms SVariationMultipliers.bump
#print axioms SVariationMultipliers.bump_ne_zero
#print axioms SVariationMultipliers.contDiff_bump
#print axioms SVariationMultipliers.hasCompactSupport_bump
#print axioms SVariationMultipliers.integrable_bump
#print axioms SVariationMultipliers.profile
#print axioms SVariationMultipliers.profile_eq
#print axioms SVariationMultipliers.profile_ne_zero
#print axioms SVariationMultipliers.fourierInv_apply_ex
#print axioms SVariationMultipliers.integrable_symbol_mul
#print axioms SVariationMultipliers.continuous_mulOp
#print axioms SVariationMultipliers.packetHat
#print axioms SVariationMultipliers.fourierInv_packetHat
#print axioms SVariationMultipliers.contDiff_packetHat
#print axioms SVariationMultipliers.hasCompactSupport_packetHat
#print axioms SVariationMultipliers.packet
#print axioms SVariationMultipliers.fourier_packet
#print axioms SVariationMultipliers.packet_apply
#print axioms SVariationMultipliers.mulOp_packet

-- Blocks (21 declarations)
#print axioms SVariationMultipliers.Seq
#print axioms SVariationMultipliers.seqRealSpace
#print axioms SVariationMultipliers.idx
#print axioms SVariationMultipliers.bitSign
#print axioms SVariationMultipliers.norm_bitSign
#print axioms SVariationMultipliers.tsum_idx
#print axioms SVariationMultipliers.sum_bitSign_sq
#print axioms SVariationMultipliers.sum_bitSign_rpow
#print axioms SVariationMultipliers.enorm_rpow_eq_tsum
#print axioms SVariationMultipliers.memℓp_of_tsum_enorm
#print axioms SVariationMultipliers.blockConst
#print axioms SVariationMultipliers.blockConst_pos
#print axioms SVariationMultipliers.blockConst_rpow
#print axioms SVariationMultipliers.blockFun
#print axioms SVariationMultipliers.tsum_blockFun
#print axioms SVariationMultipliers.tsum_blockFun_le
#print axioms SVariationMultipliers.blockLin
#print axioms SVariationMultipliers.norm_blockLin_le
#print axioms SVariationMultipliers.block
#print axioms SVariationMultipliers.block_apply
#print axioms SVariationMultipliers.norm_block_le

-- BlockRBound (10 declarations)
#print axioms SVariationMultipliers.signMean_rpow_le
#print axioms SVariationMultipliers.tsum_sum_rpow_le
#print axioms SVariationMultipliers.ofReal_signMean
#print axioms SVariationMultipliers.ofReal_norm_rpow
#print axioms SVariationMultipliers.ofReal_signMean_norm
#print axioms SVariationMultipliers.coe_random_sum
#print axioms SVariationMultipliers.square_function_le
#print axioms SVariationMultipliers.blockFamily
#print axioms SVariationMultipliers.block_square_function_le
#print axioms SVariationMultipliers.isRBounded_blockFamily

-- Symbol (19 declarations)
#print axioms SVariationMultipliers.size
#print axioms SVariationMultipliers.size_pos
#print axioms SVariationMultipliers.symbolSeq
#print axioms SVariationMultipliers.symbol
#print axioms SVariationMultipliers.symbolSeq_eq
#print axioms SVariationMultipliers.symbol_eq
#print axioms SVariationMultipliers.symbol_of_lt_one
#print axioms SVariationMultipliers.stronglyMeasurable_symbol
#print axioms SVariationMultipliers.range_symbol_subset
#print axioms SVariationMultipliers.octaveBound
#print axioms SVariationMultipliers.enorm_symbolSeq_le
#print axioms SVariationMultipliers.sum_enorm_symbolSeq_le
#print axioms SVariationMultipliers.sVariation_symbol_le
#print axioms SVariationMultipliers.sVariation_symbol_eq_zero
#print axioms SVariationMultipliers.summable_two_rpow
#print axioms SVariationMultipliers.tsum_octaveBound
#print axioms SVariationMultipliers.tsum_sVariation_symbol
#print axioms SVariationMultipliers.enorm_symbol_le
#print axioms SVariationMultipliers.tendsto_symbol

-- Counterexample (26 declarations)
#print axioms SVariationMultipliers.LpBoundedMultiplier
#print axioms SVariationMultipliers.unitVec
#print axioms SVariationMultipliers.unitVec_apply
#print axioms SVariationMultipliers.testLabels
#print axioms SVariationMultipliers.testFreq
#print axioms SVariationMultipliers.testCoeff
#print axioms SVariationMultipliers.testFun
#print axioms SVariationMultipliers.rsShift
#print axioms SVariationMultipliers.dirShift
#print axioms SVariationMultipliers.ex_testFreq
#print axioms SVariationMultipliers.inVec
#print axioms SVariationMultipliers.outVec
#print axioms SVariationMultipliers.smul_testCoeff
#print axioms SVariationMultipliers.sum_testCoeff
#print axioms SVariationMultipliers.testFun_apply
#print axioms SVariationMultipliers.mulOp_testFun
#print axioms SVariationMultipliers.inVec_apply
#print axioms SVariationMultipliers.norm_rsShift_le
#print axioms SVariationMultipliers.norm_inVec_le
#print axioms SVariationMultipliers.outVec_apply
#print axioms SVariationMultipliers.le_norm_outVec
#print axioms SVariationMultipliers.exists_gain
#print axioms SVariationMultipliers.testFun_ne_zero
#print axioms SVariationMultipliers.exists_pointwise_gain
#print axioms SVariationMultipliers.not_lpBounded_symbol
#print axioms SVariationMultipliers.decay_condition_necessary

-- RubioDeFrancia (7 declarations)
#print axioms SVariationMultipliers.freqProj
#print axioms SVariationMultipliers.RubioDeFranciaBound
#print axioms SVariationMultipliers.exists_profile_bound
#print axioms SVariationMultipliers.summable_int_inv
#print axioms SVariationMultipliers.lintegral_eq_tsum_unit
#print axioms SVariationMultipliers.exists_periodic_bound
#print axioms SVariationMultipliers.rubioDeFrancia_coefficients
