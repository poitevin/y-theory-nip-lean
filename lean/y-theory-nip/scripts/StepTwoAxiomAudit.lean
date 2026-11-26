import YTheoryNIP

open YTheoryNIP.StepTwo

-- StepTwoDistance
#print axioms YTheoryNIP.StepTwo.infDist_signed_units_sq
#print axioms YTheoryNIP.StepTwo.H
#print axioms YTheoryNIP.StepTwo.edgeVector
#print axioms YTheoryNIP.StepTwo.edgeVector_norm
#print axioms YTheoryNIP.StepTwo.edgeVector_neg
#print axioms YTheoryNIP.StepTwo.innerSup
#print axioms YTheoryNIP.StepTwo.source_infDist_edges
#print axioms YTheoryNIP.StepTwo.recover_q_eq_innerSup_ball
#print axioms YTheoryNIP.StepTwo.recover_q_eq_innerSup

-- StepTwoSpan
#print axioms YTheoryNIP.StepTwo.norm_hilbertEmbedding
#print axioms YTheoryNIP.StepTwo.sourceHilbertEmbedding
#print axioms YTheoryNIP.StepTwo.hilbertEmbedding_injective
#print axioms YTheoryNIP.StepTwo.isClosed_sourceImage
#print axioms YTheoryNIP.StepTwo.fromImage
#print axioms YTheoryNIP.StepTwo.hilbertEmbedding_fromImage
#print axioms YTheoryNIP.StepTwo.recover_h_fromImage
#print axioms YTheoryNIP.StepTwo.Rows
#print axioms YTheoryNIP.StepTwo.Columns
#print axioms YTheoryNIP.StepTwo.Pairs
#print axioms YTheoryNIP.StepTwo.coordinates
#print axioms YTheoryNIP.StepTwo.coordinates_orthonormal
#print axioms YTheoryNIP.StepTwo.coordinateSpan
#print axioms YTheoryNIP.StepTwo.coordinateSpan_closed
#print axioms YTheoryNIP.StepTwo.coordinateSpan_complete
#print axioms YTheoryNIP.StepTwo.coordinate_mem_span
#print axioms YTheoryNIP.StepTwo.coordinateSpan_le_image
#print axioms YTheoryNIP.StepTwo.pair_mem_coordinateSpan
#print axioms YTheoryNIP.StepTwo.signedEdge_mem_coordinateSpan
#print axioms YTheoryNIP.StepTwo.complement
#print axioms YTheoryNIP.StepTwo.complement_closed
#print axioms YTheoryNIP.StepTwo.complement_complete
#print axioms YTheoryNIP.StepTwo.exists_split
#print axioms YTheoryNIP.StepTwo.recover_q_eq_coordinate_sup
#print axioms YTheoryNIP.StepTwo.q_add_complement
#print axioms YTheoryNIP.StepTwo.norm_split_sq

-- StepTwoCoordinates
#print axioms YTheoryNIP.StepTwo.CoordinateSpace
#print axioms YTheoryNIP.StepTwo.coefficient
#print axioms YTheoryNIP.StepTwo.coordinateIso
#print axioms YTheoryNIP.StepTwo.inner_coordinateIso
#print axioms YTheoryNIP.StepTwo.rowOf
#print axioms YTheoryNIP.StepTwo.columnOf
#print axioms YTheoryNIP.StepTwo.coordinateSum
#print axioms YTheoryNIP.StepTwo.qJ
#print axioms YTheoryNIP.StepTwo.qJ_apply
#print axioms YTheoryNIP.StepTwo.coordinateSum_le_qJ
#print axioms YTheoryNIP.StepTwo.qJ_le
#print axioms YTheoryNIP.StepTwo.qJ_eq_intrinsic
#print axioms YTheoryNIP.StepTwo.exists_common_column
#print axioms YTheoryNIP.StepTwo.qJ_eq_zero_iff
#print axioms YTheoryNIP.StepTwo.CoordinateBanach
#print axioms YTheoryNIP.StepTwo.coordinateBanach_complete

-- StepTwo
#print axioms YTheoryNIP.StepTwo.ClassifiedSpace
#print axioms YTheoryNIP.StepTwo.complement_separable
#print axioms YTheoryNIP.StepTwo.forwardIsometry
#print axioms YTheoryNIP.StepTwo.forwardIsometry_apply
#print axioms YTheoryNIP.StepTwo.mem_complement_iff
#print axioms YTheoryNIP.StepTwo.complement_eq_kernel_image
#print axioms YTheoryNIP.StepTwo.norm_eq_h_on_complement
#print axioms YTheoryNIP.StepTwo.norm_fromComplement
#print axioms YTheoryNIP.StepTwo.stepTwo

-- Exact statements for the verification record.
#check source_infDist_edges
#check recover_q_eq_innerSup_ball
#check recover_q_eq_innerSup
#check recover_q_eq_coordinate_sup
#check coordinateSpan_le_image
#check signedEdge_mem_coordinateSpan
#check q_add_complement
#check norm_split_sq
#check exists_split
#check coordinateIso
#check inner_coordinateIso
#check qJ_apply
#check qJ_eq_intrinsic
#check qJ_eq_zero_iff
#check forwardIsometry
#check forwardIsometry_apply
#check complement_separable
#check complement_eq_kernel_image
#check norm_eq_h_on_complement
#check norm_fromComplement

set_option pp.universes true in
#check stepTwo
