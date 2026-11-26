import YTheoryNIP

open YTheoryNIP.StepOne

-- Additional first-order formula from the manuscript.
#print axioms YTheoryNIP.CellGraph.recoveryWitness
#print axioms YTheoryNIP.CellGraph.realize_recoveryWitness_iff_recovers


-- StepOneIndexUltrapower
#print axioms Index
#print axioms indexLinearOrder
#print axioms index_lt_iff
#print axioms indexSuccOrder
#print axioms indexNoMaxOrder
#print axioms indexPredOrder
#print axioms index_succ_rep
#print axioms index_pred_rep
#print axioms indexStructure
#print axioms indexUltraproductIso
#print axioms index_models_nat

-- StepOneCoordinates
#print axioms ofBounded_sub
#print axioms ofBounded_eq_of_eventuallyEq
#print axioms tendsto_inner_ofBounded
#print axioms coordinateVector
#print axioms coordinateFamily
#print axioms ultraCoordinate
#print axioms ultraRow
#print axioms ultraColumn
#print axioms ultraCoordinate_rep
#print axioms ultraCoordinates_orthonormal
#print axioms qOnRepresentatives
#print axioms ultraQRep
#print axioms tendsto_ultraQRep
#print axioms ultraCellCoordinate
#print axioms tendsto_ultraCellCoordinate
#print axioms ultraQRep_eq_coordinate_sup

-- StepOneBallUltrapower
#print axioms BallFamily
#print axioms ballPower
#print axioms ballClass
#print axioms banachFamily
#print axioms hilbertFamily
#print axioms representative_dist_eq
#print axioms ballToBanach
#print axioms ballToBanach_isometry
#print axioms ballToBanach_ballClass
#print axioms ballToHilbert
#print axioms ballToHilbert_continuous
#print axioms ballToHilbert_ballClass
#print axioms ballToHilbert_injective
#print axioms tendsto_ball_formula_assignment
#print axioms tendsto_ball_formula
#print axioms tendsto_ball_banach
#print axioms tendsto_ball_hilbert_sq
#print axioms tendsto_ball_hilbert
#print axioms tendsto_ball_q
#print axioms ball_hilbert_eq_norm
#print axioms ball_q_eq_coordinate_sup

-- StepOneBanachComparison
#print axioms norm_ballToBanach_le
#print axioms range_ballToBanach
#print axioms ballPowerSortEquiv
#print axioms analyticPowerPre
#print axioms ballPowerIso

-- StepOneAmbientEdges
#print axioms ultraPair
#print axioms ultraEdges
#print axioms ultraEdges_nonempty
#print axioms ultraPair_inner
#print axioms ultraPair_norm
#print axioms ultraPair_inner_le_half
#print axioms ultraPair_inner_nonneg
#print axioms ultraPair_reflexive_incidence
#print axioms ultraEdges_separated
#print axioms ultraEdges_closed
#print axioms ultraCellCoordinate_eq_inner
#print axioms infDist_ultraEdges_sq

-- StepOneIntrinsicPower
#print axioms ultrapowerModel
#print axioms ball_edgeValue_eq_infDist
#print axioms mem_intrinsic_edges_iff
#print axioms exists_ball_pair
#print axioms ball_hilbertInner_eq
#print axioms ballToHilbert_negPoint_ballClass
#print axioms image_intrinsic_edges

-- StepOneHilbertComparison
#print axioms ultraToHilbert
#print axioms ultraToHilbert_ofBounded
#print axioms norm_ultraToHilbert_comparisons
#print axioms ultraToHilbert_bijective
#print axioms ballToHilbert_eq
#print axioms ball_h_eq
#print axioms ball_q_eq
#print axioms quantities_along_elementary
#print axioms analytic_h_q
#print axioms tendsto_analytic_h_q
#print axioms analytic_edgeValue_eq_infDist
#print axioms analytic_intrinsic_edge_image

-- StepOnePowerGraph
#print axioms powerPair
#print axioms ballToHilbert_powerPair
#print axioms ballToHilbert_neg_powerPair
#print axioms powerEdge_cases
#print axioms powerClass
#print axioms powerGraphIso
#print axioms powerCellEmbedding
#print axioms power_recoveredIndices_models_nat
#print axioms power_cell_mem_image_iff
#print axioms power_signed_image_eq

-- StepOneCells
#print axioms exists_mapped_witness
#print axioms recoveredIndices
#print axioms bot_mem_recoveredIndices
#print axioms firstRow_mem_image_iff
#print axioms firstRow_mem_image_iff_row_image
#print axioms firstRowOrderIso
#print axioms firstSuccessor_mem_recoveredIndices
#print axioms succ_mem_recoveredIndices
#print axioms pred_mem_recoveredIndices
#print axioms recoveredSuccIso
#print axioms recoveredOrderStructure
#print axioms recoveredRowIso
#print axioms recoveredIndices_models_nat
#print axioms recovered_parameters_mem_image
#print axioms indices_mem_of_cell_mem
#print axioms cell_mem_of_indices_mem
#print axioms cell_mem_image_iff

-- StepOneRecovery
#print axioms ambientCellEmbedding
#print axioms signedPair
#print axioms signedPairsOver
#print axioms rowAverage
#print axioms rowAverage_mem
#print axioms rowAverage_error
#print axioms firstRowVector_mem
#print axioms columnVector_mem
#print axioms recoveredIndices_countable
#print axioms rowVector_mem
#print axioms signed_image_eq

-- StepOneLinearEmbedding
#print axioms linearIsometryOfBallEmbedding
#print axioms linearIsometryOfBallEmbedding_on_ball

-- StepOne
#print axioms analyticModel
#print axioms analyticGraphIso
#print axioms logicalEmbedding
#print axioms hilbertEmbedding
#print axioms sourceImage
#print axioms sourceModel
#print axioms embeddedCells
#print axioms indexSet
#print axioms embeddedFirstRowOrderIso
#print axioms signedEdge_image
#print axioms stepOne

-- Exact statements for the correspondence table.
#check indexUltraproductIso
#check ballPowerIso
#check ultraCoordinates_orthonormal
#check ultraQRep_eq_coordinate_sup
#check tendsto_analytic_h_q
#check analytic_h_q
#check infDist_ultraEdges_sq
#check analytic_intrinsic_edge_image
#check analyticGraphIso

#check firstRow_mem_image_iff_row_image
#check firstSuccessor_mem_recoveredIndices
#check succ_mem_recoveredIndices
#check pred_mem_recoveredIndices
#check recoveredSuccIso
#check embeddedFirstRowOrderIso
#check rowAverage_error
#check recoveredIndices_countable

#check recovered_parameters_mem_image
#check exists_mapped_witness
#check cell_mem_image_iff
#check signedEdge_image
#check rowVector_mem

set_option pp.universes true in
#check stepOne
