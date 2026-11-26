import YTheoryNIP.StepThree

/-! Public endpoints for Lemma 3.8 and Theorem 3.9, Step 3. -/

#print axioms YTheoryNIP.BanachBallPower.ballPowerIso
#print axioms YTheoryNIP.BanachBallPower.diagonalElementary
#print axioms YTheoryNIP.BanachBallPower.diagonalElementary_val
#print axioms YTheoryNIP.BanachBallPower.ballEmbedding
#print axioms YTheoryNIP.BanachBallPower.ballElementaryOfEquiv

#print axioms YTheoryNIP.HilbertCoordinates.coordinates_orthonormal
#print axioms YTheoryNIP.HilbertCoordinates.span_coordinates

#print axioms YTheoryNIP.CoordinateSeminorm.seminorm
#print axioms YTheoryNIP.CoordinateSeminorm.seminorm_apply
#print axioms YTheoryNIP.CoordinateSeminorm.abs_coordinate_le
#print axioms YTheoryNIP.CoordinateSeminorm.seminorm_le

#print axioms YTheoryNIP.OmittedColumn.q
#print axioms YTheoryNIP.OmittedColumn.q_apply
#print axioms YTheoryNIP.OmittedColumn.norm_sq
#print axioms YTheoryNIP.OmittedColumn.hilbertEquiv

#print axioms YTheoryNIP.UltrapowerMaps.mapL
#print axioms YTheoryNIP.UltrapowerMaps.mapL_diagonal
#print axioms YTheoryNIP.UltrapowerMaps.mapIsometry
#print axioms YTheoryNIP.UltrapowerMaps.mapIsometry_ofBounded
#print axioms YTheoryNIP.UltrapowerMaps.mapEquiv
#print axioms YTheoryNIP.UltrapowerMaps.diagonalIsometry
#print axioms YTheoryNIP.UltrapowerMaps.denseRange_ofBounded

#print axioms YTheoryNIP.UltrapowerMaps.splitIso
#print axioms YTheoryNIP.UltrapowerMaps.splitIso_diagonal

#print axioms YTheoryNIP.OmittedColumnPower.germ_lt_iff
#print axioms YTheoryNIP.OmittedColumnPower.indexedRow
#print axioms YTheoryNIP.OmittedColumnPower.indexedCol
#print axioms YTheoryNIP.OmittedColumnPower.column_indices
#print axioms YTheoryNIP.OmittedColumnPower.A
#print axioms YTheoryNIP.OmittedColumnPower.D
#print axioms YTheoryNIP.OmittedColumnPower.isClosed_A
#print axioms YTheoryNIP.OmittedColumnPower.mem_D_iff
#print axioms YTheoryNIP.OmittedColumnPower.diagonal_mem_A
#print axioms YTheoryNIP.OmittedColumnPower.pair_indices
#print axioms YTheoryNIP.OmittedColumnPower.powerCoordinate
#print axioms YTheoryNIP.OmittedColumnPower.tendsto_coordinate
#print axioms YTheoryNIP.OmittedColumnPower.qPower
#print axioms YTheoryNIP.OmittedColumnPower.tendsto_qPower
#print axioms YTheoryNIP.OmittedColumnPower.qPower_continuous
#print axioms YTheoryNIP.OmittedColumnPower.qPower_add_D
#print axioms YTheoryNIP.OmittedColumnPower.qPower_projection

#print axioms YTheoryNIP.HilbertBlocks.blockIndex
#print axioms YTheoryNIP.HilbertBlocks.blockVector
#print axioms YTheoryNIP.HilbertBlocks.block_orthonormal
#print axioms YTheoryNIP.HilbertBlocks.blockIsometry
#print axioms YTheoryNIP.HilbertBlocks.blockIsometry_unit
#print axioms YTheoryNIP.HilbertBlocks.blockIsometry_inner_row
#print axioms YTheoryNIP.HilbertBlocks.blockIsometry_row_bound
#print axioms YTheoryNIP.HilbertBlocks.blockIsometry_inner_col

#print axioms YTheoryNIP.UltrapowerBlocks.blockPower
#print axioms YTheoryNIP.UltrapowerBlocks.bound_tendsto
#print axioms YTheoryNIP.UltrapowerBlocks.blockPower_mem_D
#print axioms YTheoryNIP.UltrapowerBlocks.intoD
#print axioms YTheoryNIP.UltrapowerBlocks.exists_nonprincipal

#print axioms YTheoryNIP.HilbertCoordinates.orthonormal_countable
#print axioms YTheoryNIP.HilbertCoordinates.separableIsometry
#print axioms YTheoryNIP.HilbertCoordinates.exists_absorption
#print axioms YTheoryNIP.HilbertCoordinates.reindexL2_apply
#print axioms YTheoryNIP.HilbertCoordinates.productBasis_row
#print axioms YTheoryNIP.HilbertCoordinates.productBasis_col

#print axioms YTheoryNIP.AddHilbertSummand.canonical
#print axioms YTheoryNIP.AddHilbertSummand.picture
#print axioms YTheoryNIP.AddHilbertSummand.picture_diagonal
#print axioms YTheoryNIP.AddHilbertSummand.picture_norm_sq
#print axioms YTheoryNIP.AddHilbertSummand.targetPicture
#print axioms YTheoryNIP.AddHilbertSummand.targetPicture_diagonal
#print axioms YTheoryNIP.AddHilbertSummand.targetPicture_norm_sq
#print axioms YTheoryNIP.AddHilbertSummand.absorbPicture
#print axioms YTheoryNIP.AddHilbertSummand.absorbPicture_apply
#print axioms YTheoryNIP.AddHilbertSummand.absorbPicture_q
#print axioms YTheoryNIP.AddHilbertSummand.absorbPicture_diagonal
#print axioms YTheoryNIP.AddHilbertSummand.ultrapowerIsometry
#print axioms YTheoryNIP.AddHilbertSummand.ultrapowerIsometry_diagonal
#print axioms YTheoryNIP.AddHilbertSummand.invisible_absorption
#print axioms YTheoryNIP.AddHilbertSummand.canonical_isElementary_of_absorption
#print axioms YTheoryNIP.AddHilbertSummand.addHilbertSummand

#print axioms YTheoryNIP.OrderPresentation.ModelsNat
#print axioms YTheoryNIP.OrderPresentation.exists_least
#print axioms YTheoryNIP.OrderPresentation.orderBotOfModelsNat
#print axioms YTheoryNIP.OrderPresentation.noMaxOfModelsNat

#print axioms YTheoryNIP.StepThree.renorm
#print axioms YTheoryNIP.StepThree.baseInclusion
#print axioms YTheoryNIP.StepThree.baseInclusion_val
#print axioms YTheoryNIP.StepThree.baseElementary
#print axioms YTheoryNIP.StepThree.baseElementary_val
#print axioms YTheoryNIP.StepThree.fullQ
#print axioms YTheoryNIP.StepThree.fullIso
#print axioms YTheoryNIP.StepThree.fullElementary
#print axioms YTheoryNIP.StepThree.fullElementary_least
#print axioms YTheoryNIP.StepThree.fullElementary_column
#print axioms YTheoryNIP.StepThree.fullElementary_row
#print axioms YTheoryNIP.StepThree.addHilbertSummand_modelsNat
#print axioms YTheoryNIP.StepThree.stepThree
#print axioms YTheoryNIP.StepThree.stepThree_modelsNat

set_option pp.universes true

#check YTheoryNIP.BanachBallPower.ballPowerIso
#check YTheoryNIP.BanachBallPower.diagonalElementary
#check YTheoryNIP.UltrapowerMaps.splitIso
#check YTheoryNIP.UltrapowerMaps.splitIso_diagonal
#check YTheoryNIP.OmittedColumnPower.column_indices
#check YTheoryNIP.OmittedColumnPower.diagonal_mem_A
#check YTheoryNIP.OmittedColumnPower.pair_indices
#check YTheoryNIP.OmittedColumnPower.tendsto_qPower
#check YTheoryNIP.OmittedColumnPower.qPower_projection
#check YTheoryNIP.HilbertBlocks.blockIsometry_unit
#check YTheoryNIP.HilbertBlocks.blockIsometry_row_bound
#check YTheoryNIP.HilbertBlocks.blockIsometry_inner_col
#check YTheoryNIP.UltrapowerBlocks.blockPower_mem_D
#check YTheoryNIP.UltrapowerBlocks.intoD
#check YTheoryNIP.HilbertCoordinates.separableIsometry
#check YTheoryNIP.HilbertCoordinates.exists_absorption
#check YTheoryNIP.AddHilbertSummand.canonical
#check YTheoryNIP.AddHilbertSummand.picture_norm_sq
#check YTheoryNIP.AddHilbertSummand.absorbPicture_q
#check YTheoryNIP.AddHilbertSummand.invisible_absorption
#check YTheoryNIP.AddHilbertSummand.ultrapowerIsometry_diagonal
#check YTheoryNIP.AddHilbertSummand.canonical_isElementary_of_absorption
#check YTheoryNIP.AddHilbertSummand.addHilbertSummand
#check YTheoryNIP.StepThree.baseElementary_val
#check YTheoryNIP.StepThree.fullElementary_row
#check YTheoryNIP.StepThree.fullElementary_least
#check YTheoryNIP.StepThree.fullElementary_column
#check YTheoryNIP.StepThree.addHilbertSummand_modelsNat
#check YTheoryNIP.StepThree.stepThree
#check YTheoryNIP.StepThree.stepThree_modelsNat
