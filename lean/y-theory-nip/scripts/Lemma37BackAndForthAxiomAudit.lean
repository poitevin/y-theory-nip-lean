import YTheoryNIP.InitialCoordinateEmbedding

/-! Audit of Lemma 3.7 and Step 3 using countable back-and-forth. -/

#print axioms YTheoryNIP.OrderPowerTypes.germIso
#print axioms YTheoryNIP.OrderPowerTypes.realizes_germ
#print axioms YTheoryNIP.OrderPowerTypes.realizes_sequence
#print axioms YTheoryNIP.OrderPowerTypes.SameType.extend
#print axioms YTheoryNIP.OrderPowerTypes.SameType.bot_iff
#print axioms YTheoryNIP.OrderPowerTypes.SameType.covBy_iff
#print axioms YTheoryNIP.OrderPowerTypes.modelsNat_germ
#print axioms YTheoryNIP.OrderPowerTypes.SameType.empty

#print axioms YTheoryNIP.Alignment.matched_cons_of_commuting
#print axioms YTheoryNIP.Alignment.changeSubmodule_forget
#print axioms YTheoryNIP.Alignment.realizes_eq

#print axioms YTheoryNIP.CoordinatePowerRelabel.hilbertRelabel_complement
#print axioms YTheoryNIP.CoordinatePowerRelabel.hilbertRelabel_symm_apply

#print axioms YTheoryNIP.FinitePowerCoordinates.axesEquiv
#print axioms YTheoryNIP.FinitePowerCoordinates.label_axesEquiv
#print axioms YTheoryNIP.FinitePowerCoordinates.supported_inner_zero
#print axioms YTheoryNIP.FinitePowerCoordinates.transport_supported
#print axioms YTheoryNIP.FinitePowerCoordinates.transport_eq_on
#print axioms YTheoryNIP.FinitePowerCoordinates.transport_q
#print axioms YTheoryNIP.FinitePowerCoordinates.algebraic_dense
#print axioms YTheoryNIP.FinitePowerCoordinates.exists_finite_support

#print axioms YTheoryNIP.CoordinatePositions.Position.extendLeft
#print axioms YTheoryNIP.CoordinatePositions.Position.extendRight
#print axioms YTheoryNIP.CoordinatePositions.Position.extendFinsetLeft
#print axioms YTheoryNIP.CoordinatePositions.Position.extendFinsetRight

#print axioms YTheoryNIP.PowerBackAndForth.subspace_dense
#print axioms YTheoryNIP.PowerBackAndForth.relabel_norm
#print axioms YTheoryNIP.PowerBackAndForth.relabel_eq_if_extends
#print axioms YTheoryNIP.PowerBackAndForth.relabel_symm_mem
#print axioms YTheoryNIP.PowerBackAndForth.relabel_diagonal
#print axioms YTheoryNIP.PowerBackAndForth.positions_forth
#print axioms YTheoryNIP.PowerBackAndForth.positions_back

#print axioms YTheoryNIP.Lemma37.nat_models
#print axioms YTheoryNIP.Lemma37.emptyPosition
#print axioms YTheoryNIP.Lemma37.sum_elementarilyEquivalent
#print axioms YTheoryNIP.Lemma37.full_elementarilyEquivalent
#print axioms YTheoryNIP.Lemma37.full_elementarilyEquivalent_modelsNat
#print axioms YTheoryNIP.Lemma37.full_elementarilyEquivalent_concrete
#print axioms YTheoryNIP.Lemma37.stepThree
#print axioms YTheoryNIP.Lemma37.stepThree_modelsNat

#print axioms YTheoryNIP.InitialCoordinateEmbedding.exists_chain_position
#print axioms YTheoryNIP.InitialCoordinateEmbedding.linearMap_axis
#print axioms YTheoryNIP.InitialCoordinateEmbedding.linearMap_norm
#print axioms YTheoryNIP.InitialCoordinateEmbedding.isElementary
#print axioms YTheoryNIP.InitialCoordinateEmbedding.concreteLinear_row
#print axioms YTheoryNIP.InitialCoordinateEmbedding.concreteLinear_col
#print axioms YTheoryNIP.InitialCoordinateEmbedding.concreteElementary_val
#print axioms YTheoryNIP.InitialCoordinateEmbedding.concreteElementary
#print axioms YTheoryNIP.InitialCoordinateEmbedding.concreteElementary_modelsNat

set_option pp.universes true

#check YTheoryNIP.OrderPowerTypes.realizes_sequence
#check YTheoryNIP.OrderPowerTypes.SameType.extend
#check YTheoryNIP.FinitePowerCoordinates.transport_q
#check YTheoryNIP.PowerBackAndForth.positions_forth
#check YTheoryNIP.PowerBackAndForth.positions_back
#check YTheoryNIP.Lemma37.full_elementarilyEquivalent_modelsNat
#check YTheoryNIP.Lemma37.stepThree_modelsNat
#check YTheoryNIP.InitialCoordinateEmbedding.concreteLinear_row
#check YTheoryNIP.InitialCoordinateEmbedding.concreteLinear_col
#check YTheoryNIP.InitialCoordinateEmbedding.concreteElementary_modelsNat
