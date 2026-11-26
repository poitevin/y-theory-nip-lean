import YTheoryNIP.NoQuantifierElimination

open YTheoryNIP.QuantifierElimination

set_option pp.universes true

#check YTheoryNIP.IntrinsicFormula.uniformlyDefinable_signedFirstRowSup
#check rowTest_definable
#check rowTest_value
#check pure_qf_agrees
#check expanded_qf_agrees
#check no_qe_pure
#check no_qe_expanded
#check UniformQuantifierElimination
#check theoryY_no_qe
#check expandedTheory_no_qe

#print axioms YTheoryNIP.IntrinsicFormula.signedFirstRowPredicate_definable
#print axioms YTheoryNIP.IntrinsicFormula.signedFirstRowPredicate_on_edge
#print axioms YTheoryNIP.IntrinsicFormula.uniformlyDefinable_signedFirstRowSup
#print axioms YTheoryNIP.IntrinsicFormula.concrete_signedFirstRow_iff
#print axioms norm_rowPoint
#print axioms hilbert_norm_rowPoint
#print axioms q_rowPoint
#print axioms rowTest_definable
#print axioms rowTest_value
#print axioms exists_separating_formula
#print axioms IsQuantifierFree
#print axioms expandedLanguage
#print axioms expandedY
#print axioms liftFormula_eval
#print axioms pure_qf_agrees
#print axioms expanded_qf_agrees
#print axioms no_qe_pure
#print axioms no_qe_expanded
#print axioms UniformQuantifierElimination
#print axioms theoryY_no_qe
#print axioms expandedTheory_no_qe
