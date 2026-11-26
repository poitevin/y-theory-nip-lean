import ContinuousLogic.Completion
import ContinuousLogic.Elementary.TarskiVaught

/-!
# Elementarity of the canonical separation and completion maps

The canonical maps from a prestructure to its separation and separated metric
completion are elementary because their images are dense in every sort.
-/

namespace ContinuousLogic

universe u v w x

namespace Prestructure

/-- The canonical quotient map preserves every formula. -/
theorem separationEmbedding_isElementary {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : M.separationEmbedding.IsElementary :=
  M.separationEmbedding.isElementary_of_denseRange fun _ ↦
    SeparationQuotient.surjective_mk.denseRange

/-- The canonical separation map packaged as an elementary embedding. -/
noncomputable def separationElementaryEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    ElementaryEmbedding M M.separation.toPrestructure where
  toEmbedding := M.separationEmbedding
  map_formula := M.separationEmbedding_isElementary

/-- The canonical dense embedding into the separated metric completion
preserves every formula, including quantifiers. -/
theorem completionEmbedding_isElementary {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : M.completionEmbedding.IsElementary :=
  M.completionEmbedding.isElementary_of_denseRange M.denseRange_toCompletedCarrier

/-- The canonical completion map packaged as an elementary embedding. -/
noncomputable def completionElementaryEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    ElementaryEmbedding M M.completion.toPrestructure where
  toEmbedding := M.completionEmbedding
  map_formula := M.completionEmbedding_isElementary

end Prestructure

end ContinuousLogic
