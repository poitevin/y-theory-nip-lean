import ContinuousLogic.Morphisms

/-!
# Carrier-universe changes

Continuous structures and elementary chains often need all carrier types in a
single sufficiently large Lean universe.  This module changes only the carrier
universe by `ULift`, proves that all interpretations and controls are retained,
and packages the canonical map as a structure isomorphism and hence an
elementary embedding.
-/

namespace ContinuousLogic

noncomputable section

open scoped NNReal

universe u v w x y

namespace Prestructure

/-- Change only the carrier universe of a prestructure. -/
def universeLift {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    Prestructure.{u, v, w, max x y} L where
  Carrier := fun sort ↦ ULift.{y} (M.Carrier sort)
  diameter_le := by
    intro sort left right
    simpa using M.diameter_le sort left.down right.down
  functionInterpretation := fun symbol arguments ↦
    ⟨M.functionInterpretation symbol (fun i ↦ (arguments i).down)⟩
  predicateInterpretation := fun symbol arguments ↦
    M.predicateInterpretation symbol (fun i ↦ (arguments i).down)
  function_control := by
    intro arity domain codomain symbol left right
    simpa [tupleNNDist] using M.function_control symbol
      (fun i ↦ (left i).down) (fun i ↦ (right i).down)
  predicate_control := by
    intro arity domain symbol left right
    simpa [tupleNNDist] using M.predicate_control symbol
      (fun i ↦ (left i).down) (fun i ↦ (right i).down)

/-- The canonical isomorphism to the carrier-universe lift. -/
def universeLiftIsomorphism {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    Isomorphism M (universeLift.{u, v, w, x, y} M) where
  toEmbedding :=
    { toFun := fun _ value ↦ ⟨value⟩
      isometry := by
        intro sort
        rw [isometry_iff_nndist_eq]
        intro left right
        exact ULift.nndist_up_up.{x, y} left right
      map_function := by
        intro arity domain codomain symbol arguments
        rfl
      map_predicate := by
        intro arity domain symbol arguments
        rfl }
  bijective := fun _ ↦ Equiv.ulift.symm.bijective

/-- The universe-lift map is elementary. -/
def universeLiftElementaryEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    ElementaryEmbedding M (universeLift.{u, v, w, x, y} M) :=
  ElementaryEmbedding.ofIsomorphism M.universeLiftIsomorphism

end Prestructure

namespace Structure

/-- Change only the carrier universe of a separated structure. -/
def universeLift {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) :
    Structure.{u, v, w, max x y} L where
  toPrestructure := M.toPrestructure.universeLift
  eq_of_nndist_eq_zero := by
    intro sort left right h
    apply ULift.ext
    exact M.eq_of_nndist_eq_zero (by simpa using h)

end Structure

end


end ContinuousLogic
