import YTheoryNIP.AuxiliaryBanachTranslation
import ContinuousLogic.Elementary.Universe

/-! Functoriality for elementary maps of standard auxiliary presentations. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal

noncomputable section

universe u v

variable {P Q : StandardPresentation.{u}}
  (f : ElementaryEmbedding (standard P.axes).toPrestructure (standard Q.axes).toPrestructure)

/-- The induced map is the restriction of the original Hilbert-ball map
to the interpreted augmented-norm subball. -/
def mapBanachBall (R : ℚ≥0) (x : RationalNormBall (Interpreted P.axes) R) :
    RationalNormBall (Interpreted Q.axes) R :=
  (ballEquiv Q.axes R).symm ⟨f (some R) (ballEquiv P.axes R x).val, by
    apply (BanachBallRadial.excess_eq_zero_iff (q Q.axes) _ _).mpr
    let h := (ballEquiv P.axes R x).val
    let k := f (some R) h
    have hnorm := congrArg Subtype.val (f.map_formula (normFormula R) (fun _ => h))
    change ((normFormula R).realize (standard P.axes).toPrestructure (fun _ => h) : ℝ) =
      ((normFormula R).realize (standard Q.axes).toPrestructure (fun _ => k) : ℝ) at hnorm
    rw [normFormula_eval,normFormula_eval] at hnorm
    have he := (div_left_inj' (normScale_pos R).ne').mp hnorm
    exact he.symm.trans_le x.property⟩

@[simp] theorem mapBanachBall_hilbert (R : ℚ≥0)
    (x : RationalNormBall (Interpreted P.axes) R) :
    (ballEquiv Q.axes R (mapBanachBall f R x)).val =
      f (some R) (ballEquiv P.axes R x).val := by
  unfold mapBanachBall
  rw [Equiv.apply_symm_apply]

private theorem map_banachAssignment {n : ℕ} {Γ : Context banachLanguage n}
    (a : (banachStructure P.axes).Assignment Γ) :
    banachAssignment Q.axes (fun i => mapBanachBall f (Γ i) (a i)) =
      f.toEmbedding.mapAssignment (banachAssignment P.axes a) := by
  funext i
  exact mapBanachBall_hilbert f (Γ i) (a i)

theorem mapBanach_formula {n : ℕ} {Γ : Context banachLanguage n}
    (φ : Formula banachLanguage Γ) (a : (banachStructure P.axes).Assignment Γ) :
    φ.realize (banachStructure P.axes).toPrestructure a =
      φ.realize (banachStructure Q.axes).toPrestructure (fun i => mapBanachBall f (Γ i) (a i)) := by
  apply Subtype.ext
  let b : (banachStructure Q.axes).Assignment Γ := fun i => mapBanachBall f (Γ i) (a i)
  have h : |(φ.realize (banachStructure P.axes).toPrestructure a : ℝ) -
      (φ.realize (banachStructure Q.axes).toPrestructure b : ℝ)| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ψ,hψ⟩ := formula_approximation φ (show 0 < ε/2 by positivity)
    have ha := hψ P a
    have hb := hψ Q b
    rw [show banachAssignment Q.axes b =
      f.toEmbedding.mapAssignment (banachAssignment P.axes a) from map_banachAssignment f a,
      ← f.map_formula ψ] at hb
    have ht := abs_sub_le (φ.realize (banachStructure P.axes).toPrestructure a : ℝ)
      (ψ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a) : ℝ)
      (φ.realize (banachStructure Q.axes).toPrestructure b : ℝ)
    rw [abs_sub_comm (ψ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a) : ℝ)] at ht
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp h)

/-- An elementary map of standard auxiliary structures induces an elementary
map of their actual rational Banach-ball structures. -/
def interpretedElementary :
    ElementaryEmbedding (banachStructure P.axes).toPrestructure (banachStructure Q.axes).toPrestructure where
  toFun := mapBanachBall f
  isometry := by
    intro R
    apply Isometry.of_dist_eq
    intro x y
    let Γ : Context banachLanguage 2 := fun _ => R
    let atom : Formula banachLanguage Γ := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
    have hv := mapBanach_formula f atom ![x,y]
    change normalizedDistance (banachStructure P.axes).toPrestructure R x y =
      normalizedDistance (banachStructure Q.axes).toPrestructure R
        (mapBanachBall f R x) (mapBanachBall f R y) at hv
    exact congrArg NNReal.toReal
      ((normalizedDistance_eq_iff_nndist_eq _ _ _ _ _ _ _).mp hv).symm
  map_function := by
    intro n Γ r g a
    let t : Term banachLanguage Γ r := .func g (fun i => .variable (.ofIndex i))
    have ht := (f.toEmbedding.realize_term (liftTerm t) (banachAssignment P.axes a)).symm
    have ha := liftTerm_eval P.axes a t
    have hb := liftTerm_eval Q.axes (fun i => mapBanachBall f (Γ i) (a i)) t
    rw [map_banachAssignment f] at hb
    rw [ht] at hb
    apply (ballEquiv Q.axes r).injective
    apply Subtype.ext
    rw [mapBanachBall_hilbert]
    apply Subtype.ext
    have ha' : (liftTerm t |>.realize (standard P.axes).toPrestructure (banachAssignment P.axes a)) =
        (ballEquiv P.axes r ((banachStructure P.axes).functionInterpretation g a)).val :=
      Subtype.ext ha
    rw [ha'] at hb
    exact hb
  map_predicate := nofun
  map_formula := mapBanach_formula f

section Abstract

variable {P : CompletePresentation.{u}} {Q : CompletePresentation.{v}}
  (f : ElementaryEmbedding P.aux Q.aux)

/-- The induced map on interpreted subballs preserves the exact auxiliary
image of each point. -/
def mapModelBall (R : ℚ≥0) (x : ModelBall P.aux R) : ModelBall Q.aux R :=
  ⟨f (some R) x.val, by
    have h := f.map_formula (normFormula R) (fun _ => x.val)
    have h' : rawExcess P.aux R x.val = rawExcess Q.aux R (f (some R) x.val) := by
      unfold rawExcess
      rw [h]
      rfl
    exact h'.symm.trans x.property⟩

private theorem map_modelAssignment {n : ℕ} {Γ : Context banachLanguage n}
    (a : P.Banach.Assignment Γ) :
    modelAssignment Q (fun i => mapModelBall f (Γ i) (a i)) =
      f.toEmbedding.mapAssignment (modelAssignment P a) := rfl

private def modelInterpretedEmbedding : Embedding P.Banach Q.Banach where
  toFun := mapModelBall f
  isometry := by
    intro R
    apply Isometry.of_dist_eq
    intro x y
    let Γ : Context banachLanguage 2 := fun _ => R
    let t : Term banachLanguage Γ R := .variable (.ofIndex 0)
    let w : Term banachLanguage Γ R := .variable (.ofIndex 1)
    have hv := f.map_formula (distanceFormula t w) (modelAssignment P ![x, y])
    rw [← map_modelAssignment f, modelDistanceFormula_eval, modelDistanceFormula_eval] at hv
    change normalizedDistance P.Banach R x y =
      normalizedDistance Q.Banach R (mapModelBall f R x) (mapModelBall f R y) at hv
    exact congrArg NNReal.toReal
      ((normalizedDistance_eq_iff_nndist_eq _ _ _ _ _ _ _).mp hv).symm
  map_function := by
    intro n Γ R g a
    apply Subtype.ext
    exact f.toEmbedding.map_function (.hilbert g) (modelAssignment P a)
  map_predicate := nofun

private def modelInterpretedIso (e : Isomorphism P.aux Q.aux) : Isomorphism P.Banach Q.Banach where
  toEmbedding := modelInterpretedEmbedding (ElementaryEmbedding.ofIsomorphism e)
  bijective R := by
    refine ⟨fun x y h => Subtype.ext ((e.bijective (some R)).1 (congrArg Subtype.val h)), ?_⟩
    intro y
    refine ⟨mapModelBall (ElementaryEmbedding.ofIsomorphism e.symm) R y, Subtype.ext ?_⟩
    exact (e.toEquiv (some R)).apply_symm_apply y.val

private def CompletePresentation.universeLift (A : CompletePresentation.{u}) :
    CompletePresentation.{max u v} where
  aux := Prestructure.universeLift.{0, 0, 0, u, v} A.aux
  modelsY := (A.aux.universeLiftElementaryEmbedding.models_iff theory).mp A.modelsY
  complete R := by
    letI := A.complete R
    change CompleteSpace (ULift.{v} (A.aux.Carrier (some R)))
    infer_instance

/-- Formula values agree on the original interpreted Banach balls, for
auxiliary elementary maps between independent carrier universes. -/
theorem mapModelBanach_formula {n : ℕ} {Γ : Context banachLanguage n}
    (φ : Formula banachLanguage Γ) (a : P.Banach.Assignment Γ) :
    φ.realize P.Banach a =
      φ.realize Q.Banach (fun i => mapModelBall f (Γ i) (a i)) := by
  let b : Q.Banach.Assignment Γ := fun i => mapModelBall f (Γ i) (a i)
  let P' : CompletePresentation.{max u v} := CompletePresentation.universeLift.{u, v} P
  let Q' : CompletePresentation.{max u v} := CompletePresentation.universeLift.{v, u} Q
  let eP : Isomorphism P.aux P'.aux := P.aux.universeLiftIsomorphism
  let eQ : Isomorphism Q.aux Q'.aux := Q.aux.universeLiftIsomorphism
  let a' := (modelInterpretedIso eP).toEmbedding.mapAssignment a
  let b' := (modelInterpretedIso eQ).toEmbedding.mapAssignment b
  have ha' : φ.realize P.Banach a = φ.realize P'.Banach a' :=
    Formula.realize_isomorphism (modelInterpretedIso eP) φ a
  have hb' : φ.realize Q.Banach b = φ.realize Q'.Banach b' :=
    Formula.realize_isomorphism (modelInterpretedIso eQ) φ b
  apply Subtype.ext
  apply sub_eq_zero.mp ∘ abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ψ, hψ⟩ := modelFormula_approximation.{max u v} φ (show 0 < ε / 2 by positivity)
  have ha := hψ P' a'
  have hb := hψ Q' b'
  have he : ψ.realize P'.aux (modelAssignment P' a') = ψ.realize Q'.aux (modelAssignment Q' b') := by
    change ψ.realize P'.aux (eP.toEmbedding.mapAssignment (modelAssignment P a)) =
      ψ.realize Q'.aux (eQ.toEmbedding.mapAssignment (modelAssignment Q b))
    rw [← Formula.realize_isomorphism eP, ← Formula.realize_isomorphism eQ,
      map_modelAssignment f, ← f.map_formula]
  rw [← ha'] at ha
  rw [← hb', ← he] at hb
  have ht := abs_sub_le (φ.realize P.Banach a : ℝ)
    (ψ.realize P'.aux (modelAssignment P' a') : ℝ) (φ.realize Q.Banach b : ℝ)
  rw [abs_sub_comm (ψ.realize P'.aux (modelAssignment P' a') : ℝ)] at ht
  linarith

/-- An elementary embedding of complete auxiliary models commutes with
the interpretation of the rational Banach-ball language. -/
def modelInterpretedElementary : ElementaryEmbedding P.Banach Q.Banach where
  toEmbedding := modelInterpretedEmbedding f
  map_formula := mapModelBanach_formula f

/-- The elementary map is the restriction of the given map on the original
Hilbert ball of the same radius. -/
@[simp] theorem modelInterpretedElementary_apply_val (R : ℚ≥0) (x : ModelBall P.aux R) :
    (modelInterpretedElementary f R x).val = f (some R) x.val := rfl

end Abstract

end
end YTheoryNIP.AuxiliaryLanguage
