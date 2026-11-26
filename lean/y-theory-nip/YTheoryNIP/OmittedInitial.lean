import YTheoryNIP.InitialCoordinateEmbedding
import YTheoryNIP.RecoveredBanach

/-! The elementary initial-chain inclusion after omitting the least column. -/

namespace YTheoryNIP.OmittedInitial

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open StepThree OmittedColumn NormFormula
open scoped NNReal

noncomputable section

variable {I : Type} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I] [Countable I]

omit [SuccOrder I] in
private theorem exists_prepadding (r : ℚ≥0) (y : RationalNormBall (Full I) r)
    (hy : y.val.val.snd (⊥ : I) = 0) :
    ∃ x : RationalNormBall (Base I) r, fullElementary I r x = y := by
  let z := (fullIso I).symm y.val
  have hz : z.val.snd = 0 := by
    have hcols : ((fullIso I) z).val.snd (⊥ : I) = 0 := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hy
    exact (columnsIso_least I z.val.fst.snd z.val.snd).symm.trans hcols
  let x : Base I := ⟨z.val.fst⟩
  have hx : baseInclusion I x = z := by
    apply (AugmentedSpace.linearEquiv (sumQ I ℝ)).injective
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hz.symm
  have hn : ‖x‖ ≤ (r : ℝ) := by
    rw [← (baseInclusion (I := I) (K := ℝ)).norm_map x, hx, LinearIsometryEquiv.norm_map]
    exact y.property
  refine ⟨⟨x, hn⟩, Subtype.ext ?_⟩
  change fullIso I (baseInclusion I x) = y.val
  rw [hx, LinearIsometryEquiv.apply_symm_apply]

/-- The full initial-chain inclusion before omitting the least columns. -/
def fullInitial (h : OrderPresentation.ModelsNat I) :
    ElementaryEmbedding (banachModel (Full ℕ)) (banachModel (Full I)) :=
  ⟨BanachBallPower.ballEmbedding (InitialCoordinateEmbedding.isometry h),
    InitialCoordinateEmbedding.isElementary h⟩

variable (h : OrderPresentation.ModelsNat I)

private theorem mapBall_exists (r : ℚ≥0) (x : RationalNormBall (Base ℕ) r) :
    ∃ y : RationalNormBall (Base I) r, fullElementary I r y = (fullInitial h).comp (fullElementary ℕ) r x := by
  apply exists_prepadding
  change (InitialCoordinateEmbedding.linearMap (fullElementary ℕ r x).val).val.snd (⊥ : I) = 0
  rw [InitialCoordinateEmbedding.linearMap_leastColumn]
  exact fullElementary_least ℕ r x

private def mapBall (r : ℚ≥0) (x : RationalNormBall (Base ℕ) r) : RationalNormBall (Base I) r :=
  Classical.choose (mapBall_exists h r x)

private theorem full_mapBall (r : ℚ≥0) (x : RationalNormBall (Base ℕ) r) :
    fullElementary I r (mapBall h r x) = (fullInitial h).comp (fullElementary ℕ) r x :=
  Classical.choose_spec (mapBall_exists h r x)

private def ballEmbedding : Embedding (banachModel (Base ℕ)) (banachModel (Base I)) where
  toFun := mapBall h
  isometry r := Isometry.of_dist_eq fun x y => by
    change dist (mapBall h r x) (mapBall h r y) = dist x y
    calc
      _ = dist (fullElementary I r (mapBall h r x)) (fullElementary I r (mapBall h r y)) :=
        (((fullElementary I).isometry r).dist_eq _ _).symm
      _ = _ := by
        rw [full_mapBall, full_mapBall]
        exact (((fullInitial h).comp (fullElementary ℕ)).isometry r).dist_eq x y
  map_function := by
    intro n Γ r f a
    apply (fullElementary I).toEmbedding.injective r
    change fullElementary I r (mapBall h r ((banachModel (Base ℕ)).functionInterpretation f a)) =
      fullElementary I r ((banachModel (Base I)).functionInterpretation f
        (fun i => mapBall h (Γ i) (a i)))
    rw [full_mapBall, ((fullInitial h).comp (fullElementary ℕ)).toEmbedding.map_function,
      (fullElementary I).toEmbedding.map_function]
    congr 1
    funext i
    exact (full_mapBall h (Γ i) (a i)).symm
  map_predicate := nofun

/-- Restrict the full initial-chain map to the closed balls with the least column omitted. -/
def elementary : ElementaryEmbedding (banachModel (Base ℕ)) (banachModel (Base I)) where
  toEmbedding := ballEmbedding h
  map_formula := by
    intro n Γ φ a
    have hf : (fullElementary I).toEmbedding.mapAssignment ((ballEmbedding h).mapAssignment a) =
        ((fullInitial h).comp (fullElementary ℕ)).toEmbedding.mapAssignment a :=
      funext fun i => full_mapBall h (Γ i) (a i)
    exact (((fullInitial h).comp (fullElementary ℕ)).map_formula φ a).trans
      ((congrArg (φ.realize _) hf.symm).trans ((fullElementary I).map_formula φ _).symm)

theorem elementary_commutes (r : ℚ≥0) (x : RationalNormBall (Base ℕ) r) :
    fullElementary I r (elementary h r x) = fullInitial h r (fullElementary ℕ r x) :=
  full_mapBall h r x

end
end YTheoryNIP.OmittedInitial
