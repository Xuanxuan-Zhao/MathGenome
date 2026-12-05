import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.FilteredCohomology
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor

namespace Top03.DeRham.FilteredCohomology

section ExactColimits

variable {I A : Type*} [Category* I] [Category* A] [Abelian A]
variable [HasColimitsOfShape I A] [HasExactColimitsOfShape I A]

/-- The leg of the colimit cocone, natural in the diagram. -/
private def evaluationToColim (i : I) : (evaluation I A).obj i ⟶ colim where
  app F := colimit.ι F i
  naturality _ _ f := (ι_colimMap f i).symm

/-- Cohomology of a short complex in the functor category is stagewise cohomology. -/
private def stagewiseHomology (S : ShortComplex (I ⥤ A)) :
    (ShortComplex.functorEquivalence I A).functor.obj S ⋙ ShortComplex.homologyFunctor A ≅
      S.homology :=
  NatIso.ofComponents (fun i => S.mapHomologyIso ((evaluation I A).obj i))
    (fun {i j} f => by
      change ShortComplex.homologyMap (S.mapNatTrans ((evaluation I A).map f)) ≫
          (S.mapHomologyIso ((evaluation I A).obj j)).hom =
        (S.mapHomologyIso ((evaluation I A).obj i)).hom ≫ S.homology.map f
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl)

/-- Exact colimits in an abelian category commute with the homology of short complexes. -/
private lemma shortComplexHomologyPreservesColimit (F : I ⥤ ShortComplex A) :
    PreservesColimit F (ShortComplex.homologyFunctor A) := by
  let E := ShortComplex.functorEquivalence I A
  let S := E.inverse.obj F
  let G := E.functor.obj S
  have diagramIso : G ≅ F := E.counitIso.app F
  suffices h : PreservesColimit G (ShortComplex.homologyFunctor A) from
    preservesColimit_of_iso_diagram _ diagramIso
  apply preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone G)
  let e := stagewiseHomology S
  refine (colimit.isColimit _).ofIsoColimit (Cocone.ext
    (colim.mapIso e ≪≫ (S.mapHomologyIso colim).symm) ?_)
  intro i
  change colimit.ι (G ⋙ ShortComplex.homologyFunctor A) i ≫
      colimMap e.hom ≫ (S.mapHomologyIso colim).inv =
    ShortComplex.homologyMap (S.mapNatTrans (evaluationToColim i))
  rw [ι_colimMap_assoc]
  exact (ShortComplex.homologyMap_mapNatTrans S (evaluationToColim i)).symm

end ExactColimits

universe u

variable {J : Type u} [Category.{u} J]

theorem degreewiseColimit (C : J ⥤ RealCochainComplex.{u}) (q : ℤ) :
    PreservesColimit C (HomologicalComplex.eval _ (ComplexShape.up ℤ) q) :=
  inferInstance

@[reassoc (attr := simp)]
theorem cohomologyComparisonOnStage (C : J ⥤ RealCochainComplex.{u}) (q : ℤ) (j : J) :
    colimit.ι (C ⋙ cohomologyFunctor q) j ≫ cohomologyComparison C q =
      (cohomologyFunctor q).map (colimit.ι C j) :=
  colimit.ι_post C (cohomologyFunctor q) j

private lemma realModulesHaveExactFilteredColimits [IsFiltered J] :
    HasExactColimitsOfShape J (ModuleCat.{u} ℝ) :=
  HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat)

theorem cohomologyComparisonIsIso [IsFiltered J]
    (C : J ⥤ RealCochainComplex.{u}) (q : ℤ) :
    IsIso (cohomologyComparison C q) := by
  have := realModulesHaveExactFilteredColimits (J := J)
  let shape := ComplexShape.up ℤ
  let short := HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) shape q
  have h : IsColimit (short.mapCocone (colimit.cocone C)) :=
    ShortComplex.isColimitOfIsColimitπ _
      (isColimitOfPreserves (HomologicalComplex.eval _ shape (shape.prev q)) (colimit.isColimit C))
      (isColimitOfPreserves (HomologicalComplex.eval _ shape q) (colimit.isColimit C))
      (isColimitOfPreserves (HomologicalComplex.eval _ shape (shape.next q)) (colimit.isColimit C))
  have := shortComplexHomologyPreservesColimit (C ⋙ short)
  have : PreservesColimit C (cohomologyFunctor q) :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit C)
      (isColimitOfPreserves (ShortComplex.homologyFunctor (ModuleCat.{u} ℝ)) h)
  exact inferInstanceAs (IsIso (colimit.post C (cohomologyFunctor q)))

theorem cohomologyComparisonNatural {C D : J ⥤ RealCochainComplex.{u}}
    (f : C ⟶ D) (q : ℤ) :
    colimMap (Functor.whiskerRight f (cohomologyFunctor q)) ≫ cohomologyComparison D q =
      cohomologyComparison C q ≫ (cohomologyFunctor q).map (colimMap f) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, cohomologyComparisonOnStage, cohomologyComparisonOnStage_assoc]
  simp only [Functor.whiskerRight_app, ← Functor.map_comp, ι_colimMap]

theorem colimitQuasiIso [IsFiltered J] {C D : J ⥤ RealCochainComplex.{u}}
    (f : C ⟶ D) (hf : ∀ j : J, QuasiIso (f.app j)) : QuasiIso (colimMap f) := by
  refine (quasiIso_iff _).2 (fun q => (quasiIsoAt_iff_isIso_homologyMap _ q).2 ?_)
  let H := cohomologyFunctor.{u} q
  have (j : J) : IsIso ((Functor.whiskerRight f H).app j) := by
    have := hf j
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (f.app j) q))
  have : IsIso (Functor.whiskerRight f H) := NatIso.isIso_of_isIso_app _
  have := cohomologyComparisonIsIso C q
  have := cohomologyComparisonIsIso D q
  have h := cohomologyComparisonNatural f q
  have : IsIso (cohomologyComparison C q ≫ H.map (colimMap f)) := by
    rw [← h]
    have : IsIso (colimMap (Functor.whiskerRight f H)) :=
      inferInstanceAs (IsIso (colim.map (Functor.whiskerRight f H)))
    infer_instance
  exact IsIso.of_isIso_comp_left (cohomologyComparison C q) (H.map (colimMap f))

end Top03.DeRham.FilteredCohomology
