import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.FilteredRealizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Batteries.Tactic.OpenPrivate

/-! Exact filtered colimits commute with homology. The characteristic
comparison transfers this statement to normalized singular homology of the
realizations with their given simplicial maps. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace KTheoryFoundations.Plus.FilteredRealizationHomology

open KTheoryFoundations.FilteredRealizationHomologySpec (realizedHomology)
open KTheoryFoundations.SimplicialHomologySpec (normalizedChains simplicialHomology)

section ExactColimits

variable {C J : Type*} [Category* C] [Category* J] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- For an exact colimit functor, homology preserves colimits of the same shape. -/
private lemma shortComplex_homology_preservesColimit (F : J ⥤ ShortComplex C) :
    PreservesColimit F (ShortComplex.homologyFunctor C) := by
  let S := (ShortComplex.functorEquivalence J C).inverse.obj F
  let ι (j : J) : (evaluation J C).obj j ⟶ colim :=
    { app := fun D => colimit.ι D j
      naturality := fun _ _ f => (ι_colimMap f j).symm }
  let e : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
    NatIso.ofComponents (fun j => S.mapHomologyIso ((evaluation J C).obj j)) (by
      intro i j f
      change ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) ≫
          (S.mapHomologyIso ((evaluation J C).obj j)).hom =
        (S.mapHomologyIso ((evaluation J C).obj i)).hom ≫ S.homology.map f
      rw [ShortComplex.homologyMap_mapNatTrans]
      simp)
  apply preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone F)
  refine IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ ShortComplex.homologyFunctor C))
    (Cocone.ext (colim.mapIso e ≪≫ (S.mapHomologyIso colim).symm) ?_)
  intro j
  change colimit.ι (F ⋙ ShortComplex.homologyFunctor C) j ≫
      (colimMap e.hom ≫ (S.mapHomologyIso colim).inv) =
    ShortComplex.homologyMap (S.mapNatTrans (ι j))
  rw [ι_colimMap_assoc, ShortComplex.homologyMap_mapNatTrans]
  rfl

private lemma complex_homology_preservesColimitsOfShape (n : ℕ) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) where
  preservesColimit {F} := by
    let Q := HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n
    have hQ : PreservesColimit F Q := by
      refine ⟨fun hc => ⟨ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_⟩⟩
      · exact isColimitOfPreserves (HomologicalComplex.eval C _ ((ComplexShape.down ℕ).prev n)) hc
      · exact isColimitOfPreserves (HomologicalComplex.eval C _ n) hc
      · exact isColimitOfPreserves (HomologicalComplex.eval C _ ((ComplexShape.down ℕ).next n)) hc
    have := shortComplex_homology_preservesColimit (F ⋙ Q)
    change PreservesColimit F (Q ⋙ ShortComplex.homologyFunctor C)
    infer_instance

end ExactColimits

open private normalized_preservesColimits from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

/-- The colimit on the given simplicial cocone induces a colimit on the
realizations' normalized singular homology with constant coefficients. -/
def isColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (A : ModuleCat.{u} ℤ) (n : ℕ) : IsColimit ((realizedHomology A n).mapCocone c) := by
  letI : HasExactColimitsOfShape J (ModuleCat.{u} ℤ) :=
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
  letI := complex_homology_preservesColimitsOfShape (C := ModuleCat.{u} ℤ) (J := J) n
  letI := normalized_preservesColimits A
  have h : PreservesColimit F ((simplicialHomology ℤ n).obj A) := by
    change PreservesColimit F (((normalizedChains ℤ).obj A) ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    infer_instance
  let e : (simplicialHomology ℤ n).obj A ≅ realizedHomology A n :=
    (KTheoryFoundations.SimplicialHomology.realizationHomologyIso ℤ
      KTheoryFoundations.SimplicialHomology.realizationComparison n).app A
  exact IsColimit.mapCoconeEquiv e (isColimitOfPreserves _ hc)

theorem preservesFilteredColimits : FilteredRealizationHomologySpec.preservesFilteredColimits.{u} := by
  intro J _ _ F c hc A n
  exact ⟨isColimit hc A n⟩

private def isColimitForget {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ ModuleCat.{u} ℤ} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((forget (ModuleCat.{u} ℤ)).mapCocone c) := by
  let W := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  change IsColimit ((W ⋙ forget AddCommGrpCat.{u}).mapCocone c)
  exact isColimitOfPreserves (forget AddCommGrpCat.{u}) (isColimitOfPreserves W hc)

theorem exists_stage : FilteredRealizationHomologySpec.exists_stage.{u} := by
  intro J _ _ F c hc A n z
  exact Types.jointly_surjective_of_isColimit
    (isColimitForget (isColimit hc A n)) z

theorem stage_eq_iff : FilteredRealizationHomologySpec.stage_eq_iff.{u} := by
  intro J _ _ F c hc A n i j x y
  exact Types.FilteredColimit.isColimit_eq_iff _
    (isColimitForget (isColimit hc A n))

end KTheoryFoundations.Plus.FilteredRealizationHomology
