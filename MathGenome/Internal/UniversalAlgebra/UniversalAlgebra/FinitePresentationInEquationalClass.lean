import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitePresentationInEquationalClass
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitePresentationsApproximateModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitelyPresentedModelsPreserveFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredSetRepresentatives
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RetractsOfFinitePresentations

universe s a b u v w z

namespace UniversalAlgebra.NonemptyEquationalModel

open CategoryTheory CategoryTheory.Limits
open FinitePresentationApproximation (Index diagram cocone approximation liftUp liftDown stage)
open NonemptyEquationalFilteredColimitSpec (carrierDiagram AlgebraLegs)

/-- A nonempty model has a finite presentation exactly when the hom functor
of its copy in a common ambient level preserves small filtered colimits. -/
theorem hasFinitePresentation_iff_preservesFilteredColimits
    {S : Signature.{s}} {E : Set (ContextualIdentity S)}
    (A : NonemptyEquationalModel.{s, a} S E) :
    HasFinitePresentation A ↔
      PreservesFilteredColimitsOfSize.{max s a b, max s a b}
        (coyoneda.obj (Opposite.op (lift.{s, a, max s b} A))) := by
  constructor
  · intro hA
    have hLift : HasFinitePresentation (lift.{s, a, max s b} A) :=
      (lift_hasFinitePresentation_iff A).mpr hA
    exact ⟨fun _ _ _ => hLift.preservesFilteredColimitsOfShape⟩
  · intro h
    let G := coyoneda.obj (Opposite.op (lift.{s, a, max s b} A))
    let : IsFiltered (Index A.algebra) :=
      (FinitePresentationApproximation.exists_approximation.{s, a, max s a b, b} A).1
    let : PreservesFilteredColimitsOfSize.{max s a b, max s a b} G := h
    let hSmall : PreservesFilteredColimitsOfSize.{max s a, max s a} G :=
      preservesFilteredColimitsOfSize_of_univLE.{max s a b, max s a b, max s a, max s a} G
    let : PreservesColimitsOfShape (Index A.algebra) G :=
      hSmall.preserves_filtered_colimits _
    have hColimit := isColimitOfPreserves G
      (FinitePresentationApproximation.isColimit.{s, a, b} A)
    obtain ⟨i, sectionMap, hSection⟩ :=
      FilteredSetRepresentatives.representative_exists hColimit (𝟙 (cocone.{s, a, b} A).pt)
    let P := stage (approximation A).membership i
    let r : Hom P.val.val.algebra A.algebra := (approximation A).legs.app i
    let liftedSection : Hom (lift.{s, a, max s b} A).algebra
        ((diagram.{s, a, b} A).obj i).algebra := sectionMap
    let sectionOnOriginal : Hom A.algebra P.val.val.algebra :=
      (liftDown.{s, max s a, b} P).comp (liftedSection.comp (liftUp.{s, a, max s b} A))
    have hSplit (x : A.Carrier) : r (sectionOnOriginal x) = x := by
      have heq : ((approximation A).liftedLeg.{s, a, b} i).comp liftedSection =
          Hom.id (lift.{s, a, max s b} A).algebra := hSection
      exact congrArg ULift.down (DFunLike.congr_fun heq (ULift.up x))
    obtain ⟨n, F, R, hR, mark, hP⟩ := (approximation A).finite_presentation i
    obtain ⟨L, _, hFinite, hPresentation⟩ :=
      retract_finite_presentation (Finite.of_fintype (Fin n)) hR hP r sectionOnOriginal hSplit
    exact ⟨n, F, R ∪ L, hFinite, _, hPresentation⟩

/-- The original hom-set comparison and the ambient preservation assertion
are related by the carrier and hom-set equivalences. -/
theorem filteredHomComparison_bijective_iff_preservesColimit
    {S : Signature.{s}} {E : Set (ContextualIdentity S)}
    (A : NonemptyEquationalModel.{s, a} S E)
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ NonemptyEquationalModel.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}) (hc : c.IsColimit)
    (M : Algebra S c.pt) (hM : AlgebraLegs D c M) :
    Function.Bijective ((homDiagram D A).descColimitType (homCocone D A c M hM)) ↔
      PreservesColimit (D ⋙ liftFunctor.{s, u, max s a v w z b} S E)
        (coyoneda.obj (Opposite.op (lift.{s, a, max s u a v w z b} A))) := by
  let : Small.{max s u a v w z b} J := small_max.{max s u a w z b, v} J
  let K : J ⥤ NonemptyEquationalModel.{s, max s u a v w z b} S E :=
    D ⋙ liftFunctor.{s, u, max s a v w z b} S E
  let G := coyoneda.obj (Opposite.op (lift.{s, a, max s u a v w z b} A))
  let hK : HasColimit K := inferInstance
  let hKG : HasColimit (K ⋙ G) := inferInstance
  obtain ⟨e, he⟩ :=
    @ordinary_carrier_transport.{s, u, v, w, z, max a b} S E J _ _ D c hc M hM hK
  refine Iff.trans (b := (homCocone D A c M hM).IsColimit)
    ⟨fun h => ⟨h⟩, fun h => h.bijective⟩ ?_
  exact (@ordinary_hom_transport.{s, u, v, w, z, a, b} S E J _ _ D A c M hM hK hKG e he).2.2

/-- Finite presentation makes the actual hom-set comparison bijective for
every filtered diagram, with independent stage, shape, and colimit sizes. -/
theorem HasFinitePresentation.filteredHomComparison_bijective
    {S : Signature.{s}} {E : Set (ContextualIdentity S)}
    {A : NonemptyEquationalModel.{s, a} S E} (hA : HasFinitePresentation A)
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ NonemptyEquationalModel.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}) (hc : c.IsColimit)
    (M : Algebra S c.pt) (hM : AlgebraLegs D c M) :
    Function.Bijective ((homDiagram D A).descColimitType (homCocone D A c M hM)) := by
  obtain ⟨n, F, R, hR, mark, hP⟩ := hA
  exact hP.filteredHomComparison_bijective (Finite.of_fintype (Fin n)) hR D c hc M hM

end UniversalAlgebra.NonemptyEquationalModel
