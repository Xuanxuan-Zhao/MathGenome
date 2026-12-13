import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Intersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCorrespondences
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowProjectionForFlatProperMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open Specs.GeoVolumeTwo.Intersection
open Specs.SchemeFoundations.ChowIntersectionRing (ComponentChow IsIntersectionRing)
open private SchemeFoundations.SurfaceDivisorIntersection.chowDegree_push from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection

universe u
namespace GeoVolumeTwo.Intersection

theorem rationalSectionExists : rationalSectionExistsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.rationalSectionExists

theorem sectionDivisorExists : sectionDivisorExistsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.sectionDivisorExists

theorem divisorCycleExists : divisorCycleExistsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.divisorCycleExists

theorem sectionChange : sectionChangeType.{u} :=
  SchemeFoundations.ChowFirstChernAction.sectionChange

theorem chernOnCyclesExists : chernOnCyclesExistsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.chernOnCyclesExists

theorem chernPreservesRelations : chernPreservesRelationsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.chernPreservesRelations

theorem chernActionExists : chernActionExistsType.{u} :=
  SchemeFoundations.ChowFirstChernAction.chernActionExists

theorem respectsIsomorphism : respectsIsomorphismType.{u} :=
  SchemeFoundations.ChowFirstChernAction.respectsIsomorphism

theorem tensorAdditivity : tensorAdditivityType.{u} :=
  SchemeFoundations.ChowFirstChernAction.tensorAdditivity

theorem properCycleProjection : properCycleProjectionType.{u} :=
  SchemeFoundations.ChowFirstChernAction.properCycleProjection

theorem properProjection : properProjectionType.{u} :=
  SchemeFoundations.ChowFirstChernAction.properProjection

theorem flatCompatibility : flatCompatibilityType.{u} :=
  SchemeFoundations.ChowFirstChernAction.flatCompatibility

theorem productExists : productExistsType.{u} :=
  SchemeFoundations.ChowIntersectionRing.productExists

theorem intersectionRing : intersectionRingType.{u} :=
  SchemeFoundations.ChowIntersectionRing.intersectionRing

theorem chernIsMultiplication : chernIsMultiplicationType.{u} :=
  SchemeFoundations.ChowIntersectionRing.chernIsMultiplication

theorem smoothProjectiveComponents : smoothProjectiveComponentsType.{u} :=
  SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents

theorem componentwiseRing : componentwiseRingType.{u} :=
  SchemeFoundations.ChowIntersectionRing.componentwiseRing

theorem chowDecomposition : chowDecompositionType.{u} :=
  SchemeFoundations.ChowIntersectionRing.chowDecomposition

theorem componentwiseChernIsMultiplication : componentwiseChernIsMultiplicationType.{u} :=
  SchemeFoundations.ChowIntersectionRing.componentwiseChernIsMultiplication

theorem pureRelativeDimension : pureRelativeDimensionType.{u} :=
  SchemeFoundations.FlatPullbackOfChowProducts.pureRelativeDimension

theorem gradedRingPullback : gradedRingPullbackType.{u} :=
  SchemeFoundations.FlatPullbackOfChowProducts.gradedRingPullback

theorem componentwiseRingPullback : componentwiseRingPullbackType.{u} :=
  SchemeFoundations.FlatPullbackOfChowProducts.componentwiseRingPullback

theorem ambientRingPullback : ambientRingPullbackType.{u} :=
  SchemeFoundations.FlatPullbackOfChowProducts.ambientRingPullback

theorem flatProjectionFormula : flatProjectionFormulaType.{u} :=
  SchemeFoundations.ChowProjectionForFlatProperMaps.projectionFormula

theorem flatComponentwiseProjectionFormula : flatComponentwiseProjectionFormulaType.{u} :=
  SchemeFoundations.ChowProjectionForFlatProperMaps.componentwiseProjectionFormula

theorem productChowExists : productChowExistsType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.productChowExists

theorem graphIntersection : graphIntersectionType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.graphIntersection

theorem agreesWithFlat : agreesWithFlatType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.agreesWithFlat

theorem compFlat : compFlatType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.compFlat

theorem projectionFormula : projectionFormulaType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.projectionFormula

theorem componentwiseProjectionFormula : componentwiseProjectionFormulaType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.componentwiseProjectionFormula

theorem ambientProductChowExists : ambientProductChowExistsType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.ambientProductChowExists

theorem ambientProjectionFormula : ambientProjectionFormulaType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.ambientProjectionFormula

theorem ambientAgreesWithFlat : ambientAgreesWithFlatType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.ambientAgreesWithFlat

theorem ambientCompFlat : ambientCompFlatType.{u} :=
  SchemeFoundations.GraphPullbackAndChowProjection.ambientCompFlat

theorem chowOperations : chowOperationsType.{u} :=
  SchemeFoundations.ChowCorrespondences.chowOperations

theorem ambientChowOperations : ambientChowOperationsType.{u} :=
  SchemeFoundations.ChowCorrespondences.ambientChowOperations

theorem connectedChowExists : connectedChowExistsType.{u} :=
  SchemeFoundations.ChowCorrespondences.connectedChowExists

theorem componentChowExists : componentChowExistsType.{u} :=
  SchemeFoundations.ChowCorrespondences.componentChowExists

theorem tripleChowExists : tripleChowExistsType.{u} :=
  SchemeFoundations.ChowCorrespondences.tripleChowExists

theorem correspondenceGrade : correspondenceGradeType.{u} :=
  SchemeFoundations.ChowCorrespondences.correspondenceGrade

theorem composeBilinear : composeBilinearType.{u} :=
  SchemeFoundations.ChowCorrespondences.composeBilinear

theorem composeAssociative : composeAssociativeType.{u} :=
  SchemeFoundations.ChowCorrespondences.composeAssociative

theorem diagonalUnit : diagonalUnitType.{u} :=
  SchemeFoundations.ChowCorrespondences.diagonalUnit

theorem matrixDirectSum : matrixDirectSumType.{u} :=
  SchemeFoundations.ChowCorrespondences.matrixDirectSum

theorem matrixAssociative : matrixAssociativeType.{u} :=
  SchemeFoundations.ChowCorrespondences.matrixAssociative

theorem matrixUnit : matrixUnitType.{u} :=
  SchemeFoundations.ChowCorrespondences.matrixUnit

theorem ambientDiagonalOnBlocks : ambientDiagonalOnBlocksType.{u} :=
  SchemeFoundations.ChowCorrespondences.ambientDiagonalOnBlocks

theorem chowDegreeExists : chowDegreeExistsType.{u} :=
  SchemeFoundations.SurfaceDivisorIntersection.chowDegreeExists

theorem componentRings : componentRingsType.{u} := by
  intro k hk ha X p ι E
  have h (i : ι) :
      letI := E.integral i
      letI := E.noetherian i
      ∃ R : DirectSum.GCommRing (ComponentChow E i),
        IsIntersectionRing (E.dim i) (E.dimension i) R := by
    let := E.integral i
    let := E.smooth i
    obtain ⟨_, R, hR⟩ := intersectionRing (E.inclusion i ≫ p) (E.projective i)
      (E.dim i) (E.dimension i)
    exact ⟨R, hR⟩
  exact ⟨⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩

theorem degreeOnPoint : degreeOnPointType.{u} := by
  intro k hk X hX p d hd x
  exact (DFunLike.congr_fun hd (Finsupp.single x 1)).trans
    (SchemeFoundations.ChowCycleGroups.degreeFormula p x)

theorem degreePush : degreePushType.{u} := by
  intro k hk X Y hX hY p hp hq f hf P hP d e hd he
  exact SchemeFoundations.SurfaceDivisorIntersection.chowDegree_push p f P hP d e hd he

end GeoVolumeTwo.Intersection
