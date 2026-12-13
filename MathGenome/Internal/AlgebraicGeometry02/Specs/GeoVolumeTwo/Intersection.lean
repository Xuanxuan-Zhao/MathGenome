import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cycles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCorrespondences
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.SurfaceDivisorIntersection (IsChowDegree)

universe u
namespace Specs.GeoVolumeTwo.Intersection

def rationalSectionExistsType : Prop := ChowFirstChernAction.rationalSectionExistsType.{u}
def sectionDivisorExistsType : Prop := ChowFirstChernAction.sectionDivisorExistsType.{u}
def divisorCycleExistsType : Prop := ChowFirstChernAction.divisorCycleExistsType.{u}
def sectionChangeType : Prop := ChowFirstChernAction.sectionChangeType.{u}
def chernOnCyclesExistsType : Prop := ChowFirstChernAction.chernOnCyclesExistsType.{u}
def chernPreservesRelationsType : Prop := ChowFirstChernAction.chernPreservesRelationsType.{u}
def chernActionExistsType : Prop := ChowFirstChernAction.chernActionExistsType.{u}
def respectsIsomorphismType : Prop := ChowFirstChernAction.respectsIsomorphismType.{u}
def tensorAdditivityType : Prop := ChowFirstChernAction.tensorAdditivityType.{u}
def properCycleProjectionType : Prop := ChowFirstChernAction.properCycleProjectionType.{u}
def properProjectionType : Prop := ChowFirstChernAction.properProjectionType.{u}
def flatCompatibilityType : Prop := ChowFirstChernAction.flatCompatibilityType.{u}

def productExistsType : Prop := ChowIntersectionRing.productExistsType.{u}
def intersectionRingType : Prop := ChowIntersectionRing.intersectionRingType.{u}
def chernIsMultiplicationType : Prop := ChowIntersectionRing.chernIsMultiplicationType.{u}
def smoothProjectiveComponentsType : Prop := ChowIntersectionRing.smoothProjectiveComponentsType.{u}
def componentwiseRingType : Prop := ChowIntersectionRing.componentwiseRingType.{u}
def chowDecompositionType : Prop := ChowIntersectionRing.chowDecompositionType.{u}
def componentwiseChernIsMultiplicationType : Prop := ChowIntersectionRing.componentwiseChernIsMultiplicationType.{u}

def pureRelativeDimensionType : Prop := FlatPullbackOfChowProducts.pureRelativeDimensionType.{u}
def gradedRingPullbackType : Prop := FlatPullbackOfChowProducts.gradedRingPullbackType.{u}
def componentwiseRingPullbackType : Prop := FlatPullbackOfChowProducts.componentwiseRingPullbackType.{u}
def ambientRingPullbackType : Prop := FlatPullbackOfChowProducts.ambientRingPullbackType.{u}

def flatProjectionFormulaType : Prop := ChowProjectionForFlatProperMaps.projectionFormulaType.{u}
def flatComponentwiseProjectionFormulaType : Prop := ChowProjectionForFlatProperMaps.componentwiseProjectionFormulaType.{u}

def productChowExistsType : Prop := GraphPullbackAndChowProjection.productChowExistsType.{u}
def graphIntersectionType : Prop := GraphPullbackAndChowProjection.graphIntersectionType.{u}
def agreesWithFlatType : Prop := GraphPullbackAndChowProjection.agreesWithFlatType.{u}
def compFlatType : Prop := GraphPullbackAndChowProjection.compFlatType.{u}
def projectionFormulaType : Prop := GraphPullbackAndChowProjection.projectionFormulaType.{u}
def componentwiseProjectionFormulaType : Prop := GraphPullbackAndChowProjection.componentwiseProjectionFormulaType.{u}
def ambientProductChowExistsType : Prop := GraphPullbackAndChowProjection.ambientProductChowExistsType.{u}
def ambientProjectionFormulaType : Prop := GraphPullbackAndChowProjection.ambientProjectionFormulaType.{u}
def ambientAgreesWithFlatType : Prop := GraphPullbackAndChowProjection.ambientAgreesWithFlatType.{u}
def ambientCompFlatType : Prop := GraphPullbackAndChowProjection.ambientCompFlatType.{u}

def chowOperationsType : Prop := ChowCorrespondences.chowOperationsType.{u}
def ambientChowOperationsType : Prop := ChowCorrespondences.ambientChowOperationsType.{u}
def connectedChowExistsType : Prop := ChowCorrespondences.connectedChowExistsType.{u}
def componentChowExistsType : Prop := ChowCorrespondences.componentChowExistsType.{u}
def tripleChowExistsType : Prop := ChowCorrespondences.tripleChowExistsType.{u}
def correspondenceGradeType : Prop := ChowCorrespondences.correspondenceGradeType.{u}
def composeBilinearType : Prop := ChowCorrespondences.composeBilinearType.{u}
def composeAssociativeType : Prop := ChowCorrespondences.composeAssociativeType.{u}
def diagonalUnitType : Prop := ChowCorrespondences.diagonalUnitType.{u}
def matrixDirectSumType : Prop := ChowCorrespondences.matrixDirectSumType.{u}
def matrixAssociativeType : Prop := ChowCorrespondences.matrixAssociativeType.{u}
def matrixUnitType : Prop := ChowCorrespondences.matrixUnitType.{u}
def ambientDiagonalOnBlocksType : Prop := ChowCorrespondences.ambientDiagonalOnBlocksType.{u}

def chowDegreeExistsType : Prop := SurfaceDivisorIntersection.chowDegreeExistsType.{u}

/-- Obtain rings indexed by the dimensions of the given components. -/
def componentRingsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {ι : Type u} (E : ChowIntersectionRing.ComponentPresentation p ι),
    Nonempty (GraphPullbackAndChowProjection.ComponentRings E)

def degreeOnPointType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) (d : Chow X 0 →+ ℤ), IsChowDegree p d →
    ∀ x : CyclePoint X 0,
      letI := _root_.SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p x.1
      d (cycleClass 0 (Finsupp.single x 1)) = (Module.finrank k (X.residueField x.1) : ℤ)

def degreePushType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsProper f] (P : Chow X 0 →+ Chow Y 0), LiftsProperPush f 0 P →
    ∀ (d : Chow Y 0 →+ ℤ) (e : Chow X 0 →+ ℤ),
      IsChowDegree p d → IsChowDegree (f ≫ p) e → d.comp P = e

end Specs.GeoVolumeTwo.Intersection
