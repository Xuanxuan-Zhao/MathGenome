import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineDimensionHeight
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GenericFibreDimensionBound
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeComponentDimensions
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConstructibleImages
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiberDimensionOnSource
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperFiberDimension

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralSchemeDimension
open Specs.SchemeComponentDimensions Specs.SchemeFoundations.SchemeDimensionAtPoint

universe u v
namespace Specs.GeoVolumeTwo.Dimension

/- Reuse the full Volume I propositions, including their structural field algebras. -/
def affineHeight : Prop :=
  _root_.SchemeFoundations.Specs.AffineDimensionHeight.affineHeightType.{u,v}

def integralDimension : Prop :=
  _root_.SchemeFoundations.Specs.IntegralSchemeDimension.dimensionType.{u}

def stalkDimension : Prop :=
  _root_.SchemeFoundations.Specs.IntegralSchemeDimension.stalkDimensionType.{u}

def openDimension : Prop :=
  _root_.SchemeFoundations.Specs.IntegralSchemeDimension.openDimensionType.{u}

def genericFiberBound : Prop :=
  _root_.SchemeFoundations.Specs.GenericFibreDimensionBound.genericFibreDimensionBoundType.{u}

def componentStructure : Prop :=
  _root_.Specs.SchemeComponentDimensions.reducedComponentStructureType.{u}

def dimensionSupComponents : Prop :=
  _root_.Specs.SchemeComponentDimensions.dimensionSupComponentsType.{u}

def dimensionMaxComponent : Prop :=
  _root_.Specs.SchemeComponentDimensions.dimensionMaxComponentType.{u}

def dimensionBaseChange : Prop :=
  _root_.Specs.SchemeFoundations.FieldExtensionDimension.dimensionBaseChangeType.{u}

def constructibleImage : Prop :=
  _root_.Specs.SchemeFoundations.isConstructibleImageOfFiniteType.{u}

def finiteLocalFiberDimension : Prop :=
  _root_.Specs.SchemeFoundations.FiberDimensionOnSource.finiteFiberDimensionAtType.{u}

def finiteFiberDimension : Prop :=
  _root_.Specs.SchemeFoundations.ProperFiberDimension.finiteFiberDimensionType.{u}

def fiberDimensionEqBotIff : Prop :=
  _root_.Specs.SchemeFoundations.ProperFiberDimension.fiberDimensionEqBotIffType.{u}

def fiberDimensionGtLocus : Prop :=
  _root_.Specs.SchemeFoundations.ProperFiberDimension.fiberDimensionGtLocusType.{u}

def properFiberSemicontinuous : Prop :=
  _root_.Specs.SchemeFoundations.ProperFiberDimension.upperSemicontinuousFiberDimensionType.{u}

def componentIntegral : Prop :=
  ∀ (X : Scheme.{u}) (C : irreducibleComponents X),
    IsIntegral (componentIdeal X C).subscheme

/-- Dimension count for an integral incidence variety over its integral image
closure, expressed for any compatible extension of the two function fields. -/
def incidenceDimension : Prop :=
  ∀ (k : Type u) [Field k] (Z B : Scheme.{u}) [IsIntegral Z] [IsIntegral B]
    (z : Z ⟶ Spec (.of k)) (b : B ⟶ Spec (.of k))
    [LocallyOfFiniteType z] [QuasiCompact z] [LocallyOfFiniteType b] [QuasiCompact b],
    letI := functionFieldAlgebra z
    letI := functionFieldAlgebra b
    ∀ [Algebra B.functionField Z.functionField]
      [IsScalarTower k B.functionField Z.functionField],
      ∃ m n : ℕ, topologicalKrullDim B = (m : WithBot ℕ∞) ∧
        Algebra.trdeg B.functionField Z.functionField = (n : Cardinal) ∧
        topologicalKrullDim Z = ((m + n : ℕ) : WithBot ℕ∞)

def localFiberSemicontinuous : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f],
    UpperSemicontinuous (fiberDimensionAtValue f)

end Specs.GeoVolumeTwo.Dimension
