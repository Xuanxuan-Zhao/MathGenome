import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Bundle

/-! The canonical smooth tangent bundle of GEO-06 C02.03 on the germ derivation fibers. -/
namespace Specs.Geo06.TangentBundleStructure

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.BoundaryData

universe u v

abbrev TotalSpaceType := Specs.SmoothManifolds.Tangent.Bundle.TotalSpaceType.{u}
def TotalSpaceValue : TotalSpaceType.{u} := @Specs.SmoothManifolds.Tangent.Bundle.TotalSpaceValue.{u}

abbrev projectionType := Specs.SmoothManifolds.Tangent.Bundle.projectionType.{u}
def projectionValue : projectionType.{u} := @Specs.SmoothManifolds.Tangent.Bundle.projectionValue.{u}

abbrev zeroSectionType := Specs.SmoothManifolds.Tangent.Bundle.zeroSectionType.{u}
def zeroSectionValue : zeroSectionType.{u} := @Specs.SmoothManifolds.Tangent.Bundle.zeroSectionValue.{u}

abbrev FiberCoordinatesType := Specs.SmoothManifolds.Tangent.Bundle.FiberCoordinatesType.{u}
def FiberCoordinatesValue : FiberCoordinatesType.{u} := @Specs.SmoothManifolds.Tangent.Bundle.FiberCoordinatesValue.{u}

abbrev TangentBundleStructureType := Specs.SmoothManifolds.Tangent.Bundle.TangentBundleStructureType.{u}
def TangentBundleStructureValue : TangentBundleStructureType.{u} := @Specs.SmoothManifolds.Tangent.Bundle.TangentBundleStructureValue.{u}

abbrev SmoothScalarType := Specs.SmoothManifolds.Tangent.Bundle.SmoothScalarType.{v}
def SmoothScalarValue : SmoothScalarType.{v} := @Specs.SmoothManifolds.Tangent.Bundle.SmoothScalarValue.{v}

abbrev fiberCoordinates_existsType := Specs.SmoothManifolds.Tangent.Bundle.fiberCoordinates_existsType.{u}
abbrev exists_bundleType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_existsType.{u}
abbrev canonicalType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_canonicalType.{u}
abbrev projection_smoothType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_projection_smoothType.{u}
abbrev locallyTrivialType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_locallyTrivialType.{u}
abbrev lift_smooth_iffType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_lift_smooth_iffType.{u,v}
abbrev transition_smoothType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_transition_smoothType.{u}
abbrev transition_jacobianType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_transition_jacobianType.{u}
abbrev zero_smoothType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_zero_smoothType.{u}
abbrev operations_smoothType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_operations_smoothType.{u,v}
abbrev operations_coordinatesType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_operations_coordinatesType.{u}
abbrev boundaryType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_boundaryType.{u}
abbrev zeroDimensionType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_zeroDimensionType.{u}
abbrev emptyType := Specs.SmoothManifolds.Tangent.Bundle.tangentBundle_emptyType.{u}

/-- The product of the base model and its full tangent fiber has the base model kind. -/
def tangentProductCoordinates_existsType : Prop :=
  ∀ (n : ℕ) (a : ModelKind), Nonempty (ProductCoordinates n a n .euclidean a)

/-- The ordinary product model boundary is the base model boundary times the full fiber. -/
def productCoordinates_faceType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} (C : ProductCoordinates n a m .euclidean a)
    (x : Euclidean n) (v : Euclidean m), x ∈ modelSet n a →
    (C.linearEquiv (x, v) ∈ modelFace (n+m) a ↔ x ∈ modelFace n a)

end Specs.Geo06.TangentBundleStructure
