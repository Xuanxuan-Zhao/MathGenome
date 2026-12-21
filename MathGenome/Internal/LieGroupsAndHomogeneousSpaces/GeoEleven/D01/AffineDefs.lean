import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Fields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineDefs

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.AffineDefs

/-- A smooth vector field bundled with its smoothness proof. -/
abbrev SmoothVectorField : SmoothVectorFieldType :=
  @SmoothVectorFieldValue

/-- An affine connection on the tangent bundle. The first argument of its operator
is the direction of covariant differentiation. -/
abbrev AffineConnection : AffineConnectionType :=
  @AffineConnectionValue

/-- Multiplication of a smooth vector field by a smooth real-valued function. -/
noncomputable def scaleField : scaleFieldType :=
  @scaleFieldValue

/-- The derivative of a smooth function along a smooth vector field. -/
noncomputable def fieldDerivative : fieldDerivativeType :=
  @fieldDerivativeValue

/-- The intrinsic Lie bracket, bundled as a smooth vector field. -/
noncomputable def smoothFieldBracket : smoothFieldBracketType :=
  @smoothFieldBracketValue

/-- The torsion of a connection on smooth fields. -/
noncomputable def affineTorsion : affineTorsionType :=
  @affineTorsionValue

/-- The curvature of a connection on smooth fields. -/
noncomputable def affineCurvature : affineCurvatureType :=
  @affineCurvatureValue

/-- Transport of a smooth field by the differential of a diffeomorphism. -/
noncomputable def pushforwardField : pushforwardFieldType :=
  @pushforwardFieldValue

/-- Preservation of covariant differentiation by pushforward. -/
def PreservesAffineConnection : PreservesAffineConnectionType :=
  @PreservesAffineConnectionValue

/-- Invariance under every acting diffeomorphism. -/
def InvariantAffineConnection : InvariantAffineConnectionType :=
  @InvariantAffineConnectionValue

/-- The differential relates each field to its pushforward. -/
theorem pushforwardField_related
    {E H M F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (X : SmoothVectorField (M := M) I) :
    FieldsRelated I J φ X (pushforwardField φ X) := by
  intro x
  change mfderiv I J φ x (X x) =
    mfderiv I J φ (φ.symm (φ x)) (X (φ.symm (φ x)))
  rw [φ.symm_apply_apply x]

end GeoEleven
