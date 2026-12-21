import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.CurvatureDefs

/-- A smooth trilinear tensor on the tangent bundle with values in the tangent bundle. -/
abbrev CurvatureTensor : CurvatureTensorType := @CurvatureTensorValue

/-- Apply the curvature tensor to three smooth vector fields. -/
noncomputable def curvatureField : curvatureFieldType := @curvatureFieldValue

/-- The tensor represents the connection curvature when it agrees on smooth fields. -/
def RepresentsAffineCurvature : RepresentsAffineCurvatureType := @RepresentsAffineCurvatureValue

/-- The Ricci form, obtained by tracing the first tangent input against the output. -/
noncomputable def ricci : ricciType := @ricciValue

/-- Explicit evaluation as the trace of the endomorphism sending X to R(X,Y)Z. -/
theorem ricci_apply
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (R : CurvatureTensor (M := M) I) (p : M) (Y Z : TangentSpace I p) :
    ricci R p Y Z = LinearMap.trace ℝ (TangentSpace I p) (((R.val p).flip Y).flip Z) :=
  rfl

/-- The metric pairing of the curvature output with a fourth tangent vector. -/
noncomputable def curvatureForm : curvatureFormType := @curvatureFormValue

/-- Sectional curvature on linearly independent tangent pairs. -/
noncomputable def sectionalCurvature : sectionalCurvatureType := @sectionalCurvatureValue

/-- The curvature tensor vanishes at each point. -/
def IsFlat : IsFlatType := @IsFlatValue

/-- Differentiate the curvature output and subtract the three differentiated input terms. -/
noncomputable def covariantCurvatureDerivative : covariantCurvatureDerivativeType :=
  @covariantCurvatureDerivativeValue

/-- The covariant derivative of the curvature tensor vanishes on all smooth fields. -/
def HasParallelCurvature : HasParallelCurvatureType := @HasParallelCurvatureValue

end GeoEleven
