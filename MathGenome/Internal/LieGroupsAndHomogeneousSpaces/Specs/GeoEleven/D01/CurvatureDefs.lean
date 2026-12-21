import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Fin.VecNotation

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CurvatureDefs

open Specs.GeoEleven.AffineDefs
open _root_.GeoEleven (RiemannianMetricData)

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A smooth tangent-valued trilinear tensor. Smoothness is expressed by evaluation
on smooth tangent fields. -/
structure CurvatureTensorData (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] where
  val : (p : M) → TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ]
    TangentSpace I p →ₗ[ℝ] TangentSpace I p
  smooth : ∀ X Y Z : SmoothVectorFieldValue (M := M) I,
    ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, val p (X p) (Y p) (Z p)⟩ : TangentBundle I M))

abbrev CurvatureTensorValue : type_of% @CurvatureTensorData := @CurvatureTensorData

/-- Evaluation of the tensor on three smooth fields. -/
def curvatureFieldValue (R : CurvatureTensorData (M := M) I)
    (X Y Z : SmoothVectorFieldValue (M := M) I) : SmoothVectorFieldValue (M := M) I :=
  ⟨fun p ↦ R.val p (X p) (Y p) (Z p), R.smooth X Y Z⟩

/-- The fiber tensor agrees with the curvature of the connection on smooth fields. -/
def RepresentsAffineCurvatureValue [FiniteDimensional ℝ E]
    (conn : AffineConnectionValue (M := M) I) (R : CurvatureTensorData (M := M) I) : Prop :=
  ∀ (X Y Z : SmoothVectorFieldValue (M := M) I) (p : M),
    R.val p (X p) (Y p) (Z p) = affineCurvatureValue conn X Y Z p

/-- The Ricci form contracts the first tangent input against the output. -/
def ricciValue [FiniteDimensional ℝ E] (R : CurvatureTensorData (M := M) I) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
  let V := TangentSpace I p
  let swap : (V →ₗ[ℝ] V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V) := LinearMap.lflip
  let contract := LinearMap.llcomp ℝ V (V →ₗ[ℝ] V) ℝ (LinearMap.trace ℝ V)
  contract.comp (swap.toLinearMap.comp (R.val p).flip)

/-- The metric paired with the output of curvature. -/
def curvatureFormValue (g : RiemannianMetricData (M := M) I)
    (R : CurvatureTensorData (M := M) I) (p : M) (X Y Z W : TangentSpace I p) : ℝ :=
  g.inner p (R.val p X Y Z) W

/-- The sectional curvature of an independent tangent pair. -/
def sectionalCurvatureValue (g : RiemannianMetricData (M := M) I)
    (R : CurvatureTensorData (M := M) I) (p : M)
    (X Y : TangentSpace I p) (_h : LinearIndependent ℝ ![X, Y]) : ℝ :=
  curvatureFormValue g R p X Y Y X /
    (g.inner p X X * g.inner p Y Y - (g.inner p X Y) ^ 2)

/-- Flatness is vanishing of the full curvature tensor. -/
def IsFlatValue (R : CurvatureTensorData (M := M) I) : Prop :=
  ∀ p, R.val p = 0

/-- The covariant derivative of curvature, evaluated along W on X, Y, Z. -/
def covariantCurvatureDerivativeValue (conn : AffineConnectionValue (M := M) I)
    (R : CurvatureTensorData (M := M) I)
    (W X Y Z : SmoothVectorFieldValue (M := M) I) : SmoothVectorFieldValue (M := M) I :=
  conn.cov W (curvatureFieldValue R X Y Z) -
    curvatureFieldValue R (conn.cov W X) Y Z -
    curvatureFieldValue R X (conn.cov W Y) Z -
    curvatureFieldValue R X Y (conn.cov W Z)

/-- Parallel curvature means that its covariant derivative vanishes. -/
def HasParallelCurvatureValue (conn : AffineConnectionValue (M := M) I)
    (R : CurvatureTensorData (M := M) I) : Prop :=
  ∀ W X Y Z, covariantCurvatureDerivativeValue conn R W X Y Z = 0

/-- Pointwise evaluation of the Ricci contraction in the source slot order. -/
def ricci_applyType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (R : CurvatureTensorData (M := M) I)
    (p : M) (Y Z : TangentSpace I p),
    ricciValue R p Y Z = LinearMap.trace ℝ (TangentSpace I p) (((R.val p).flip Y).flip Z)

set_option linter.checkUnivs false

def CurvatureTensorType := type_of% @CurvatureTensorValue
def curvatureFieldType := type_of% @curvatureFieldValue
def RepresentsAffineCurvatureType := type_of% @RepresentsAffineCurvatureValue
def ricciType := type_of% @ricciValue
def curvatureFormType := type_of% @curvatureFormValue
def sectionalCurvatureType := type_of% @sectionalCurvatureValue
def IsFlatType := type_of% @IsFlatValue
def covariantCurvatureDerivativeType := type_of% @covariantCurvatureDerivativeValue
def HasParallelCurvatureType := type_of% @HasParallelCurvatureValue

end

end Specs.GeoEleven.CurvatureDefs
