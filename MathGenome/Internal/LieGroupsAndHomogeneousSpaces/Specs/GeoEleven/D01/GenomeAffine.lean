import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeFields
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra

open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open P202.ConnectionData P202.TorsionMetricData

namespace Specs.GeoEleven.GenomeAffine

open Specs.GeoEleven.AffineDefs

/-- On corresponding atlases the P202 tangent connection is the same
operator on smooth fields. The field identification is the one obtained
by evaluating smooth germs, with the identity identification on scalars. -/
def connectionComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    Matches a S →
    ∃ (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ]
          SmoothManifolds.TangentData.TangentSpace S x)
      (F : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
      (A : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ ≃ SmoothManifolds.TangentData.GlobalSmooth S)
      (D : AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S)),
      (∀ x, Evaluates x (L x)) ∧
      (∀ X x, (F X).val x = L x (X x)) ∧
      (∀ f x, (A f).val x = f x) ∧
      (∀ f X, F (scaleFieldValue f X) = mulSection (A f) (F X)) ∧
      (∀ X f, A (fieldDerivativeValue X f) = act S (F X) (A f)) ∧
      (∀ X Y, F (smoothFieldBracketValue X Y) = bracket (F X) (F Y)) ∧
      (∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
      (∀ C X Y, F (affineTorsionValue C X Y) = torsion (D C) (F X) (F Y)) ∧
      (∀ C X Y Z, F (affineCurvatureValue C X Y Z) =
        P202.CurvatureData.curvature (D C) (F X) (F Y) (F Z))

end Specs.GeoEleven.GenomeAffine
