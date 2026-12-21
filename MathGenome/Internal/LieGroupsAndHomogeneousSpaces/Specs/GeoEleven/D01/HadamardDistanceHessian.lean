import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HadamardBasic

open Set
open scoped ContDiff Manifold
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.LengthDistance

namespace Specs.GeoEleven.HadamardDistanceHessian

/-- The half squared length distance is smooth and its Riemannian Hessian
dominates the metric. The Hessian is tested on the velocity of an affine
geodesic through the evaluation point, by taking the ordinary second
derivative along that geodesic. -/
def distanceHessianType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    ∀ (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)), RepresentsAffineCurvatureValue C R →
    (∀ (p : M) (x y : TangentSpace 𝓘(ℝ, E) p) (h : LinearIndependent ℝ ![x, y]),
      sectionalCurvatureValue g R p x y h ≤ 0) →
    completeDef g → ∀ p : M,
    let f : M → ℝ := fun x => (distanceDef g p x)^2 / 2
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ (γ : ℝ → M) (V : ∀ s, TangentSpace 𝓘(ℝ, E) (γ s))
        (J : Set ℝ), IsOpen J → IsGeodesicOnValue C γ V J →
        ∀ t ∈ J,
        ∃ a : ℝ, HasDerivAt (deriv (fun s => f (γ s))) a t ∧
          g.inner (γ t) (V t) (V t) ≤ a ∧
          (γ t = p ∨ Module.finrank ℝ E ≤ 1 → a = g.inner (γ t) (V t) (V t))

end Specs.GeoEleven.HadamardDistanceHessian
