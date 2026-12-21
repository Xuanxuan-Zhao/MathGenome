import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NormalCoordinates
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set
open scoped ContDiff Manifold
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.LengthDistance Specs.GeoEleven.NormalCoordinates

namespace Specs.GeoEleven.HadamardBasic

/-- The Cartan–Hadamard theorem in the original smooth structure. The source of
the exponential is written in the fixed linear model of the tangent fiber.
Radial geodesics realize the Riemannian length distance, and geodesic segments
with the same ordered endpoints agree after affine normalization. -/
def cartanHadamardType : Prop :=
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
      geodesicExpDomainValue C p = univ ∧
      (∃ D : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        ∀ v : E, D v = expAt C p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)) ∧
      (∀ v : TangentSpace 𝓘(ℝ, E) p,
        ∃ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)),
          IsGeodesicOnValue C γ V univ ∧ HasGeodesicInitialDataValue γ V p v ∧
          (∀ t : ℝ, γ t = expAt C p (t • v)) ∧
          piecewiseC1Def (E := E) 0 1 γ ∧
          lengthDef g 0 1 γ = distanceDef g p (expAt C p v)) ∧
      (∀ (q : M) (a b c d : ℝ), a < b → c < d →
        ∀ (J K : D13Unified.OpenTimeInterval)
          (γ η : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t))
          (W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (η t)),
          Icc a b ⊆ J.carrier → Icc c d ⊆ K.carrier →
          IsGeodesicOnValue C γ V J.carrier → IsGeodesicOnValue C η W K.carrier →
          γ a = p → η c = p → γ b = q → η d = q →
          ∀ t ∈ Icc (0 : ℝ) 1, γ ((b - a) * t + a) = η ((d - c) * t + c))

end Specs.GeoEleven.HadamardBasic
