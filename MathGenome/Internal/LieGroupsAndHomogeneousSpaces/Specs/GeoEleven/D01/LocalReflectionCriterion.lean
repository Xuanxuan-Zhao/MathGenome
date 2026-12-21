import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NormalCoordinates
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature

open Set
open scoped ContDiff Manifold
open _root_.GeoEleven (RiemannianMetricData)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.NormalCoordinates

namespace Specs.GeoEleven.LocalReflectionCriterion

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ, E)

/-- The geodesic reflection at `p` is an isometry on some normal ball.
The formula on that ball makes it a self-inverse diffeomorphism there. -/
def HasLocalIsometricReflectionValue
    (g : RiemannianMetricData (M := M) I) (C : AffineConnectionValue (M := M) I)
    (p : M) : Prop :=
  ∃ (r : ℝ) (b : PartialDiffeomorph I I E M ∞) (s : M → M),
    0 < r ∧ b.source = tangentBall g p r ∧ 0 ∈ b.source ∧ b 0 = p ∧
    (∀ v ∈ b.source, (tangentSpaceCastModel I p).symm v ∈ geodesicExpDomainValue C p ∧
      b v = expAt C p ((tangentSpaceCastModel I p).symm v)) ∧
    (∀ v ∈ b.source, s (b v) = b (-v)) ∧
    ContMDiffOn I I ∞ s b.target ∧
    ∀ q ∈ b.target, ∀ v w : TangentSpace I q,
      g.inner (s q) (mfderiv I I s q v) (mfderiv I I s q w) = g.inner q v w

set_option linter.checkUnivs false in
def HasLocalIsometricReflectionType := type_of% @HasLocalIsometricReflectionValue

/-- The local assertion of D01.07. The connection and curvature tensor are
the Levi-Civita connection and its represented curvature. -/
def criterionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
      (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
      IsLeviCivitaValue g C → RepresentsAffineCurvatureValue C R →
        ((∀ p, HasLocalIsometricReflectionValue g C p) ↔ HasParallelCurvatureValue C R)

end

end Specs.GeoEleven.LocalReflectionCriterion
