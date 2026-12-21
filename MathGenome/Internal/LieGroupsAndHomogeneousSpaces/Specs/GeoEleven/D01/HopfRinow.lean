import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.HopfRinow

open AffineDefs GeodesicDefs LengthDistance LeviCivitaBasic
open _root_.GeoEleven (RiemannianMetricData)

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

/-- Compactness of closed bounded sets for the metric realizing the Riemannian
length distance on the given manifold topology. -/
def ClosedBoundedCompact (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) : Prop :=
  ∃ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
    (∀ p q, @dist M d.toDist p q = distanceDef g p q) ∧
    (∀ K : Set M, IsClosed K → @Bornology.IsBounded M d.toBornology K → IsCompact K)

end

/-- The three completeness conditions for the given metric and its Levi-Civita connection. -/
def hopfRinowType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [ConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    (completeDef g ↔ GeodesicallyCompleteValue C) ∧ (completeDef g ↔ ClosedBoundedCompact g)

/-- A complete connected Riemannian manifold has a global geodesic whose
unit-time segment realizes the length distance. Its constant speed may be zero. -/
def minimizingGeodesicType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [ConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    completeDef g → ∀ p q : M,
    ∃ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)),
      IsGeodesicOnValue C γ V univ ∧ γ 0 = p ∧ γ 1 = q ∧
      piecewiseC1Def (E := E) 0 1 γ ∧
      (∀ t, speedDef g γ t = distanceDef g p q) ∧
      lengthDef g 0 1 γ = distanceDef g p q

end Specs.GeoEleven.HopfRinow
