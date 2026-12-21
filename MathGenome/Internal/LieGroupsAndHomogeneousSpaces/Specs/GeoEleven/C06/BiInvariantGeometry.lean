import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.C06.BiInvariantGeometry

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs C06.BiInvariantConnection C06.BiInvariantMetric GeodesicBasic LeviCivitaBasic
open Exponential (expValue)

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

/-- The translated exponential with its left-translated velocity is the maximal
geodesic through the prescribed initial phase, with domain all of real time. -/
def MaximalExponentialGeodesic (C : AffineConnectionValue (M := G) I)
    (g : G) (X : 𝔤) : Prop :=
  ∃ J : D13Unified.OpenTimeInterval, J.carrier = univ ∧
    IsMaximalThroughValue C ⟨g, mfderiv I I (g * ·) (1 : G) X⟩ J
      (fun t => ⟨g * expValue (t • X), leftInvariantField X (g * expValue (t • X))⟩)

end

/-- The geodesic formula for the Levi-Civita connection of any bi-invariant metric. -/
def maximalExponentialGeodesicType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G],
    ∀ (m : RiemannianMetricData (M := G) 𝓘(ℝ, E)), LeftInvariant m → RightInvariant m →
      ∀ (C : AffineConnectionValue (M := G) 𝓘(ℝ, E)), IsLeviCivitaValue m C →
        ∀ (g : G) (X : GroupLieAlgebra 𝓘(ℝ, E) G), MaximalExponentialGeodesic C g X

/-- C06.04 for every positive inner product at the identity, including
compact existence and the connection, curvature and geodesic formulas. -/
def biInvariantGeometryType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G],
    (CompactSpace G → ∃ m : RiemannianMetricData (M := G) 𝓘(ℝ, E),
      LeftInvariant m ∧ RightInvariant m) ∧
    ∀ (b : E →L[ℝ] E →L[ℝ] ℝ), (∀ u v, b u v = b v u) → (∀ u ≠ 0, 0 < b u u) →
      ∃! m : RiemannianMetricData (M := G) 𝓘(ℝ, E),
        LeftInvariant m ∧ (∀ u v : E, m.inner (1 : G) u v = b u v) ∧
        (RightInvariant m ↔ AdInvariant (G := G) b) ∧
        (RightInvariant m →
          ∃! C : AffineConnectionValue (M := G) 𝓘(ℝ, E), IsLeviCivitaValue m C ∧
            (∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
              C.cov (leftInvariantField X) (leftInvariantField Y) =
                (1 / 2 : ℝ) • leftInvariantField ⁅X, Y⁆) ∧
            (∀ X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G,
              affineCurvatureValue C (leftInvariantField X) (leftInvariantField Y)
                (leftInvariantField Z) = (-1 / 4 : ℝ) • leftInvariantField ⁅⁅X, Y⁆, Z⁆) ∧
            ∀ (g : G) (X : GroupLieAlgebra 𝓘(ℝ, E) G), MaximalExponentialGeodesic C g X)

end Specs.GeoEleven.C06.BiInvariantGeometry
