import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilTest

open MeasureTheory
open scoped CompactlySupported Manifold ContDiff

namespace Specs.GeoEleven.C06.WeilLift

/-- Every real quotient test admits a compactly supported lift through fiber averaging.
A nonnegative test admits a nonnegative lift. -/
def HasPositiveLifts {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)) : Prop :=
  ∀ φ : C_c(G ⧸ H, ℝ), ∃ f : C_c(G, ℝ), T f = φ ∧ (0 ≤ φ → 0 ≤ f)

def weilTest_positiveLiftsType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure], IsClosed (H : Set G) →
    ∀ T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ),
      WeilTest.IsFiberAverage μ T → HasPositiveLifts T

/-- The Lie group version for the source's nonzero Radon left Haar measure. -/
def weilTest_positiveLiftsLieType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (μ : @Measure H (borel H)), (hH : IsClosed (H : Set G)) →
    letI := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞) (G := G)
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    letI : MeasurableSpace H := borel H
    Specs.D11.Ch21.HaarDefinition.leftHaarValue μ →
    ∀ T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ),
      WeilTest.IsFiberAverage μ T → HasPositiveLifts T

end Specs.GeoEleven.C06.WeilLift
