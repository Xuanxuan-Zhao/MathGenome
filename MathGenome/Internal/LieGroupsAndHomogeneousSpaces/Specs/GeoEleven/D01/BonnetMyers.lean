import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LengthDistance

open scoped ContDiff Manifold
open _root_.GeoEleven (RiemannianMetricData)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.LengthDistance

namespace Specs.GeoEleven.BonnetMyers

/-- A complete connected Riemannian manifold of dimension at least two is
compact if its Ricci tensor is bounded below by `(n - 1) * κ * g` for `κ > 0`. -/
def compact_of_ricci_lower_boundType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
      (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)),
      IsLeviCivitaValue g C →
      ∀ R : CurvatureTensorData (M := M) 𝓘(ℝ, E),
        RepresentsAffineCurvatureValue C R →
        2 ≤ Module.finrank ℝ E →
        ∀ κ : ℝ, 0 < κ →
          (∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
            ((Module.finrank ℝ E : ℝ) - 1) * κ * g.inner p v v ≤ ricciValue R p v v) →
          completeValue g → CompactSpace M

end Specs.GeoEleven.BonnetMyers
