import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KEndpointCharts

/-! The length estimate in the endpoint charts of C04.05. -/

open unitInterval

namespace Geo05.ChartLengthSpec

open ChartGridSpec (Grid)
open EndpointChartSpec (ChartsAt Samples)
open LocalSegmentSpec (LocalGeodesic)
open LocalSegmentSpec.LocalGeodesic (endpoint)

universe u

def lengthType := ∀ {X : Type u} [MetricSpace X] {o : X}, LocalGeodesic o → ℝ

/-- The real length of the underlying path on the whole unit interval. -/
noncomputable def length : lengthType.{u} :=
  fun c => (Specs.Geo05.PathOps.lengthValue
    (⟨c.val, c.property.1, rfl⟩ : Path _ (endpoint c))).toReal

/-- Length varies by at most the distance between the two endpoints. -/
def lengthEstimate : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {c : LocalGeodesic o}, Samples G c →
    ∀ c₁ ∈ Metric.closedBall c δ, ∀ c₂ ∈ Metric.closedBall c δ,
      |length c₁ - length c₂| ≤ dist (endpoint c₁) (endpoint c₂)

/-- Every based local geodesic has an isometric endpoint chart with the length estimate. -/
def existsChartWithLengthEstimate : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ {o : X} (c : LocalGeodesic o), ∃ δ > 0, ChartsAt c δ ∧
      ∀ c₁ ∈ Metric.closedBall c δ, ∀ c₂ ∈ Metric.closedBall c δ,
        |length c₁ - length c₂| ≤ dist (endpoint c₁) (endpoint c₂)

end Geo05.ChartLengthSpec
