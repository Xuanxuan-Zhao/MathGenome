import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Minimax
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_01

open Filter Topology
namespace FourVolumeAnalysis.AN17.MinimaxSpec

universe u v

/-- Theorem 4.5. The supremum on the closed nonempty boundary is a maximum. -/
def fixedBoundaryMinimax : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set K} {g : C(↥B, X)} {J : X → ℝ} (hJ : ContDiff ℝ 1 J),
    B.Nonempty → IsClosed B → Nonempty (FixedBoundary B g) →
    (⨆ b : B, J (g b)) < minimaxLevel J B g →
    (∃ u : ℕ → X, Tendsto (fun n => J (u n)) atTop (𝓝 (minimaxLevel J B g)) ∧
      Tendsto (fun n => ‖fderiv ℝ J (u n)‖) atTop (𝓝 0)) ∧
    (PalaisSmaleAt J hJ (minimaxLevel J B g) → IsCriticalValue J hJ (minimaxLevel J B g))

end FourVolumeAnalysis.AN17.MinimaxSpec
