import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.NormalizedBall

namespace FourVolumeAnalysis.AN02.Expected

/-- AN02-D03-02. The value v represents the single inaccurate evaluation at x. -/
def residualAndLinearization : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (A : X ≃L[ℝ] Y) (F : X → Y) (a : X) (r q : ℝ), 0 < r →
    NormalizedOn A F (Metric.closedBall a r) q →
  ∀ G : Y → X, Set.InvOn G F (Metric.closedBall a r) (F '' Metric.closedBall a r) →
  ∀ y ∈ F '' Metric.closedBall a r,
    (∀ x ∈ Metric.closedBall a r, ‖x - G y‖ ≤ ‖A.symm (F x - y)‖ / (1 - q)) ∧
    (∀ w ∈ F '' Metric.closedBall a r,
      ‖G y - G w - A.symm (y - w)‖ ≤ q / (1 - q) * ‖A.symm (y - w)‖) ∧
    (∀ x ∈ Metric.closedBall a r, ∀ (v : Y) (δ : ℝ), ‖A.symm (v - F x)‖ ≤ δ →
      ‖x - G y‖ ≤ (‖A.symm (v - y)‖ + δ) / (1 - q))

end FourVolumeAnalysis.AN02.Expected
