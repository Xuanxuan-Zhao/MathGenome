import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.NormalizedBall

namespace FourVolumeAnalysis.AN02.Expected

def closedBallCover : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ},
    NormalizedOn A F (Metric.closedBall a r) q → 0 < r →
    ∀ y : Y, normalizedDist A y (F a) ≤ (1 - q) * r →
      ∃ x ∈ Metric.closedBall a r, F x = y

def openBallCover : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ},
    NormalizedOn A F (Metric.closedBall a r) q → 0 < r →
    ∀ y : Y, normalizedDist A y (F a) < (1 - q) * r →
      ∃ x ∈ Metric.ball a r, F x = y

end FourVolumeAnalysis.AN02.Expected
