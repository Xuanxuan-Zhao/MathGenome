import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Minimax
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FourVolumeAnalysis.AN17
universe u v

/-- The boundary gap is expressed pointwise since the continuous boundary
energy attains its maximum on the nonempty compact boundary. -/
def MapDescentSpec : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set K} {g : C(↥B, X)} {J : X → ℝ},
    ContDiff ℝ 1 J → B.Nonempty → IsClosed B →
    ∀ (γ : FixedBoundary B g) {ε : ℝ}, 0 < ε →
    (∀ b : B, J (g b) < maxEnergy J γ) →
    (∀ q : K, J (γ.val q) = maxEnergy J γ →
      2 * ε < ‖fderiv ℝ J (γ.val q)‖) →
    ∃ s : ℝ, 0 < s ∧ ∃ η : FixedBoundary B g,
      dist η γ ≤ s ∧ maxEnergy J η ≤ maxEnergy J γ - 3 * s * ε / 2

end FourVolumeAnalysis.AN17
