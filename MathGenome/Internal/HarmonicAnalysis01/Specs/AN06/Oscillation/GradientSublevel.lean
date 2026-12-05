import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

/-! Gradient separation and the uniform sublevel estimate in the proof of Lemma 5.4. -/

open MeasureTheory Set
open scoped ContDiff

namespace Specs.AN06.Oscillation

open Specs.AN06.Fourier

/-- A definite Hessian gives a lower Lipschitz bound for every translated gradient. -/
def translatedGradientNormSubLowerBoundType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {c : ℝ},
    0 < d → IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U →
    HasDefiniteHessian U φ c →
    ∀ (v : Euclidean d) {x y : Euclidean d}, x ∈ U → y ∈ U →
      c * ‖x - y‖ ≤ ‖translatedGradient U φ v x - translatedGradient U φ v y‖

/-- The Lebesgue volume bound has a constant depending only on dimension. -/
def translatedGradientSublevelVolumeType : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {c : ℝ},
      IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U → HasDefiniteHessian U φ c →
      ∀ (v : Euclidean d) {r : ℝ}, 0 < r →
        (volume : Measure (Euclidean d)) {x | x ∈ U ∧ ‖translatedGradient U φ v x‖ ≤ r}
          ≤ ENNReal.ofReal (C * (r / c) ^ d)

end Specs.AN06.Oscillation
