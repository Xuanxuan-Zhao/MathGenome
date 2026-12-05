import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphDispersion

open MeasureTheory
open scoped ContDiff ENNReal

namespace Specs.FourierAN06.Oscillatory

open Specs.AN06.Fourier Specs.AN06.Oscillation Specs.AN06.Restriction.GraphDispersion

/-- Uniform extension bounds on a graph patch with quantitatively separated gradients.
The output range starts at `2(d+2)/d` and includes infinity. -/
def separatedGraphExtensionType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {χ : Euclidean d → ℂ} {c : ℝ},
    0 < d → IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U →
    0 < c → (∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤
      ‖gradientWithin φ U x - gradientWithin φ U y‖) →
    SmoothCompactAmplitude U χ →
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ≥0∞, graphOutputExponent d ≤ r →
      ∀ h : PatchL2 U,
        MemLp (graphExtension U φ χ h) r (spacetimeVolume d) ∧
        (eLpNorm (graphExtension U φ χ h) r (spacetimeVolume d)).toReal ≤ C * ‖h‖

end Specs.FourierAN06.Oscillatory
