import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphDispersion

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Restriction.CurvedGraphExtension

open Specs.AN06.Fourier Specs.AN06.Oscillation Specs.AN06.Restriction.GraphDispersion

/-- The curved graph integral is bounded from the patch's L² space to
space-time Lʳ, from the endpoint exponent through infinity. -/
def extensionBoundType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ≥0∞, graphOutputExponent d ≤ r →
      ∀ h : PatchL2 U,
        MemLp (graphExtension U φ χ h) r (spacetimeVolume d) ∧
        (eLpNorm (graphExtension U φ χ h) r (spacetimeVolume d)).toReal ≤ C * ‖h‖

end Specs.AN06.Restriction.CurvedGraphExtension
