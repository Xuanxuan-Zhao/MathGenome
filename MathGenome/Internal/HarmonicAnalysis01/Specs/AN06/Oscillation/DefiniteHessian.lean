import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

/-! Uniform oscillatory decay for a definite Hessian (AN-06, Lemma 5.4). -/

open Set
open scoped ContDiff

namespace Specs.AN06.Oscillation

open Specs.AN06.Fourier

/-- The decay constant is uniform in the real frequency and in the added linear phase. -/
def definiteHessianDecayType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {a : Euclidean d → ℂ} {c : ℝ},
    0 < d → IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U →
    HasDefiniteHessian U φ c → SmoothCompactAmplitude U a →
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (v : Euclidean d),
      ‖oscillatoryIntegral U φ a lam v‖ ≤ C * (1 + |lam|) ^ (-(d : ℝ) / 2)

end Specs.AN06.Oscillation
