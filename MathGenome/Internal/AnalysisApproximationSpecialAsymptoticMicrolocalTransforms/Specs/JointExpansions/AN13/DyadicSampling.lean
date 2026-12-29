import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData

open scoped ENNReal
namespace JointExpansions.AN13.DyadicSamplingSpec
open ScaleDataSpec

def dyadicSamplingType : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ q : ScaleExponent,
    scaleEquivalent
      (fun a : {a : ℕ+ → ℝ≥0∞ // Antitone a} =>
        weightedEllQ q fun n => (n.val : ℝ≥0∞) ^ s * a.val n)
      (fun a => ellQ q fun j : ℕ =>
        ((2 : ℝ≥0∞) ^ j) ^ s * a.val (2 ^ j))

end JointExpansions.AN13.DyadicSamplingSpec
