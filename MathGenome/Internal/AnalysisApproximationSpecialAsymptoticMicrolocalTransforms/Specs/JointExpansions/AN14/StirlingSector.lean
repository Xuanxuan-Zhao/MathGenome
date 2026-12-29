import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SlitLogGamma

open Complex MeasureTheory Set
namespace JointExpansions.AN14

def Specs.stirlingSector : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < Real.pi → ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, 0 < ‖z‖ → |arg z| ≤ Real.pi - δ →
      ‖∫ t : ℝ in Ioi 0, (stirlingP2 t : ℂ) / (z + t)^2‖ ≤ C / ‖z‖^3

end JointExpansions.AN14
