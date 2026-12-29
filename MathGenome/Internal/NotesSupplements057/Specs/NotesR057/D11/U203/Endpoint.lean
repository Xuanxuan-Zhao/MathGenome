import MathGenome.Internal.RealAnalysis.Specs.D11.Ch11.ConvolutionBound

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open scoped ENNReal

namespace Specs.NotesR057.D11.U203

/-- R057-D11-203. Absolute convergence and the sharp bound at each point
for the supplied representatives on the completed Lebesgue space. -/
def endpoint : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜],
    letI := lebesgueSpace_value d
    ∀ (k f : Point d → 𝕜), MemLp k 1 (lebesgue_value d) →
      MemLp f ∞ (lebesgue_value d) → ∀ x : Point d,
      Integrable (fun y => k y * f (x - y)) (lebesgue_value d) ∧
      ‖Specs.D11.Ch11.ConvolutionBound.convolution_value d k f x‖ₑ ≤
        (∫⁻ y, ‖k y * f (x - y)‖ₑ ∂lebesgue_value d) ∧
      (∫⁻ y, ‖k y * f (x - y)‖ₑ ∂lebesgue_value d) ≤
        eLpNorm k 1 (lebesgue_value d) * eLpNorm f ∞ (lebesgue_value d)

end Specs.NotesR057.D11.U203
