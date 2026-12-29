import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData

open scoped ENNReal NNReal Asymptotics
open JointExpansions.AN13 JointExpansions.AN13.ScaleDataSpec
namespace Specs.JointExpansions.AN13
universe u v w

def basisLorentz : Prop :=
  ∀ α : ℝ, 0 < α → ∀ q : ScaleExponent, ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    let E := ENNReal.ofReal ‖f‖ + weightedEllQ q (fun n =>
      (n.val : ℝ≥0∞) ^ α * ENNReal.ofReal (termError b n.val f))
    let B := weightedEllQ q (fun n =>
      (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val))
    E ≤ C * B ∧ B ≤ D * E

def basisLorentzWeak : Prop :=
  ∀ α : ℝ, 0 < α →
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    ((fun n : ℕ => termError b n f) =O[Filter.atTop] (fun n => (n : ℝ) ^ (-α)) ↔
      (⨆ n : ℕ+, (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val)) < ⊤)

end Specs.JointExpansions.AN13
