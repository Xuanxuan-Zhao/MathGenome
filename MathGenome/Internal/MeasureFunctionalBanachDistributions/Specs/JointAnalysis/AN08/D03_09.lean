import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions

namespace JointAnalysis.AN08.Summing.Spec
open ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions.Spec
open scoped ENNReal
universe u v w

def TwoSummingHilbertSchmidt : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 H] [InnerProductSpace 𝕜 G]
    [CompleteSpace H] [CompleteSpace G] (T : H →L[𝕜] G),
    (AbsolutelySumming 2 T ↔ IsHilbertSchmidtValue T) ∧
    ∀ {ι : Type w} (e : ι → H), IsBasis (𝕜 := 𝕜) e →
      HilbertSchmidtSquareValue T = (⨆ s : Finset ι, ∑ i ∈ s, ENNReal.ofReal (‖T (e i)‖ ^ 2)) ∧
      (AbsolutelySumming 2 T → piNorm 2 T = Real.sqrt (BasisSquareSumValue T e).toReal)

def TwoSummingIdentity : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [FiniteDimensional 𝕜 H],
    AbsolutelySumming 2 (ContinuousLinearMap.id 𝕜 H) ∧
    piNorm 2 (ContinuousLinearMap.id 𝕜 H) = Real.sqrt (Module.finrank 𝕜 H)

end JointAnalysis.AN08.Summing.Spec
