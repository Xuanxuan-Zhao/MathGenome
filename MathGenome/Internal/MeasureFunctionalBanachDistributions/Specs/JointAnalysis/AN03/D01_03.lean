import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01
import Mathlib.Analysis.RCLike.Basic

open MeasureTheory TopologicalSpace
universe w u v
namespace Specs.JointAnalysis.AN03.D01_03

def pettis_measurability : Prop :=
  ∀ (𝕜 : Type w) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (μ : Measure X) [μ.IsComplete] (f : X → E),
    letI : MeasurableSpace 𝕜 := borel 𝕜
    AEStronglyMeasurable f μ ↔
      (∀ ℓ : E →L[𝕜] 𝕜, Measurable (fun x => ℓ (f x))) ∧
      ∃ (N : Set X) (S : Submodule 𝕜 E), MeasurableSet N ∧ μ N = 0 ∧
        IsClosed (S : Set E) ∧ IsSeparable (S : Set E) ∧ ∀ x ∉ N, f x ∈ S

end Specs.JointAnalysis.AN03.D01_03
