import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_05

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04

universe u v

namespace Specs.JointAnalysis.AN03.C04_06

def disintegration : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T] [Nonempty T],
    IsStandardBorel T → ∀ (M : Measure (S × T)) [IsProbabilityMeasure M],
    let μ := M.map Prod.fst
    IsProbabilityMeasure μ ∧
    (∀ A : Set S, MeasurableSet A → μ A = M (A ×ˢ (Set.univ : Set T))) ∧
    (∃ K : Kernel S T, IsMarkovKernel K ∧ M = kernelMeasure μ K) ∧
    ∀ (K L : Kernel S T) [IsMarkovKernel K] [IsMarkovKernel L],
      M = kernelMeasure μ K → M = kernelMeasure μ L →
      ∃ N : Set S, MeasurableSet N ∧ μ N = 0 ∧ ∀ s ∉ N, K s = L s

end Specs.JointAnalysis.AN03.C04_06
