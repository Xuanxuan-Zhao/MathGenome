import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_06

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04

universe u v

namespace Specs.JointAnalysis.AN03.C04_08

def sigmaFiniteDisintegration : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T] [Nonempty T],
    IsStandardBorel T → ∀ (M : Measure (S × T)) [SigmaFinite (M.map Prod.fst)],
    let μ := M.map Prod.fst
    let represents := fun K : Kernel S T =>
      ∀ C : Set (S × T), MeasurableSet C →
        M C = ∫⁻ s, K s {t | (s, t) ∈ C} ∂μ
    (∃ K : Kernel S T, IsMarkovKernel K ∧ represents K) ∧
    ∀ (K L : Kernel S T) [IsMarkovKernel K] [IsMarkovKernel L],
      represents K → represents L →
      ∃ N : Set S, MeasurableSet N ∧ μ N = 0 ∧ ∀ s ∉ N, K s = L s

end Specs.JointAnalysis.AN03.C04_08
