import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.WeakstarSequenceQualification

open ExpandedFA.P1 ExpandedFA.P1.WeakstarSequenceQualification
open scoped Topology

namespace JointAnalysis.AN07.D01_06Spec

/-- AN07-D01-06. Coordinate n indexes the paper's (n+1)st entry.
The functionals are the corresponding evaluations multiplied by n+1. -/
def statement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜],
    (∀ x : C00L1 𝕜, Bounded (Set.range fun n => Spec.FunctionalValue 𝕜 n x)) ∧
    (¬ ∀ V ∈ 𝓝 (0 : 𝕜), ∃ U ∈ 𝓝 (0 : C00L1 𝕜),
      ∀ n, Spec.FunctionalValue 𝕜 n '' U ⊆ V) ∧
    IsBornological 𝕜 (C00L1 𝕜) ∧ ¬ IsBarrelled 𝕜 (C00L1 𝕜)

end JointAnalysis.AN07.D01_06Spec
