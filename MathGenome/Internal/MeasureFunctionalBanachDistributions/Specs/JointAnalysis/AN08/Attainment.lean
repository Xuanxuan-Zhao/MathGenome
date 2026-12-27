import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF

namespace JointAnalysis.AN08.BM.Spec
universe u v w

def attainmentType : Prop := ∀ {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [Nontrivial F],
    Module.finrank K E = Module.finrank K F →
    1 ≤ distanceValue K E F ∧ ∃ T : E ≃L[K] F,
      ‖T.toContinuousLinearMap‖ = 1 ∧ ‖T.symm.toContinuousLinearMap‖ = distanceValue K E F

end JointAnalysis.AN08.BM.Spec
