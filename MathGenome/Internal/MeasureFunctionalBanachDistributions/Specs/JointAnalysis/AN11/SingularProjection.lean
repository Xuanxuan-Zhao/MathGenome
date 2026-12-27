import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01

namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace

def singularProjection : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω),
    Prod.fst '' wavefrontSetValue u = singularSupportValue u

end JointAnalysis.AN11.Expected
