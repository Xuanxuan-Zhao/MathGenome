import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_01

open MeasureTheory
namespace Specs.JointAnalysis.AN03.D04_04

def exists_analytic_not_borel : Prop :=
  ∃ D : Set (ℕ → ℕ), D04_01.analyticSetValue D ∧
    ¬ D04_01.analyticSetValue Dᶜ ∧ ¬ MeasurableSet[borel (ℕ → ℕ)] D

end Specs.JointAnalysis.AN03.D04_04
