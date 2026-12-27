import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.CountableDensities
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C04CanonicalMap

namespace Specs.JointAnalysis.AN03.C03_16

def sequence_l1.{u} : Prop :=
  (C03_12.RNPValue.{0,u} (lp (fun _ : ℕ => ℝ) 1) ∧
    ¬ ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue ℝ (lp (fun _ : ℕ => ℝ) 1)) ∧
  (C03_12.RNPValue.{0,u} (lp (fun _ : ℕ => ℂ) 1) ∧
    ¬ ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue ℂ (lp (fun _ : ℕ => ℂ) 1))

end Specs.JointAnalysis.AN03.C03_16
