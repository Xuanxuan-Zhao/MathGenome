import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_08
import MathGenome.Internal.RealAnalysis.D11.Ch15.PolarDecomposition

namespace JointAnalysis.AN03.C03_08

theorem polar_complex : Specs.JointAnalysis.AN03.C03_08.polar_complex := by
  intro X _ ν
  obtain ⟨v, hm, hi, hu, hrep, huniq⟩ :=
    D11.Ch15.PolarDecomposition.polar_complex ν
  exact ⟨v, hm, hi, Filter.Eventually.of_forall hu, hu, hrep, huniq⟩

theorem polar_signed : Specs.JointAnalysis.AN03.C03_08.polar_signed :=
  D11.Ch15.PolarDecomposition.polar_signed

end JointAnalysis.AN03.C03_08
