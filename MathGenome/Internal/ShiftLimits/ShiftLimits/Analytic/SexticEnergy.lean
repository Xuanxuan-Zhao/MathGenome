import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLowerEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticUpperEnergy

namespace ShiftLimits.Analytic.SexticEnergy

theorem upper_bound : Spec.upperBound :=
  OrdinaryV89.SexticUpperEnergy.upper_bound

theorem lower_bound : Spec.lowerBound := by
  intro q _ ψ _ v Φ radial CΦ hΦ B
  exact OrdinaryV89.SexticLowerEnergy.lower_energy ψ v B Φ radial CΦ hΦ

end ShiftLimits.Analytic.SexticEnergy
