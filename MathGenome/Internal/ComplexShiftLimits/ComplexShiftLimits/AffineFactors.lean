import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CombinationPhase

namespace ComplexShiftLimits

noncomputable section

abbrev AffineCutoffAdmissible := @AffineFactorsSpec.AffineCutoffAdmissible
abbrev AffineModelsAdmissible := @AffineFactorsSpec.AffineModelsAdmissible
abbrev affineUntwisted := @AffineFactorsSpec.affineUntwisted
abbrev affineCoefficients := @AffineFactorsSpec.affineCoefficients
abbrev affinePrimePower := AffineFactorsSpec.affinePrimePower
abbrev restrictAffinePrimes := AffineFactorsSpec.restrictAffinePrimes
abbrev profiniteAffineArgument := @AffineFactorsSpec.profiniteAffineArgument
abbrev profiniteAffineWeight := @AffineFactorsSpec.profiniteAffineWeight
abbrev profiniteSmallPrimePart := AffineFactorsSpec.profiniteSmallPrimePart
abbrev affineSmallPrimeMean := @AffineFactorsSpec.affineSmallPrimeMean
abbrev affinePrimeMean := AffineFactorsSpec.affinePrimeMean
abbrev affineLargePrimeMean := AffineFactorsSpec.affineLargePrimeMean
abbrev affineSingularFactor := @AffineFactorsSpec.affineSingularFactor
abbrev affineSingularProduct := @AffineFactorsSpec.affineSingularProduct

def affineOscillatoryIntegral {k : ℕ} (forms : AffineForms k) (N : ShiftSpec.Positive)
    (K : ℕ) (t : Fin k → ℝ) : ℂ :=
  combinationIntegral K (affineCoefficients forms N K t)

end
end ComplexShiftLimits
