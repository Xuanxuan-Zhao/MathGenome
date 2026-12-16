import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCrt
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFourier
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryPrimeEstimates

open scoped BigOperators

namespace ShiftLimits.Analytic.PrimeBasicSpec

open OrdinaryV89

universe u

abbrev characterBasisStatement : Prop := ApFourierSpec.jointEigenbasisStatement.{u}
abbrev cyclicCharactersStatement : Prop := ApFourierSpec.cyclicPhaseStatement
abbrev unitCharactersStatement : Prop :=
  ApFourierSpec.dirichletOfUnitStatement ∧ ApFourierSpec.dirichletOffUnitsStatement

abbrev coprimeCoordinatesStatement : Prop := ApCrtSpec.CoprimeCoordinates.{u}
abbrev primePowerFactorsStatement : Prop := ApConductorSpec.PrimePowerFactors
abbrev conductorFromLocalExponentsStatement : Prop := ApConductorSpec.ConductorFromLocalExponents
abbrev primitiveInducingStatement : Prop := ApConductorSpec.PrimitiveInducing
abbrev levelOneStatement : Prop := ApConductorSpec.LevelOne
abbrev totientStatement : Prop := ApConductorSpec.Totient

def widthConstantsStatement : Prop :=
  OrdinaryV89.rho0 = (10 : ℝ) ^ (-8 : ℤ) ∧
    OrdinaryV89.thetaCircle = 4 * OrdinaryV89.rho0

abbrev ordinaryPrimeEstimatesStatement : Prop :=
  OrdinaryPrimeEstimatesSpec.ordinaryPrimeEstimatesStatement

abbrev piBoundStatement : Prop := PrimeCountsSpec.piBoundStatement
abbrev higherPrimePowersStatement : Prop := PrimeCountsSpec.higherPrimePowersStatement
abbrev weightedMertensStatement : Prop := PrimeCountsSpec.weightedMertensStatement
abbrev reciprocalPrimeIntervalStatement : Prop := PrimeCountsSpec.reciprocalPrimeIntervalStatement
abbrev dyadicPrimesAllEndpointsStatement : Prop := PrimeCountsSpec.dyadicPrimesAllEndpointsStatement
abbrev dyadicPrimesHalfOpenStatement : Prop := PrimeCountsSpec.dyadicPrimesHalfOpenStatement
abbrev primeTailStatement : Prop := PrimeCountsSpec.primeTailStatement
abbrev weightedMangoldtStatement : Prop := PrimeCountsSpec.weightedMangoldtStatement

/-- The Mangoldt weight of all positive integers satisfying the closed
logarithmic distance constraint. The cutoff follows from its upper inequality. -/
def logarithmicRowStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T y : ℝ, 1 ≤ T → 0 < y →
    (T < 8 ∨ T ^ (2 / OrdinaryV89.rho0) ≤ y) →
    (∑ n ∈ (Finset.Ioc 0 ⌊y * Real.exp (2 / T)⌋₊).filter
      (fun n : ℕ => |Real.log ((n : ℝ) / y)| ≤ 2 / T),
        ArithmeticFunction.vonMangoldt n) ≤ C * (y / T)

/-- With the long-mean choice of scale, the smooth cutoff reaches the minimum
center size required for the large-scale logarithmic rows. -/
def longMeanCutoffStatement : Prop :=
  ∀ L w : ℝ, 1 ≤ L →
    (L ^ (3 : ℕ)) ^ (2 / OrdinaryV89.rho0) ≤ max w (L ^ (6 / OrdinaryV89.rho0))

end ShiftLimits.Analytic.PrimeBasicSpec
