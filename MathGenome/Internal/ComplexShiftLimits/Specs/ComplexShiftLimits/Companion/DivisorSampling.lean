import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorGates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConditionalHits
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineThinning
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Thinning

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.DivisorSamplingSpec

open AffineCentreSpec AffineGroupsSpec AffineConditionalHitsSpec

universe u

/-- The groups are chosen before sampling and may correspond to repeated readings. -/
def balancedPartitions : Prop := ShiftLimits.Coding.ThinningSpec.balancedPartitionsStatement

/-- A successful division gate supplies the original factors and the extra factors. -/
def extraFactors : Prop := ShiftLimits.Coding.ThinningSpec.extraFactorsStatement

/-- After multiplication by the divisor, a successful division gate implies the
ordinary gate at the undilated point. -/
def pullGate : Prop := ShiftLimits.Coding.ThinningSpec.pullGateStatement

/-- Given the window valuations, the first and distinct-pair moments converge
uniformly over positive-mass fibers with eligible divisors. The mean square is
bounded by the reciprocal eligible count plus a uniform vanishing error. -/
def conditionalEstimates : Prop :=
  ∀ (lambda : ℝ) (r : ℕ), 10 < lambda → 0 < r →
    ∀ (readings : Fin r → Reading)
      (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda Y) r (extraCount lambda)),
    (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
      (𝓝 (beta lambda r))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop,
      let P := primeWindow lambda Y
      let K := productLength Y
      let b := cutoffCount lambda
      let c := gateConstant lambda r
      ∀ (T₀ : ℝ) (z : ProfiniteInt),
        let E := divisorSet P K T₀
        let N := eligibleCount E P b z
        0 < ProfiniteInt.haar (valuationFiber P z) → 0 < N →
        (∀ e ∈ eligibleDivisors E P b z,
          |conditionalMean P z (divisionGate (partitions Y) readings e) - c| < ε ∧
          ∀ e' ∈ eligibleDivisors E P b z, e ≠ e' →
            |conditionalMean P z (fun t => divisionGate (partitions Y) readings e t *
              divisionGate (partitions Y) readings e' t) - c ^ 2| < ε) ∧
        conditionalMean P z (fun t => (gateAverage (partitions Y) readings E b t - c) ^ 2) ≤
          1 / (N : ℝ) + ε

/-- Equation (badgate), with the vanishing error uniform in the interval for a
fixed reciprocal-mass lower-bound constant. -/
def badCentres : Prop := ShiftLimits.Coding.ThinningSpec.badCentresStatement

/-- Lemma C19.3 in the regime of sufficiently large fixed `lambda`, pairing the
Haar bound with the fixed-observable limits at cutoff one. -/
def samplingLaws : Prop := AffineThinningSpec.samplingLawsStatement.{u}

/-- Equation (mixgate) on the whole prefix sample space, at cutoff one. -/
def fixedObservable : Prop := ShiftLimits.Coding.ThinningSpec.fixedObservableStatement.{u}

/-- The error for the moving test given by the gate itself tends to `c * (1 - c)`. -/
def varyingGate : Prop := ShiftLimits.Coding.ThinningSpec.varyingGateStatement.{u}

end ComplexShiftLimits.Companion.DivisorSamplingSpec
