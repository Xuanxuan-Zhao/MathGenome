import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ComplexClassificationSpec

open ShiftSpec RadialSpec RadialLimitSpec PhaseModelSpec ComplexModelSpec ComplexNecessitySpec

/-- Theorem C, necessity for the original function and the original cutoffs. -/
def complexClassificationNecessityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ zeroComplexLaw →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    AdmissibleRadial B a ∧
      (X : Measure (Path ℂ)).real {x | x 0 ≠ 0} = radialDensity B ∧
      0 < radialDensity B ∧
      ∃ (ℓ : ℝ) (phase : PhaseModelData),
        Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) ∧
        complexPhaseParameters B a ℓ phase ∧
        X = complexModelLaw (.nonzero B a ℓ phase)

/-- Every admissible nonzero model has the stated probability of a live site. -/
def complexModelLiveProbabilityStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ phase) →
    ((complexModelLaw (.nonzero B a ℓ phase) : ProcessLaw ℂ) : Measure (Path ℂ)).real
      {x | x 0 ≠ 0} = radialDensity B ∧ 0 < radialDensity B

/-- Theorem C, realization with exactly the prescribed prime moduli and zeros. -/
def complexClassificationRealizationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ phase) →
    ∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsCompletelyMultiplicative f ∧ HasRadialData (fun n => ‖f n‖) B a ∧
      IsOrdinaryShiftLimitAlong f N (complexModelLaw (.nonzero B a ℓ phase))

/-- Theorem C, the exact class of ordinary shift laws of fixed completely
multiplicative complex functions. The admissible model list includes zero. -/
def complexClassificationStatement : Prop :=
  ∀ X : ProcessLaw ℂ,
    (∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsCompletelyMultiplicative f ∧ IsOrdinaryShiftLimitAlong f N X) ↔
    ∃ model : ComplexModelData, IsAdmissibleComplexModel model ∧ X = complexModelLaw model

end ComplexShiftLimits.ComplexClassificationSpec
