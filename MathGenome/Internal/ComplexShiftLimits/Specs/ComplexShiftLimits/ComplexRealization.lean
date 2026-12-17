import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialLimit

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ComplexRealizationSpec

open ShiftSpec RadialSpec RadialLimitSpec PhaseModelSpec ComplexModelSpec

/-- Adjoin the prescribed modulus along the cutoffs of a fixed phase law,
retaining its actual residues and position. -/
def adjoinModulusStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (g : Phase) (N : ℕ → Positive) (μ : MarkedLaw Circle),
    AdmissibleRadial B a →
    Tendsto (fun j => radialCentre B a (N j : ℕ)) atTop (𝓝 ℓ) →
    IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N μ →
    ∃ f : Positive → ℂ, IsCompletelyMultiplicative f ∧ HasRadialData (fun n => ‖f n‖) B a ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) N (radialPhaseMarkedLaw B a ℓ μ)

/-- Every admissible nonzero model is realized by one function with the
prescribed moduli, jointly with the two sampling marks. -/
def realizationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ phase) →
    ∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsCompletelyMultiplicative f ∧ HasRadialData (fun n => ‖f n‖) B a ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) N
        (radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase))

/-- The zero model is realized by the identically zero function. -/
def zeroRealizationStatement : Prop :=
  IsFullShiftLimit (extend (fun _ : Positive => (0 : ℂ))) zeroComplexLaw

/-- A drift sequence can be adjusted within one bounded multiplicative window
to realize any phase at nonzero fixed frequency. -/
def rescaleFixedCentreStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (w : Phase) (t : ℝ),
    AdmissibleRadial B a → ResidueSpec.AdmissiblePhase w → t ≠ 0 →
    ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ → Positive) (ℓ : ℝ) (η : Circle),
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => radialCentre B a (N j : ℕ)) atTop (𝓝 ℓ) →
      ∃ M : ℕ → Positive, (∀ j, N j ≤ M j ∧ (M j : ℝ) ≤ A * (N j : ℝ)) ∧
        Tendsto (fun j => (M j : ℕ)) atTop atTop ∧
        Tendsto (fun j => complexCentrePair B a w t (M j)) atTop (𝓝 (ℓ, η))

def allPhasesAtDriftStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (w : Phase) (t : ℝ) (ℓ : ℝ),
    AdmissibleRadial B a → ResidueSpec.AdmissiblePhase w → t ≠ 0 →
    ℓ ∈ cutoffClusterSet (fun N => radialCentre B a (N : ℕ)) →
    ∀ η : Circle, (ℓ, η) ∈ cutoffClusterSet (complexCentrePair B a w t)

end ComplexShiftLimits.ComplexRealizationSpec
