import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Collapse
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadPhase

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ReadComplexSpec

open ShiftSpec RadialSpec ComplexModelSpec ComplexNecessitySpec ReadPhaseSpec
open DecisionDataSpec CollapseSpec

noncomputable section

/-- The phases are fixed at nonzero primes and free at the erased primes. -/
def IsSupportPhaseExtension (f : Positive → ℂ) (g : Phase) : Prop :=
  ∀ p : Nat.Primes, f ⟨p.val, p.property.pos⟩ ≠ 0 →
    (g p.val : ℂ) = f ⟨p.val, p.property.pos⟩ / (‖f ⟨p.val, p.property.pos⟩‖ : ℂ)

/-- Apply the limiting radius using the residue carried by the phase sample. -/
def observedPhaseLaw (f : Positive → ℂ) (ℓ : ℝ) (μ : ResiduePhaseLaw) :
    ProcessLaw ℂ :=
  μ.map fun x => complexWord (badPrimeSet f) (goodPrimeLogs f) ℓ x.1 x.2

def IsComplexPrediction (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive)
    (ℓ : ℝ) (X : ProcessLaw ℂ) : Prop :=
  IsSimultaneousPowerDecision g N ∧
    ∃ μ, IsReadPhasePrediction g N μ ∧ X = observedPhaseLaw f ℓ μ

def canonicalSupportPhaseStatement : Prop :=
  ∀ f, IsSupportPhaseExtension f (supportPhase f)

def readComplexPredictionStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive) (ℓ : ℝ) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsSupportPhaseExtension f g →
    AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f) →
    Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N j)) atTop (𝓝 ℓ) →
    IsComplexPrediction f g N ℓ X →
    IsOrdinaryShiftLimitAlong f N X ∧ X ≠ zeroComplexLaw

/-- Every nonzero subsequential limit is read on a prime-data extraction, and
every such readout with finite drift gives a nonzero subsequential limit. -/
def prescribedComplexLimitsStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive),
    IsCompletelyMultiplicative f → IsSupportPhaseExtension f g →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ X : ProcessLaw ℂ,
      (X ≠ zeroComplexLaw ∧ ∃ s : ℕ → ℕ,
        StrictMono s ∧ IsOrdinaryShiftLimitAlong f (N ∘ s) X) ↔
      (AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f) ∧
        ∃ (s : ℕ → ℕ) (ℓ : ℝ), StrictMono s ∧
          Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N (s j)))
            atTop (𝓝 ℓ) ∧
          IsComplexPrediction f g (N ∘ s) ℓ X)

/-- The full prescribed sequence converges to a nonzero law precisely when
the radial tests hold and every prime-data extraction predicts that law. -/
def readComplexStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive),
    IsCompletelyMultiplicative f → IsSupportPhaseExtension f g →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ X : ProcessLaw ℂ,
      (IsOrdinaryShiftLimitAlong f N X ∧ X ≠ zeroComplexLaw) ↔
      (AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f) ∧
        ∃ ℓ : ℝ, Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N j))
          atTop (𝓝 ℓ) ∧
          ∀ (s : ℕ → ℕ) (Y : ProcessLaw ℂ), StrictMono s →
            IsComplexPrediction f g (N ∘ s) ℓ Y → Y = X)

def zeroReadout (f : Positive → ℂ) (W : ℝ → ℝ) (N : Positive) : ℂ :=
  geometricTransform f W N 0 / 2 + (1 / (Real.pi : ℂ)) *
    ((∫ s : ℝ in Set.Ioi (0 : ℝ),
      Real.exp (-s) * (geometricTransform f W N s).im / s : ℝ) : ℂ)

def readComplexZeroStatement : Prop :=
  ∀ (f : Positive → ℂ) (W : ℝ → ℝ) (N : ℕ → Positive),
    IsCompletelyMultiplicative f → CollapseTransformSpec.IsCollapseWeight W →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (IsOrdinaryShiftLimitAlong f N zeroComplexLaw ↔
      f = (fun _ => 0) ∨ (f 1 = 1 ∧ Tendsto (fun j => zeroReadout f W (N j)) atTop (𝓝 0)))

end
end ComplexShiftLimits.ReadComplexSpec
