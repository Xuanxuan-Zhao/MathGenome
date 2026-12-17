import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialLimit

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.GeneralModulusSpec

open ShiftSpec ResidueSpec RadialSpec PowerCorrectionSpec CorrectionLimitSpec

noncomputable section
open Classical

abbrev Alphabet := ℂ × ℝ × ℝ

/-- Construct the multiplicative function from its prescribed prime-power correction,
real logarithms (zero on bad primes), and completely multiplicative phase. -/
def fromCorrection (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase) :
    Positive → ℂ :=
  extendPrimePowers (fun p ν => J p ν * radialPhasePower a g p ν)

/-- For a fixed function the phase agrees with the unit part at good primes.
At bad primes it can be chosen freely. -/
def PhaseAgrees (f : Positive → ℂ) (g : Phase) : Prop :=
  ∀ p : Nat.Primes, p ∉ badPrimes f → g p.val = canonicalPrimePhase f ⟨p.val, p.property.pos⟩

def correctionForPhase (f : Positive → ℂ) (g : Phase) : PrimePowerTable :=
  fun p ν => f (⟨p.val, p.property.pos⟩ ^ ν) / radialPhasePower (canonicalLogWeight f) g p ν

def admissibleModulus (f : Positive → ℂ) : Prop :=
  AdmissibleRadial (badPrimes f) (fun p => Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖)

def integerObservation (f : Positive → ℂ) (J : PrimePowerTable) (a : Nat.Primes → ℝ)
    (N : Positive) (n : ℕ) : Path Alphabet := fun h =>
  (shiftedCorrection J h n,
   extend (fun m => Real.exp (-correctionCentre a N) * ‖f m‖) ((n : ℤ) + h),
   if extend f ((n : ℤ) + h) = 0 then 0 else 1)

def residueObservation (J : PrimePowerTable) (a : Nat.Primes → ℝ)
    (z : ProfiniteInt) : Path Alphabet := fun h =>
  let j := residueCorrection J (translate h z)
  (j, ‖j‖ * unmaskedRadius ∅ (allPrimeLogWeights a) (translate h z), if j = 0 then 0 else 1)

def adjoinConstructedStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (B : Set Nat.Primes) (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase),
    IsPowerCorrection B J → (∀ p ∈ B, a p = 0) →
    AdmissibleRadial B (fun p => a p.val) →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), integerObservation (fromCorrection J a g) J a (N j) n)))
      atTop (𝓝 (μ.map fun y => (y, residueObservation J a y.2)))

def adjoinStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (f : Positive → ℂ) (g : Phase),
    f 1 = 1 → IsMultiplicative f → admissibleModulus f → PhaseAgrees f g →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)),
        integerObservation f (correctionForPhase f g) (canonicalLogWeight f) (N j) n)))
      atTop (𝓝 (μ.map fun y =>
        (y, residueObservation (correctionForPhase f g) (canonicalLogWeight f) y.2)))

def identifyStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A)
    (ν : ProbabilityMeasure ((A × ProfiniteInt) × Path Alphabet))
    (f : Positive → ℂ) (g : Phase),
    f 1 = 1 → IsMultiplicative f → admissibleModulus f → PhaseAgrees f g →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)),
        integerObservation f (correctionForPhase f g) (canonicalLogWeight f) (N j) n)))
      atTop (𝓝 ν) →
    ν = (ν.map Prod.fst).map (fun y =>
      (y, residueObservation (correctionForPhase f g) (canonicalLogWeight f) y.2))

def fullLimitStatement : Prop :=
  ∀ (f : Positive → ℂ) (g : Phase),
    f 1 = 1 → IsMultiplicative f → admissibleModulus f → PhaseAgrees f g →
    Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt),
        integerObservation f (correctionForPhase f g) (canonicalLogWeight f) N n)))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
        fun z => (z, residueObservation (correctionForPhase f g) (canonicalLogWeight f) z)))

def canonicalLimitStatement : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsMultiplicative f → admissibleModulus f →
    Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt), integerObservation f (canonicalCorrection f) (canonicalLogWeight f) N n)))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
        fun z => (z, residueObservation (canonicalCorrection f) (canonicalLogWeight f) z)))

/-- Changing the phase extension leaves the modulus and live indicator fixed.
The correction itself retains the chosen phase. -/
def phaseIndependenceStatement : Prop :=
  ∀ (f : Positive → ℂ) (g₁ g₂ : Phase) (N : Positive) (n : ℕ),
    f 1 = 1 → admissibleModulus f → PhaseAgrees f g₁ → PhaseAgrees f g₂ →
    (∀ h, (integerObservation f (correctionForPhase f g₁) (canonicalLogWeight f) N n h).2 =
      (integerObservation f (correctionForPhase f g₂) (canonicalLogWeight f) N n h).2) ∧
    (∀ᵐ z ∂residueHaar, ∀ h, (residueObservation (correctionForPhase f g₁) (canonicalLogWeight f) z h).2 =
      (residueObservation (correctionForPhase f g₂) (canonicalLogWeight f) z h).2)

end
end ComplexShiftLimits.GeneralModulusSpec
