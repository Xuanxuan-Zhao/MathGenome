import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CorrectionLimit

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.PhaseCorrectionsSpec

open CoreSpec ResidueSpecs ShiftLawSpec
open ComplexShiftLimits.PowerCorrectionSpec
open ComplexShiftLimits.CorrectionLimitSpec

noncomputable section
open Classical

set_option synthInstance.maxSize 512

/-- The complete phase with the same values on primes. -/
abbrev completePart (v : Phase) : Phase := fun n => ShiftLimits.Phase.ofPrimeValues v n

/-- Local factors of the quotient by the complete phase. -/
def correctionTable (v : Phase) : PrimePowerTable :=
  fun p k => ((v (p.val ^ k) / v p.val ^ k : Circle) : ℂ)

/-- The ratio needed to divide an argument by a fixed positive integer. -/
def divisorRatio (v : Phase) (d n : ℕ) : Circle :=
  ∏ p ∈ d.primeFactors,
    v (p ^ (n.factorization p - d.factorization p)) / v (p ^ n.factorization p)

/-- The gated ratio as a function of the residue variable. -/
def residueDivisorRatio (V : Nat.Primes → ℕ → Circle) (d : ℕ+)
    (z : profiniteIntValue) : ℂ :=
  if dividesValue d.val z then
    ∏ p : d.val.primeFactors,
      let k := valuationValue (OrdinaryV89.ProfiniteInt.primeIndex p) z
      ((V (OrdinaryV89.ProfiniteInt.primeIndex p) (k - d.val.factorization p.val) /
        V (OrdinaryV89.ProfiniteInt.primeIndex p) k : Circle) : ℂ)
  else 0

def completePart_specStatement : Prop :=
  ∀ v : Phase, IsMultiplicative v →
    IsCompletelyMultiplicative (completePart v) ∧
    (∀ p : ℕ, p.Prime → completePart v p = v p) ∧
    IsPowerCorrection ∅ (correctionTable v) ∧
    ∀ n : ℕ+, (v n : ℂ) =
      (completePart v n : ℂ) * extendPrimePowers (correctionTable v) n

def divisorRatio_specStatement : Prop :=
  ∀ v : Phase, IsMultiplicative v → ∀ (d : ℕ+) (n : ℕ), 0 < n →
    (d.val ∣ n → v (n / d.val) = v n * divisorRatio v d.val n) ∧
    divisibilityLift d (fun m => (v m : ℂ)) n =
      if d.val ∣ n then ((v n * divisorRatio v d.val n : Circle) : ℂ) else 0

def correctionApproximationStatement : Prop :=
  ∀ (v : Phase), IsMultiplicative v →
    ∀ (y J : ℕ) (h : ℤ) (N : ℕ+),
      (uniformPrefix N N.pos : Measure ℕ).real
        {n | shiftedCorrection (correctionTable v) h n ≠
          cappedCorrection (correctionTable v) y J (translateValue h (n : profiniteIntValue))}
      ≤ correctionTail ∅ y + capError y J + (h.natAbs : ℝ) / (N : ℝ)

def haarCorrectionApproximationStatement : Prop :=
  ∀ (T : PrimePowerTable), IsPowerCorrection ∅ T →
    Measurable (residueCorrection T) ∧
    ∀ (y J : ℕ) (h : ℤ),
      haarValue.real {z | residueCorrection T (translateValue h z) ≠
        cappedCorrection T y J (translateValue h z)} ≤ correctionTail ∅ y + capError y J

/-- Simultaneously retain all local values and all bounded scalar coefficients. -/
def extractTablesStatement : Prop :=
  ∀ {ι κ : Type} [Countable ι] [Countable κ]
    (v : ℕ → ι → Phase) (c : ℕ → κ → ℂ),
    (∀ b, ∃ C : ℝ, ∀ j, ‖c j b‖ ≤ C) →
    ∃ (φ : ℕ → ℕ) (V : ι → Nat.Primes → ℕ → Circle) (C : κ → ℂ),
      StrictMono φ ∧
      (∀ i p k, Tendsto (fun j => v (φ j) i (p.val ^ k)) atTop (𝓝 (V i p k))) ∧
      (∀ b, Tendsto (fun j => c (φ j) b) atTop (𝓝 (C b)))

/-- The local quotient formed from the limiting table of prime-power values. -/
def limitingCorrection (V : Nat.Primes → ℕ → Circle) : PrimePowerTable :=
  fun p k => ((V p k / V p 1 ^ k : Circle) : ℂ)

abbrev PhaseReadings (ι : Type) :=
  (ι → ℤ → Circle) × (ι → ℤ → Circle) × (ι → ℕ+ → ℤ → ℂ)

instance {ι : Type} [Countable ι] : BorelSpace (PhaseReadings ι) :=
  inferInstanceAs (BorelSpace
    ((ι → ℤ → Circle) × (ι → ℤ → Circle) × (ι → ℕ+ → ℤ → ℂ)))

/-- Simultaneously observe the split phases, original phases and fixed lifts. -/
def phaseReadings {ι : Type} (v : ι → Phase) (n : ℕ) : PhaseReadings ι :=
  ((fun i h => signedExtension 1 (completePart (v i)) ((n : ℤ) + h)),
   (fun i h => signedExtension 1 (v i) ((n : ℤ) + h)),
   (fun i d h => signedExtension 0
     (divisibilityLift d (fun m => (v i m : ℂ))) ((n : ℤ) + h)))

/-- A subsequence that preserves the prescribed marked marginal and retains the
local tables, phase readings, and all constant coefficient paths. -/
def commonExtractionStatement : Prop :=
  ∀ {A ι κ : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [Countable ι] [Countable κ] (N : ℕ → ℕ+) (a : ℕ → ℕ → A)
    (v : ℕ → ι → Phase) (c : ℕ → κ → ℂ)
    (ν : ProbabilityMeasure (A × profiniteIntValue)),
    (∀ b, ∃ C : ℝ, ∀ j, ‖c j b‖ ≤ C) →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (a j n, (n : profiniteIntValue)))) atTop (𝓝 ν) →
    ∃ (φ : ℕ → ℕ) (V : ι → Nat.Primes → ℕ → Circle) (C : κ → ℂ)
      (μ : ProbabilityMeasure (((A × profiniteIntValue) × PhaseReadings ι) × (κ → ℂ))),
      StrictMono φ ∧
      (∀ i p k, Tendsto (fun j => v (φ j) i (p.val ^ k)) atTop (𝓝 (V i p k))) ∧
      (∀ b, Tendsto (fun j => c (φ j) b) atTop (𝓝 (C b))) ∧
      Tendsto (fun j => (uniformPrefix (N (φ j)) (N (φ j)).pos).map (fun n : ℕ =>
        (((a (φ j) n, (n : profiniteIntValue)), phaseReadings (v (φ j)) n), c (φ j))))
        atTop (𝓝 μ) ∧
      μ.map (fun x => x.1.1) = ν ∧
      (∀ᵐ x ∂(μ : Measure (((A × profiniteIntValue) × PhaseReadings ι) × (κ → ℂ))),
        x.2 = C)

/-- Every retained joint limit has the asserted sitewise reconstruction, with
arbitrary other jointly observed data in A (including position, fixed gates and coefficients). -/
def jointReconstructionStatement : Prop :=
  ∀ {A ι : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [Countable ι] (N : ℕ → ℕ+) (a : ℕ → ℕ → A) (v : ℕ → ι → Phase)
    (V : ι → Nat.Primes → ℕ → Circle) (μ : ProbabilityMeasure
      ((A × profiniteIntValue) × PhaseReadings ι)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ j i, IsMultiplicative (v j i)) →
    (∀ i p k, Tendsto (fun j => v j i (p.val ^ k)) atTop (𝓝 (V i p k))) →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (fun n : ℕ =>
      ((a j n, (n : profiniteIntValue)), phaseReadings (v j) n)))
      atTop (𝓝 μ) →
    (∀ i, Measurable (residueCorrection (limitingCorrection (V i)))) ∧
    (∀ i d, Measurable (residueDivisorRatio (V i) d)) ∧
    ∀ᵐ x ∂(μ : Measure ((A × profiniteIntValue) × PhaseReadings ι)),
      (∀ i h, (x.2.2.1 i h : ℂ) = (x.2.1 i h : ℂ) *
        residueCorrection (limitingCorrection (V i)) (translateValue h x.1.2)) ∧
      (∀ i d h, x.2.2.2 i d h = (x.2.2.1 i h : ℂ) *
        residueDivisorRatio (V i) d (translateValue h x.1.2))

end
end ArithmeticShiftLaws.PhaseCorrectionsSpec
