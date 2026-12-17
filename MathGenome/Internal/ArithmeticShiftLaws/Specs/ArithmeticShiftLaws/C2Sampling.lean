import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedSampling
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped MeasureTheory
open CodingModelSpec CodingDescentSpec CodingSampleSpec
open CodingInvariantSpec (ConstantConditionalLaw)
open CodingTransportSpec (withObservation)
open ComplexShiftLimits.Companion.WeightedSamplingSpec (RowWeightHypotheses)

namespace ArithmeticShiftLaws.C2SamplingSpecs

noncomputable section

def primeWeightMeanStatement : Prop := CodingRowLawsSpec.primeWeightMeanStatement
def primeWeightSecondMomentStatement : Prop := CodingRowLawsSpec.primeWeightSecondMomentStatement
def primeWeightsIndependentStatement : Prop := CodingRowLawsSpec.primeWeightsIndependentStatement

/-- The test phases retain their product uniform law given the row background. -/
def phasesStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
    (B : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (F : Finset Nat.Primes),
    (∀ q ∈ F, (2 * N.val) ^ 3 < q.val ∧ q.val.Coprime s.val) →
    ConstantConditionalLaw (CRowDataSpecs.longLawValue B P) (background A N s)
      (fun x (q : F) =>
        letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
        Neg.neg (ResidueSpecs.residueValue q.val.val (A.z x)))
      (Measure.pi fun q : F => uniformOn (Set.univ : Set (ZMod q.val.val)))

/-- The divisibility bits at a given row slot have the one-position product law
conditionally on the row background. -/
def slotHitLawStatement : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {A : PrefixModel Ω} {N : ℕ+} (B : BCodingDataSpecs.blockValue A N)
    (P s : ℕ+) (F : Finset Nat.Primes), Eligible N s F →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (CRowDataSpecs.longLawValue B P))))
      y ν (sampleMeasure B P) →
    ∀ i : Fin N.val, Measurable (hits A s F i ∘ y) ∧
      @ApDisintegration.Specs.Disintegrates X Ω (F → Bool) mX (background A N s) _ ν y
        (hits A s F i ∘ y) (@Kernel.const Ω _ (background A N s) _ (hitLaw F))

def positionHits (F : Finset Nat.Primes) (z : ProfiniteInt) (j : ℕ) : F → Bool := fun q =>
  letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
  @decide _ (Classical.propDecidable
    (ResidueSpecs.dividesValue q.val.val (z + (j : ProfiniteInt))))

/-- The letter slot is the quotient of the interval position by the row step.
The sum is over the divisibility row, including when the row is empty. -/
def samplingStatement : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {A : PrefixModel Ω} {N : ℕ+} (B : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (C₁ : ℝ)
    (F : Finset Nat.Primes), Eligible N s F →
    P.val ≤ s.val → (s.val : ℝ) ≤ C₁ * P.val →
    (∀ q ∈ B.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (CRowDataSpecs.longLawValue B P))))
      y ν (sampleMeasure B P) →
    ∀ (D : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), RowWeightHypotheses B P s F D w →
    ∀ {k : ℕ} (C : X → Fin k), AEMeasurable C ν →
    ∀ (f : Fin N.val → X → ℝ),
    (∀ i, EventuallyMeasurable (withObservation ((background A N s).comap y) C) (ae ν) (f i)) →
    (∀ᵐ x ∂ν, ∀ i, offset A s i (y x) < N.val * P.val → |f i x| ≤ 2) →
    ∀ (K' : ℝ),
    ApEntropyDefsSpec.conditionalEntropyReal ν ((background A N s).comap y) C ≤ K' →
    letI : NeZero s.val := ⟨s.ne_zero⟩
    letI : NeZero (CRowDataSpecs.longLengthValue P.val N.val) := ⟨Nat.mul_ne_zero N.ne_zero P.ne_zero⟩
    (∫ x, |CRowDataSpecs.rowAverageValue ℝ (CRowDataSpecs.longLengthValue P.val N.val) s.val
      (A.z (y x)) (fun j =>
        if hj : j.val / s.val < N.val then
          let i : Fin N.val := ⟨j.val / s.val, hj⟩
          BCodingDataSpecs.blockWeightValue B (A.z (y x) + (j.val : ProfiniteInt)) *
            (w i (y x) (positionHits F (A.z (y x)) j.val) - 1) * f i x
        else 0)| ∂ν) ≤ 32 * C₁ * Real.sqrt (B.M * D * (K' + 1) / N.val)

/-- On any coupling sharing the background and with the prescribed marginals,
use the first sample's hits and the absolute difference of decoded letters. -/
def pairedSamplingStatement : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {A : PrefixModel Ω} {N : ℕ+} (B : BCodingDataSpecs.blockValue A N)
    (O : BPrefixModelSpecs.observableValue A) (P s : ℕ+) (C₁ : ℝ)
    (F : Finset Nat.Primes), Eligible N s F →
    P.val ≤ s.val → (s.val : ℝ) ≤ C₁ * P.val →
    (∀ q ∈ B.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y₁ y₂ : X → Ω),
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (CRowDataSpecs.longLawValue B P))))
      y₁ ν (sampleMeasure B P) →
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (CRowDataSpecs.longLawValue B P))))
      y₂ ν (sampleMeasure B P) →
    (∀ E : Set Ω, MeasurableSet[background A N s] E → (y₁ ⁻¹' E) =ᵐ[ν] (y₂ ⁻¹' E)) →
    ∀ (D : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), RowWeightHypotheses B P s F D w →
    letI : NeZero s.val := ⟨s.ne_zero⟩
    letI : NeZero (CRowDataSpecs.longLengthValue P.val N.val) := ⟨Nat.mul_ne_zero N.ne_zero P.ne_zero⟩
    (∫ x, |CRowDataSpecs.rowAverageValue ℝ (CRowDataSpecs.longLengthValue P.val N.val) s.val
      (A.z (y₁ x)) (fun j =>
        if hj : j.val / s.val < N.val then
          let i : Fin N.val := ⟨j.val / s.val, hj⟩
          BCodingDataSpecs.blockWeightValue B (A.z (y₁ x) + (j.val : ProfiniteInt)) *
            (w i (y₁ x) (positionHits F (A.z (y₁ x)) j.val) - 1) *
            |rowWord B O P s (y₁ x) j - rowWord B O P s (y₂ x) j|
        else 0)| ∂ν) ≤
      32 * C₁ * Real.sqrt (B.M * D * (2 * C₁ * BCodingDataSpecs.blockMessageEntropyValue B + 1) / N.val)

end
end ArithmeticShiftLaws.C2SamplingSpecs
