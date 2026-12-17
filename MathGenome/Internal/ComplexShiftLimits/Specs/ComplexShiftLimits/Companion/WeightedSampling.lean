import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Sampling

open Filter MeasureTheory
open scoped MeasureTheory

namespace ComplexShiftLimits.Companion.WeightedSamplingSpec
open OrdinaryV89

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingCodeSpec
open OrdinaryV89.CodingObservableSpec OrdinaryV89.CodingDescentSpec
open OrdinaryV89.CodingRowsSpec OrdinaryV89.CodingSampleSpec

noncomputable section
universe u

/-- The background contains the invariant field, the small-prime coordinates
and the phase of the row. The conditional law of the test phases is a product
of uniform laws. -/

def phasesStatement : Prop := OrdinaryV89.CodingSampleSpec.phaseStatement.{u}

/-- The conditional moments are required only where the slot denotes a
position inside the interval. -/
def RowWeightHypotheses {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes)
    (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ) : Prop :=
  (∀ i b, EventuallyMeasurable (background P N s)
    (ae (P.M (scaleCutoff p D.T))) (fun x => w i x b)) ∧
  ∀ᵐ x ∂sampleMeasure D p, ∀ i, offset P s i x < N.val * p.val →
    (∀ b, 0 ≤ w i x b) ∧ (∫ b, w i x b ∂hitLaw F) = 1 ∧
    (∫ b, (w i x b)^2 ∂hitLaw F) ≤ d

/-- Sampling on the original congruence row, with scale `s / (N * p)`.
The weight and decoder use the row slot `j / s` at a position `j`.
Unused slots can be supplied with weight one and decoder zero. The law used
for the weight moments is the conditional product law of the hits at one slot. -/
def samplingStatement : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+) (c : ℝ)
    (F : Finset Nat.Primes), Eligible N s F →
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p) →
    ∀ (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), RowWeightHypotheses D p s F d w →
    ∀ {k : ℕ} (C : X → Fin k), AEMeasurable C ν →
    ∀ (f : Fin N.val → Fin k → Ω → ℝ),
    (∀ i v, EventuallyMeasurable (background P N s) (ae (P.M (scaleCutoff p D.T))) (f i v)) →
    (∀ᵐ x ∂ν, ∀ i, offset P s i (y x) < N.val * p.val → |f i (C x) (y x)| ≤ 2) →
    ∀ (K' : ℝ),
    OrdinaryV89.ApEntropyDefsSpec.conditionalEntropyReal ν ((background P N s).comap y) C ≤ K' →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.ne_zero p.ne_zero⟩
    (∫ x, |rowAverage ℝ (N.val * p.val) s.val (P.z (y x)) (fun j =>
      if hj : j.val / s.val < N.val then
        let i : Fin N.val := ⟨j.val / s.val, hj⟩
        blockWeight D (P.z (y x) + (j.val : ProfiniteInt)) *
          (w i (y x) (hits P s F i (y x)) - 1) * f i (C x) (y x)
      else 0)| ∂ν) ≤ 32 * c * Real.sqrt (D.M * d * (K' + 1) / N.val)

/-- On any coupling sharing the row background, test the absolute difference
of the two decoded words. The hits are taken from the first sample. -/
def pairedSamplingStatement : Prop :=
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (O : Observable P)
    (p s : ℕ+) (c : ℝ) (F : Finset Nat.Primes), Eligible N s F →
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y₁ y₂ : X → Ω),
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y₁ ν (sampleMeasure D p) →
    @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y₂ ν (sampleMeasure D p) →
    (∀ A : Set Ω, MeasurableSet[background P N s] A → (y₁ ⁻¹' A) =ᵐ[ν] (y₂ ⁻¹' A)) →
    ∀ (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), RowWeightHypotheses D p s F d w →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.ne_zero p.ne_zero⟩
    (∫ x, |rowAverage ℝ (N.val * p.val) s.val (P.z (y₁ x)) (fun j =>
      if hj : j.val / s.val < N.val then
        let i : Fin N.val := ⟨j.val / s.val, hj⟩
        blockWeight D (P.z (y₁ x) + (j.val : ProfiniteInt)) *
          (w i (y₁ x) (hits P s F i (y₁ x)) - 1) *
          |rowWord D O p s (y₁ x) j - rowWord D O p s (y₂ x) j|
      else 0)| ∂ν) ≤ 32 * c * Real.sqrt (D.M * d * (2 * c * messageEntropy D + 1) / N.val)

end
end ComplexShiftLimits.Companion.WeightedSamplingSpec
