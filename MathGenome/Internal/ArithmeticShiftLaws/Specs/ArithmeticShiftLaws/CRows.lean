import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDescent

open MeasureTheory ProbabilityTheory OrdinaryV89
open scoped ENNReal

namespace ArithmeticShiftLaws.CRowsSpecs

noncomputable section

universe u

open CRowDataSpecs
open CodingModelSpec (PrefixData PrefixModel Cutoff)
open CodingObservableSpec (Observable)
open CodingTransportSpec (aeClosure)

/-- The step times the indicator of divisibility at a translated position. -/
abbrev divisibilityWeightType := CodingRowsSpec.divisibilityWeightType.{u}
def divisibilityWeightValue : divisibilityWeightType := @CodingRowsSpec.divisibilityWeight

def rowMeanStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : PrefixData Ω) (c : Cutoff)
      (L s : ℕ) [NeZero L] [NeZero s],
    (∫ x, rowAverageValue ℝ L s (A.z x) (fun _ => 1) ∂A.M c) = 1

def rowIntersectionStatement : Prop :=
  ∀ (L s t : ℕ) [NeZero L] [NeZero s] [NeZero t],
    s.Coprime t → ∀ (z : ProfiniteInt) (F : Fin L → ℝ),
      rowAverageValue ℝ L (s * t) z F =
        rowAverageValue ℝ L s z (fun i => divisibilityWeightValue ℝ t z i.val * F i)

def rowIntersectionCountMeanStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : PrefixData Ω) (c : Cutoff)
      (L s t : ℕ) [NeZero L] [NeZero s] [NeZero t], s.Coprime t →
    (∫ x, ((rowIndicesValue L s (A.z x) ∩ rowIndicesValue L t (A.z x)).card : ℝ)
      ∂A.M c) = (L : ℝ) / ((s : ℝ) * t)

def primeWeightMeanStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeightValue ℝ F hF z ∂ResidueSpecs.haarValue) = 1

def primeWeightSecondMomentStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeightValue ℝ F hF z ^ 2 ∂ResidueSpecs.haarValue) ≤
      1 + ((F.sup (fun p => p.val) : ℕ) : ℝ) / F.card

def primeWeightsIndependentStatement : Prop :=
  ∀ {ι : Type} (F : ι → Finset Nat.Primes) (hF : ∀ i, (F i).Nonempty),
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    iIndepFun (fun i => primeWeightValue ℝ (F i) (hF i)) ResidueSpecs.haarValue

abbrev downstairsCutoffType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+},
    BCodingDataSpecs.blockValue A N → ℕ+ → ℕ+ → Cutoff

/-- The prefix of length `PT/s`. -/
def downstairsCutoffValue : downstairsCutoffType := @CodingDescentSpec.downstairsCutoff

abbrev descendType := CodingDescentSpec.descendType.{u}
/-- Move to the first position of the row and apply the dilation inverse. -/
def descendValue : descendType := @CodingDescentSpec.descend

abbrev backgroundType := type_of% @CodingDescentSpec.background
/-- The upstairs prior augmented by the phase of the row. -/
@[instance_reducible] def backgroundValue : backgroundType := @CodingDescentSpec.background

abbrev rowMessageType := CodingDescentSpec.rowMessageType.{u}
def rowMessageValue : rowMessageType := @CodingDescentSpec.rowMessage

abbrev rowWordType := CodingDescentSpec.rowWordType.{u}
def rowWordValue : rowWordType := @CodingDescentSpec.rowWord

def lawStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+),
    letI : NeZero s.val := ⟨s.ne_zero⟩
    ∀ j : Fin s.val,
      MeasurePreserving (descendValue A s)
        (cond (longLawValue D P) {x | phaseValue s.val (A.z x) = j})
        (A.M (downstairsCutoffValue D P s))

def unconditionalLawStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+),
    MeasurePreserving (descendValue A s) (longLawValue D P)
      (A.M (downstairsCutoffValue D P s))

def densityStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+), P.val ≤ s.val →
    A.M (downstairsCutoffValue D P s) =
      ENNReal.ofReal ((s.val : ℝ) / P.val) •
        (A.M D.T).restrict (A.toPrefixData.cutoffEvent (downstairsCutoffValue D P s)) ∧
    A.M (downstairsCutoffValue D P s) ≤ ENNReal.ofReal ((s.val : ℝ) / P.val) • A.M D.T

def prefixDominationStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (C₁ : ℝ),
    P.val ≤ s.val → (s.val : ℝ) ≤ C₁ * P.val →
    A.M (downstairsCutoffValue D P s) ≤ ENNReal.ofReal C₁ • A.M D.T

def informationStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+),
    aeClosure (longLawValue D P)
        ((A.toPrefixData.lowPrimeInformation (N.val : ℝ)).comap (descendValue A s)) ≤
      aeClosure (longLawValue D P) (backgroundValue A N s)

def coordinatesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (O : Observable A),
    P.val ≤ s.val → (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    letI : NeZero s.val := ⟨s.ne_zero⟩
    ∀ᵐ x ∂longLawValue D P,
      ∀ i ∈ rowIndicesValue (longLengthValue P.val N.val) s.val (A.z x),
        ∃ l : Fin N.val,
          i.val = (phaseValue s.val (A.z x)).val + s.val * l.val ∧
          longWordValue O P.val N.val x i =
            O.χ s * CodingObservableSpec.word O N.val (descendValue A s x) l ∧
          rowWordValue D O P s x i = O.χ s * D.B (descendValue A s x) l ∧
          BCodingDataSpecs.blockWeightValue D (A.z x + (i.val : ProfiniteInt)) =
            BCodingDataSpecs.blockWeightValue D (A.z (descendValue A s x) + (l.val : ProfiniteInt))

def readableStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (O : Observable A),
    P.val ≤ s.val →
    EventuallyMeasurable (CodingTransportSpec.withObservation (backgroundValue A N s)
      (rowMessageValue D s)) (ae (longLawValue D P)) (rowWordValue D O P s)

def entropyStatement : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (C₁ : ℝ),
    P.val ≤ s.val → (s.val : ℝ) ≤ C₁ * P.val →
    @ApEntropyDefsSpec.conditionalEntropyReal (Fin D.alphabetSize)
      (NullMeasurableSpace Ω (longLawValue D P)) _ (longLawValue D P).completion
      (@backgroundValue Ω mΩ A N s) (@rowMessageValue Ω mΩ A N D s) ≤
      C₁ * BCodingDataSpecs.blockMessageEntropyValue D

def errorStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (O : Observable A),
    P.val ≤ s.val → (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    letI : NeZero s.val := ⟨s.ne_zero⟩
    letI : NeZero (longLengthValue P.val N.val) := ⟨Nat.mul_ne_zero N.ne_zero P.ne_zero⟩
    (∫ x, rowAverageValue ℝ (longLengthValue P.val N.val) s.val (A.z x) (fun i =>
      BCodingDataSpecs.blockWeightValue D (A.z x + (i.val : ProfiniteInt)) *
        |longWordValue O P.val N.val x i - rowWordValue D O P s x i|) ∂longLawValue D P) ≤
      ((s.val : ℝ) / P.val) ^ 2 * BCodingDataSpecs.absoluteErrorValue D O

def errorComparisonStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : PrefixModel Ω} {N : ℕ+}
      (D : BCodingDataSpecs.blockValue A N) (P s : ℕ+) (O : Observable A) (C₁ : ℝ),
    (s.val : ℝ) ≤ C₁ * P.val →
    ((s.val : ℝ) / P.val) ^ 2 * BCodingDataSpecs.absoluteErrorValue D O ≤
      C₁ ^ 2 * BCodingDataSpecs.absoluteErrorValue D O

end

end ArithmeticShiftLaws.CRowsSpecs
