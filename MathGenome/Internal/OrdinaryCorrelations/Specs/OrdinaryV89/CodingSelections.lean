import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHits
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingSelectionsSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingHitsSpec

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω]

/-- The independent draws in the units where the initial prefix is one. -/
def sampleLaw (P : PrefixModel Ω) (H : ℕ) (C₀ D₀ : ℝ) :
    Measure (Ω × ℕ × Marks H C₀ × ℝ) :=
  (P.M ⟨1, zero_lt_one⟩).prod ((auxiliaryLaw H).prod ((marksLaw H C₀ D₀).prod offsetLaw))

def upperSample (P : PrefixModel Ω) (b d : ℕ+) (x : Ω) : Ω :=
  P.D (b * d) x

/-- The row at which the hit weights are evaluated. -/
def offsets (n : ℕ) : Finset ℤ := Finset.Ico 0 (n : ℤ)

/-- Translate the same valuation weight by the downstairs offset. -/
def lowerWeight {primes : Finset Nat.Primes} (P : PrefixModel Ω)
    (π : CodingWeightSpec.DivisorLaw) (c : CodingWeightSpec.Cutoff primes)
    {n : ℕ} (i : Fin n) (x : Ω) : ℝ :=
  CodingWeightSpec.weight π c (P.z x + (i.val : ProfiniteInt))

/-- The drop for the target at offset `i*b*d` on the common chain upstairs.
A step is indexed by its distinct score level. -/
def targetDrop {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) : ℝ :=
  riskDrop O H C₀ w ((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)) y ξ s

/-- The group at level `s` contains a positively marked prime hitting target `i`. -/
def HitsGroup (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) : Prop :=
  (groupPrimes P H C₀ w y ξ s ∩ hitPrimes H C₀ b.val d.val (P.z y) (i.val : ℤ)).Nonempty

def hitIndicator (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) : ℝ := by
  classical
  exact if HitsGroup P H C₀ w b d i y ξ s then 1 else 0

/-- The retained target is the least index among those hit at the step. -/
def Retained (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) : Prop :=
  HitsGroup P H C₀ w b d i y ξ s ∧
    ∀ j : Fin n, j < i → ¬ HitsGroup P H C₀ w b d j y ξ s

def retainedIndicator (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ s : ℝ) : ℝ := by
  classical
  exact if Retained P H C₀ w b d i y ξ s then 1 else 0

/-- The sum of the drops charged at target `i`. -/
def targetEnergy {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (b d : ℕ+) {n : ℕ} (i : Fin n) (y : Ω) (ξ : ℝ) : ℝ :=
  ∑ s ∈ scoreLevels P H C₀ w y ξ,
    targetDrop O H C₀ w b d i y ξ s * hitIndicator P H C₀ w b d i y ξ s

/-- The origin sum in terms of the upper sample, for which the auxiliary factor is unneeded. -/
def originEnergy {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (b : ℕ+) (y : Ω) (ξ : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ scoreLevels P H C₀ w y ξ,
    riskDrop O H C₀ w 0 y ξ s *
      (if (groupPrimes P H C₀ w y ξ s ∩ originPrimes H C₀ b.val (P.z y)).Nonempty then 1 else 0)

/-- The product of the normalized mark weights for the entire row. -/
def selectionWeight (P : PrefixModel Ω) (H : ℕ) (C₀ D₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) (n : ℕ) (y : Ω) : ℝ :=
  rowWeight H C₀ D₀ b.val d.val (P.z y) (offsets n) w

abbrev sampleLawType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → ℝ → Measure (Ω × ℕ × Marks H C₀ × ℝ)
abbrev upperSampleType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω → ℕ+ → ℕ+ → Ω → Ω
abbrev offsetsType := ℕ → Finset ℤ
abbrev lowerWeightType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes}, PrefixModel Ω →
    CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes → {n : ℕ} → Fin n → Ω → ℝ
abbrev targetDropType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℕ+ → ℕ+ → {n : ℕ} → Fin n → Ω → ℝ → ℝ → ℝ
abbrev HitsGroupType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℕ+ → ℕ+ → {n : ℕ} → Fin n → Ω → ℝ → ℝ → Prop
abbrev hitIndicatorType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℕ+ → ℕ+ → {n : ℕ} → Fin n → Ω → ℝ → ℝ → ℝ
abbrev RetainedType := HitsGroupType.{v}
abbrev retainedIndicatorType := hitIndicatorType.{v}
abbrev targetEnergyType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℕ+ → ℕ+ → {n : ℕ} → Fin n → Ω → ℝ → ℝ
abbrev originEnergyType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℕ+ → Ω → ℝ → ℝ
abbrev selectionWeightType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → ℝ → Marks H C₀ → ℕ+ → ℕ+ → ℕ → Ω → ℝ

def targetEnergyZeroStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (C₀ : ℝ) (w : Marks H C₀) (b d : ℕ+) {n : ℕ} (i : Fin n)
    (y : Ω) (ξ : ℝ), i.val = 0 →
      targetEnergy O H C₀ w b d i y ξ = originEnergy O H C₀ w b y ξ

def retainedUniqueStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (b d : ℕ+) (n : ℕ) (y : Ω) (ξ s : ℝ),
    (∃ i : Fin n, HitsGroup P H C₀ w b d i y ξ s) ↔
      ∃! i : Fin n, Retained P H C₀ w b d i y ξ s

/-- For fixed draw parameters and a level, the retained indicator is measurable
in the initial information whenever the pool primes are among its coordinates. -/
def retainedMeasurableStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (b d : ℕ+) {n : ℕ} (i : Fin n) (ξ s : ℝ),
    (∀ p ∈ pool H C₀, p.val ≤ H) →
    @Measurable Ω ℝ (P.toPrefixData.lowPrimeInformation H) _
      (fun y => retainedIndicator P H C₀ w b d i y ξ s)

def targetLetterStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (b d : ℕ+) (n : ℕ),
    ∀ᵐ x ∂P.M ⟨1, zero_lt_one⟩, ∀ i : Fin n,
      letter O ((i.val : ℤ) * (b.val : ℤ) * (d.val : ℤ)) (upperSample P b d x) =
        O.χ (b * d) * letter O (i.val : ℤ) x

end
end OrdinaryV89.CodingSelectionsSpec
