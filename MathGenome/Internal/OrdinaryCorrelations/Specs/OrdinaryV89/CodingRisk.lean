import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingRiskSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec

noncomputable section

universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

/-- The uniform distribution of the offset, with the half-open endpoint convention. -/
def offsetLaw : Measure ℝ :=
  volume.restrict (Set.Ico 0 1)

/-- At each prefix the marks and the offset are drawn independently of the sample
and each other. -/
def windowSampleLaw (P : PrefixModel Ω) (k : Cutoff) (H : ℕ) (C₀ D₀ : ℝ) :
    Measure (Ω × Marks H C₀ × ℝ) :=
  (P.M k).prod ((marksLaw H C₀ D₀).prod offsetLaw)

/-- The integers in the half-open window in paper.tex, equation (window). -/
def window (P : PrefixModel Ω) (H : ℕ) (y : Ω) (ξ : ℝ) : Finset ℤ :=
  let length := (H : ℝ) * P.u y
  Finset.Ico ⌈-length * ξ⌉ ⌈length * (1 - ξ)⌉

def positionScore (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (i : ℤ) : ℝ :=
  score H C₀ w (P.z y + (i : ProfiniteInt))

def revealedIndices (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ s : ℝ) : Finset ℤ :=
  (window P H y ξ).filter fun i => s ≤ positionScore P H C₀ w y i

/-- The initial information joined with the letters at a fixed finite set of indices. -/
@[instance_reducible] def finiteInformation {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    MeasurableSpace Ω :=
  P.toPrefixData.lowPrimeInformation H ⊔
    ⨆ i : A, MeasurableSpace.comap (letter O i.val) inferInstance

/-- At fixed marks, offset and threshold, the reported coordinate at each index is
the letter if selected and a distinct unrevealed symbol otherwise. The initial information is retained. -/
@[instance_reducible] def revelationInformation {P : PrefixModel Ω} (O : Observable P) (H : ℕ)
    (C₀ : ℝ) (w : Marks H C₀) (ξ s : ℝ) : MeasurableSpace Ω := by
  classical
  exact P.toPrefixData.lowPrimeInformation H ⊔ ⨆ i : ℤ,
    MeasurableSpace.comap
      (fun y => if i ∈ revealedIndices P H C₀ w y ξ s then Sum.inr (letter O i y) else Sum.inl ())
      inferInstance

/-- Conditional prediction for target index `j` using a fixed set of letters.
The completed reference measure supplies a common choice of version. -/
def finitePrediction {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (j : ℤ)
    (A : Finset ℤ) : Ω → ℝ :=
  condExp (finiteInformation O H A) P.toPrefixData.reference.completion (letter O j)

/-- The squared prediction error, averaged over the initial information.
The target index can lie outside the window. -/
def finiteRisk {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (j : ℤ)
    (A : Finset ℤ) : Ω → ℝ :=
  condExp (P.toPrefixData.lowPrimeInformation H) P.toPrefixData.reference.completion
    (fun y => (letter O j y - finitePrediction O H j A y) ^ 2)

/-- Select from the fixed-index risks using the indices read from the initial data. -/
def risk {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ s : ℝ) : ℝ :=
  finiteRisk O H 0 (revealedIndices P H C₀ w y ξ s) y

/-- The integral from zero to the positive part of the cutoff. -/
def integratedRisk {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (y : Ω) (ξ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..max t 0, risk O H C₀ w y ξ s

/-- Distinct scores in the window, each representing one group. -/
def scoreLevels (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ : ℝ) : Finset ℝ := by
  classical
  exact (window P H y ξ).image (positionScore P H C₀ w y)

/-- The group levels in the order in which they are revealed. -/
def orderedScores (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ : ℝ) : List ℝ :=
  (scoreLevels P H C₀ w y ξ).sort (· ≥ ·)

/-- All positions in the window tied at a given level. -/
def scoreGroup (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ s : ℝ) : Finset ℤ := by
  classical
  exact (window P H y ξ).filter fun i => positionScore P H C₀ w y i = s

/-- The drop for target `j` from revealing a whole group at once.
Just before the group only strictly higher levels have been revealed. -/
def riskDrop {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (j : ℤ) (y : Ω) (ξ s : ℝ) : ℝ :=
  let before := (window P H y ξ).filter fun i => s < positionScore P H C₀ w y i
  finiteRisk O H j before y - finiteRisk O H j (revealedIndices P H C₀ w y ξ s) y

/-- The positive-mark primes dividing the translate of a representative of the group.
Use the least index to fix the representative; the empty group has no primes. -/
def groupPrimes (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (ξ s : ℝ) : Finset (pool H C₀) := by
  classical
  exact if h : (scoreGroup P H C₀ w y ξ s).Nonempty then
    let i := (scoreGroup P H C₀ w y ξ s).min' h
    Finset.univ.filter fun p =>
      0 < w p ∧ ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
  else ∅

/-- Charge each group drop for the target at zero to every prime in that group's set. -/
def markCost {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (p : pool H C₀) (y : Ω) (ξ : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ (scoreLevels P H C₀ w y ξ).filter (fun s => p ∈ groupPrimes P H C₀ w y ξ s),
    riskDrop O H C₀ w 0 y ξ s

def windowMemStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ)
    (y : Ω) (ξ : ℝ) (i : ℤ), i ∈ window P H y ξ ↔
      -((H : ℝ) * P.u y) * ξ ≤ (i : ℝ) ∧
        (i : ℝ) < (H : ℝ) * P.u y * (1 - ξ)

def zeroMemWindowStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (y : Ω) (ξ : ℝ),
    0 < H → 0 < P.u y → ξ ∈ Set.Ico (0 : ℝ) 1 → 0 ∈ window P H y ξ

def offsetLawType := Measure ℝ
def windowSampleLawType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω → Cutoff →
    (H : ℕ) → (C₀ : ℝ) → ℝ → Measure (Ω × Marks H C₀ × ℝ)
def windowType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω → ℕ → Ω → ℝ → Finset ℤ
def positionScoreType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℤ → ℝ
def revealedIndicesType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℝ → ℝ → Finset ℤ
def finiteInformationType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    ℕ → Finset ℤ → MeasurableSpace Ω
def revelationInformationType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℝ → ℝ → MeasurableSpace Ω
def finitePredictionType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    ℕ → ℤ → Finset ℤ → Ω → ℝ
def finiteRiskType := finitePredictionType.{v}
def riskType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℝ → ℝ → ℝ
def integratedRiskType := riskType.{v}
def scoreLevelsType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℝ → Finset ℝ
def orderedScoresType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℝ → List ℝ
def scoreGroupType := revealedIndicesType.{v}
def riskDropType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → ℤ → Ω → ℝ → ℝ → ℝ
def groupPrimesType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixModel Ω →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℝ → ℝ → Finset (pool H C₀)
def markCostType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P →
    (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → pool H C₀ → Ω → ℝ → ℝ

end
end OrdinaryV89.CodingRiskSpec
