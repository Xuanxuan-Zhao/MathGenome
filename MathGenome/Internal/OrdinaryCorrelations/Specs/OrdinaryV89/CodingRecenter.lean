import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OrdinaryV89.CodingRecenterSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingInvariantSpec CodingVersionsSpec

noncomputable section

universe v w
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

def unitCutoff : Cutoff := ⟨1, zero_lt_one⟩

def offsetIncrement (P : PrefixModel Ω) (H i : ℕ) (x : Ω) : ℝ :=
  (i : ℝ) / ((H : ℝ) * P.u x)

def wrap (P : PrefixModel Ω) (H i : ℕ) (x : Ω) (ξ : ℝ) : Prop :=
  1 ≤ ξ + offsetIncrement P H i x

/-- The auxiliary component can carry the independently chosen divisor and marks. -/
def JointLaw : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {B : Type w} [MeasurableSpace B]
    (P : PrefixModel Ω) (ν : Measure B) [IsProbabilityMeasure ν] (H i : ℕ),
    let μ := (P.M unitCutoff).prod (ν.prod offsetLaw)
    MeasurePreserving (fun X : Ω × B × ℝ =>
      (shift P (i : ℤ) X.1, X.2.1, Int.fract (X.2.2 + offsetIncrement P H i X.1))) μ μ

def WindowTranslation : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω)
    (H : ℕ) (C₀ : ℝ) (a : ℕ+) (i : ℕ) (w : Marks H C₀) (x : Ω) (ξ : ℝ),
    0 < H → 0 < P.u x → ξ ∈ Ico 0 1 → ¬ wrap P H i x ξ →
    let y := P.D a x
    let k := (i : ℤ) * (a.val : ℤ)
    let y' := shift P k y
    let ξ' := Int.fract (ξ + offsetIncrement P H i x)
    y' = P.D a (shift P (i : ℤ) x) ∧
    (∀ j : ℤ, j ∈ window P H y' ξ' ↔ j + k ∈ window P H y ξ) ∧
    (∀ j : ℤ, positionScore P H C₀ w y' j = positionScore P H C₀ w y (j + k)) ∧
    (∀ s j, j ∈ scoreGroup P H C₀ w y' ξ' s ↔ j + k ∈ scoreGroup P H C₀ w y ξ s) ∧
    (∀ s j, j ∈ revealedIndices P H C₀ w y' ξ' s ↔
      j + k ∈ revealedIndices P H C₀ w y ξ s) ∧
    orderedScores P H C₀ w y' ξ' = orderedScores P H C₀ w y ξ ∧
    ∀ s, groupPrimes P H C₀ w y' ξ' s = groupPrimes P H C₀ w y ξ s

/-- Squared error on the original prefix using the reported letters of the dilated
window, with the initial information on the original sample. -/
def downstairsRisk (O : Observable P) (H : ℕ) (a : ℕ+) (i : ℕ) (A : Finset ℤ)
    (h : P.M unitCutoff ≪ P.toPrefixData.reference) : Ω → ℝ :=
  let μ := completedPrefix P.toPrefixData unitCutoff h
  let I := initial P H
  let F := I ⊔ ⨆ j : A, MeasurableSpace.comap (@letter Ω mΩ P O j.val ∘ @PrefixData.D Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) a) inferInstance
  let predictor := condExp F μ (@letter Ω mΩ P O (i : ℤ))
  condExp I μ (fun x => (@letter Ω mΩ P O (i : ℤ) x - predictor x) ^ 2)

def DilationRisk : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (a : ℕ+) (i : ℕ),
    (∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H) →
    ∀ h : P.M unitCutoff ≪ P.toPrefixData.reference,
    ∀ᵐ x ∂P.M unitCutoff,
      letter O ((i : ℤ) * (a.val : ℤ)) (P.D a x) = O.χ a * letter O (i : ℤ) x ∧
      ∀ A : Finset ℤ, finiteRisk O H ((i : ℤ) * (a.val : ℤ)) A (P.D a x) =
        downstairsRisk O H a i A h x

/-- Translation for every finite chain on one common conull set. -/
def ShiftRisk : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (k : ℤ),
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ A : Finset ℤ,
      finiteRisk O H k A y = finiteRisk O H 0
        (A.map (Equiv.subRight k).toEmbedding) (shift P k y)

def RecenteredRisk : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (a : ℕ+) (i : ℕ),
    0 < H →
    ∀ᵐ x ∂P.M unitCutoff,
    ∀ (C₀ : ℝ) (w : Marks H C₀) (ξ : ℝ), ξ ∈ Ico 0 1 → ¬ wrap P H i x ξ →
    let y := P.D a x
    let k := (i : ℤ) * (a.val : ℤ)
    let y' := shift P k y
    let ξ' := Int.fract (ξ + offsetIncrement P H i x)
    ∀ s : ℝ,
      finiteRisk O H k (revealedIndices P H C₀ w y ξ s) y = risk O H C₀ w y' ξ' s ∧
      riskDrop O H C₀ w k y ξ s = riskDrop O H C₀ w 0 y' ξ' s

def wrapBound (H n : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (min 1 ((n : ℝ) / ((H : ℝ) * u)))

def WrapBound : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω)
    (H n i : ℕ), 0 < H → i < n →
    ((P.M unitCutoff).prod offsetLaw) {X | wrap P H i X.1 X.2} ≤ wrapBound H n

/-- The weight is normalized at fixed sample and auxiliary draw, independently
of the offset. The variables integrated against the second law are the marks. -/
def WeightedWrapBound : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {B K : Type w} [MeasurableSpace B] [MeasurableSpace K]
    (P : PrefixModel Ω) (ν : Measure B) (κ : Measure K)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (H n i : ℕ) (W : Ω × B → K → ℝ≥0∞), 0 < H → i < n →
    Measurable (fun X : (Ω × B) × K => W X.1 X.2) →
    (∀ᵐ X ∂(P.M unitCutoff).prod ν, (∫⁻ w, W X w ∂κ) = 1) →
    (∫⁻ X, {X : (Ω × B) × K × ℝ | wrap P H i X.1.1 X.2.2}.indicator
        (fun X => W X.1 X.2.1) X ∂((P.M unitCutoff).prod ν).prod (κ.prod offsetLaw)) ≤ wrapBound H n

def WrapLimit : Prop := ∀ n : ℕ, Tendsto (fun H : ℕ => wrapBound H n) atTop (𝓝 0)

end

end OrdinaryV89.CodingRecenterSpec
