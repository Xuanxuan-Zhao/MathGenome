import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingReport
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OrdinaryV89.CodingDecodeSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingVersionsSpec
open CodingReportSpec CodingPairDataSpec
open CodingWeightSpec (DivisorLaw weight)

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}

def prediction (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (y : Ω) : ℝ :=
  tablePrediction O H 0 (revealedIndices P H C w y ξ s) y

/-- Use a bounded version of the conditional mean and set it to zero outside
the range where the report covers the windows. -/
def decoded (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (y : Ω) (i : Fin N) : ℝ :=
  if (H : ℝ) * P.u y ≤ N then
    max (-1) (min 1 (prediction O H C w ξ s (shift P (i.val : ℤ) y)))
  else 0

abbrev decoderInformation (O : Observable P) (H N : ℕ) (C : ℝ)
    (w : Marks H C) (s : ℝ) : MeasurableSpace Ω :=
  P.toPrefixData.lowPrimeInformation N ⊔
    MeasurableSpace.comap (message O H N C w s) inferInstance

/-- The expanded block contains every revealed letter and the same report
and residue information determine the entire word. -/
def DecodeStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C) (ξ s : ℝ) (t : CodingModelSpec.Cutoff),
    ξ ∈ Set.Ico 0 1 → H ≤ N → PoolReadable H C → (H : ℝ) * t.val ≤ N →
    (∀ y, ∀ i : Fin N, |decoded O H N C w ξ s y i| ≤ 1) ∧
    Measurable[decoderInformation O H N C w s] (decoded O H N C w ξ s) ∧
    ∀ᵐ y ∂P.M t, ∀ i : Fin N,
      decoded O H N C w ξ s y i = prediction O H C w ξ s (shift P (i.val : ℤ) y) ∧
      ∀ j ∈ revealedIndices P H C w (shift P (i.val : ℤ) y) ξ s,
        ∃ k ∈ addresses P H N C w s y, address k = (i.val : ℤ) + j ∧
          ∃ r : Slot N, ((message O H N C w s y r).map Subtype.val) =
            some (letter O j (shift P (i.val : ℤ) y))

def divCutoff (t : CodingModelSpec.Cutoff) (a : ℕ+) : CodingModelSpec.Cutoff :=
  ⟨t.val / (a.val : ℝ), div_pos t.property (Nat.cast_pos.mpr a.property)⟩

def weightedError (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (t : CodingModelSpec.Cutoff) (U : ProfiniteInt → ℝ) : ℝ :=
  ∫ y, (∑ i : Fin N, U (P.z y + (i.val : ProfiniteInt)) *
    (letter O (i.val : ℤ) y - decoded O H N C w ξ s y i) ^ 2) / (N : ℝ) ∂P.M t

def dilatedMean (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (ξ s : ℝ) (π : DivisorLaw) (ρ : ProfiniteInt → ℝ) : ℝ :=
  ∑ a ∈ π.mass.support, π.mass a *
    (∫ x, ρ (P.z x) * risk O H C w (P.D a x) ξ s ∂P.M unitCutoff)

/-- Exact identities and domination in temporary units. The cutoff on the
cell primes may be the prime-count indicator or any other bounded cutoff
on that prime set. -/
def ErrorStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {F G : Finset Nat.Primes}
    (O : Observable P) (H N : ℕ) (C : ℝ) (w : Marks H C) (ξ s : ℝ)
    (t : CodingModelSpec.Cutoff) (K : ℝ)
    (π₀ π : DivisorLaw) (wIn : CodingWeightSpec.Cutoff F) (w₁ : CodingWeightSpec.Cutoff G),
    0 < N → ξ ∈ Set.Ico 0 1 → PoolReadable H C → (H : ℝ) * t.val ≤ N →
    π₀.usesPrimes F → π.usesPrimes G → Disjoint F G →
    (∀ p ∈ F ∪ G, (p.val : ℝ) ≤ H) →
    (∀ a ∈ π.mass.support, t.val ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤ t.val * K) →
    let ρ := weight π₀ wIn
    let U := fun z => ρ z * weight π w₁ z
    let E := weightedError O H N C w ξ s t U
    Measurable[P.toPrefixData.lowPrimeInformation H] (U ∘ P.z) ∧
    (E = ∫ y, U (P.z y) * risk O H C w y ξ s ∂P.M t) ∧
    (E = ∑ a ∈ π.mass.support, π.mass a *
      (∫ x, w₁.toFun (P.z x) * ρ (P.z x) *
        risk O H C w (P.D a x) ξ s ∂P.M (divCutoff t a))) ∧
    0 ≤ E ∧ E ≤ K * dilatedMean O H C w ξ s π ρ

/-- Convert the conditional cell law on natural numbers to its positive
finite divisor law in the mean selected in (joint). -/
def CellMeanStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {F : Finset Nat.Primes}
    (O : Observable P) (π₀ π : DivisorLaw) (wIn : CodingWeightSpec.Cutoff F)
    (H : ℕ) (C τ : ℝ) (k : ℕ) (w : Marks H C) (ξ : ℝ),
    (∀ a : ℕ+, π.mass a =
      (ProbabilityTheory.cond (CodingCellSpec.productLaw H C)
        (CodingCellSpec.logCell H k) {(a.val : ℕ)}).toReal) →
    CodingJointSpec.fixedCellRisk O π₀ wIn H C τ k w ξ =
      dilatedMean O H C w ξ (τ * walkLength H C) π (weight π₀ wIn)

/-- The error tends to zero along the localized diagonal when the selected
cell mean from (joint) tends to zero. -/
def DiagonalStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : ℕ → PrefixModel Ω)
    (O : ∀ n, Observable (P n)) (H : ℕ → ℕ) (C τ : ℝ)
    (w : ∀ n, Marks (H n) C) (ξ : ℕ → ℝ)
    (t : ℕ → CodingModelSpec.Cutoff) (F G : ℕ → Finset Nat.Primes)
    (π₀ π : ℕ → DivisorLaw) (wIn : ∀ n, CodingWeightSpec.Cutoff (F n))
    (w₁ : ∀ n, CodingWeightSpec.Cutoff (G n)),
    Tendsto H atTop atTop →
    (∀ᶠ n in atTop, 1 ≤ (t n).val ∧ ξ n ∈ Set.Ico 0 1 ∧ PoolReadable (H n) C ∧
      (π₀ n).usesPrimes (F n) ∧ (π n).usesPrimes (G n) ∧ Disjoint (F n) (G n) ∧
      (∀ p ∈ F n ∪ G n, (p.val : ℝ) ≤ H n) ∧
      ∀ a ∈ (π n).mass.support, (t n).val ≤ (a.val : ℝ) ∧
        (a.val : ℝ) ≤ (t n).val * Real.exp (1 / (2 * logLogHeight (H n)))) →
    Tendsto (fun n => dilatedMean (O n) (H n) C (w n) (ξ n)
      (τ * walkLength (H n) C) (π n) (weight (π₀ n) (wIn n))) atTop (𝓝 0) →
    Tendsto (fun n => weightedError (O n) (H n) ⌈(H n : ℝ) * (t n).val⌉₊
      C (w n) (ξ n) (τ * walkLength (H n) C) (t n)
      (fun z => weight (π₀ n) (wIn n) z * weight (π n) (w₁ n) z)) atTop (𝓝 0)

end
end OrdinaryV89.CodingDecodeSpec
