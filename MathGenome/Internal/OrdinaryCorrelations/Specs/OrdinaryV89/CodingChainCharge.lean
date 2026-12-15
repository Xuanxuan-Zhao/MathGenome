import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformation

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingChainChargeSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec CodingRiskSpec
  CodingHitsSpec CodingSelectionsSpec CodingVersionsSpec ApInformation.Specs

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- The letters at the specified upper indices, read on the lower sample. -/
@[instance_reducible] def lowerInformation (O : Observable P) (H : ℕ) (a : ℕ+) (A : Finset ℤ) :
    MeasurableSpace Ω :=
  initial P H ⊔ ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ P.D a) inferInstance

/-- The conditional second moment of the change in the prediction of the seed
word. The law on the lower sample is the original seed prefix. -/
def increment (O : Observable P) {η : ℝ} (seed : Seed O η) (H : ℕ) (a : ℕ+)
    (i : Fin seed.n) (A B : Finset ℤ) : Ω → ℝ :=
  let μ := CodingSeedSpec.completedPrefix P.toPrefixData seed.T₀
  μ[(fun x =>
    (μ[(fun x => seed.Y x i) | lowerInformation O H a B] x -
      μ[(fun x => seed.Y x i) | lowerInformation O H a A] x) ^ 2) | initial P H]

/-- The paper's window with length computed in temporary units u/t. -/
def seedWindow (P : PrefixModel Ω) (t : Cutoff) (H : ℕ) (y : Ω) (ξ : ℝ) : Finset ℤ :=
  let length := (H : ℝ) * (P.u y / t.val)
  Finset.Ico ⌈-length * ξ⌉ ⌈length * (1 - ξ)⌉

/-- The positive-mark set, read at the least index in the tie. -/
def primesAtLevel (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (y : Ω) (I : Finset ℤ) (s : ℝ) : Finset (pool H C₀) := by
  classical
  let G := I.filter (fun j => positionScore P H C₀ w y j = s)
  exact if h : G.Nonempty then positivePrimes P H C₀ w y (G.min' h) else ∅

/-- Retain the least target hit by the group. -/
def retained (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀)
    (b d : ℕ+) (y : Ω) (I : Finset ℤ) (s : ℝ) {n : ℕ} (i : Fin n) : Prop :=
  let hit := fun k : Fin n =>
    (primesAtLevel P H C₀ w y I s ∩
      hitPrimes H C₀ b.val d.val (P.z y) (k.val : ℤ)).Nonempty
  hit i ∧ ∀ k : Fin n, k < i → ¬ hit k

/-- The sum of the retained squared increments, with the seed weights. -/
def charge (O : Observable P) {η : ℝ} (seed : Seed O η) (H : ℕ) (C₀ : ℝ)
    (b d : ℕ+) (x : Ω) (w : Marks H C₀) (ξ : ℝ) : ℝ := by
  classical
  let y := upperSample P b d x
  let I := seedWindow P seed.T₀ H y ξ
  let score := positionScore P H C₀ w y
  exact ∑ s ∈ I.image score, ∑ i : Fin seed.n,
    if retained P H C₀ w b d y I s i then
      lowerWeight P seed.π₀ seed.wIn i x *
        increment O seed H (b * d) i (I.filter (fun j => s < score j))
          (I.filter (fun j => s ≤ score j)) x
    else 0

/-- The nonnegative expectation in the message bound, with integration over the
independent draws. The natural-number law for d is supported on positive
products, so the branch at zero does not contribute. -/
def meanCharge (O : Observable P) {η : ℝ} (seed : Seed O η) (H : ℕ) (C₀ D₀ : ℝ)
    (b : ℕ+) : ℝ≥0∞ :=
  ∫⁻ d : ℕ, if hd : 0 < d then
    ∫⁻ x, ∫⁻ ξ, ∫⁻ w,
      ENNReal.ofReal (selectionWeight P H C₀ D₀ w b ⟨d, hd⟩ seed.n
        (upperSample P b ⟨d, hd⟩ x) * charge O seed H C₀ b ⟨d, hd⟩ x w ξ)
      ∂marksLaw H C₀ D₀ ∂offsetLaw ∂P.M seed.T₀
    else 0 ∂auxiliaryLaw H

/-- The initial-information bound, simultaneously for all marks and offsets
once the two multipliers are fixed. -/
def PointwiseCharge : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {η : ℝ} (seed : Seed O η) (H : ℕ) (C₀ : ℝ) (b d : ℕ+), seed.F₀ ≤ (H : ℝ) →
    ∀ᵐ x ∂P.M seed.T₀, ∀ w : Marks H C₀, ∀ ξ : ℝ,
      charge O seed H C₀ b d x w ξ ∈ Set.Icc 0
        (2 * seed.M₀ * @posteriorEntropy _ _ P.toPrefixData.completedSpace (CodingSeedSpec.completedPrefix P.toPrefixData seed.T₀)
          (initial P H) seed.message x)

/-- The averaged message cost, uniformly for the admissible first multipliers
once the scale is sufficiently large with the seed fixed. -/
def ChainCharge : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {η : ℝ} (seed : Seed O η) (C₀ D₀ : ℝ), 1 < D₀ → D₀ + 20 < C₀ →
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+, AdmissibleMultiplier H C₀ b.val →
      meanCharge O seed H C₀ D₀ b ≤ ENNReal.ofReal (2 * seed.M₀ * seed.K₀)

end
end OrdinaryV89.CodingChainChargeSpec
