import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingOverlap
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OrdinaryV89.CodingResidualSpec
open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingSelectionsSpec
open CodingSeedSpec CodingTransportSpec
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

def unitCutoff : Cutoff := ⟨1, zero_lt_one⟩
abbrev seedLaw (P : PrefixModel Ω) := completedPrefix P.toPrefixData unitCutoff
abbrev initial (P : PrefixModel Ω) (H : ℕ) := P.toPrefixData.lowPrimeInformation H

/-- Initial information with the upper letters at the fixed selected indices. -/
@[instance_reducible] def lowerInformation (O : Observable P) (H : ℕ) (b d : ℕ+) (A : Finset ℤ) :
    MeasurableSpace Ω :=
  initial P H ⊔
    ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ upperSample P b d) inferInstance

def lowerIncrement (O : Observable P) (H : ℕ) (b d : ℕ+) (f : Ω → ℝ)
    (A B : Finset ℤ) : Ω → ℝ :=
  (seedLaw P)[(fun x =>
    ((seedLaw P)[f | lowerInformation O H b d B] x -
      (seedLaw P)[f | lowerInformation O H b d A] x) ^ 2) | initial P H]

def beforeGroup (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (w : Marks H C)
    (y : Ω) (ξ s : ℝ) : Finset ℤ :=
  (window P H y ξ).filter fun j => s < positionScore P H C w y j

/-- Select the fixed-set versions by the strict and nonstrict score cutoffs. -/
def groupIncrement (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (b d : ℕ+) (ξ : ℝ) (f : Ω → ℝ) (x : Ω) (s : ℝ) : ℝ :=
  let y := upperSample P b d x
  lowerIncrement O H b d f
    (beforeGroup P H C w y ξ s) (revealedIndices P H C w y ξ s) x

def retainedResidual (O : Observable P) (H : ℕ) (C : ℝ) (w : Marks H C)
    (b d : ℕ+) (ξ : ℝ) (ρ : ProfiniteInt → ℝ) {n : ℕ} (Y : Ω → Fin n → ℝ)
    (x : Ω) : ℝ :=
  let y := upperSample P b d x
  ∑ i : Fin n, ∑ s ∈ scoreLevels P H C w y ξ,
    ρ (P.z x + (i.val : ProfiniteInt)) * retainedIndicator P H C w b d i y ξ s *
      groupIncrement O H C w b d ξ (fun x => word O n x i - Y x i) x s

def initialDataStatement : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (b d : ℕ+),
    (∀ p : Nat.Primes, p.val ∣ (b * d).val → (p.val : ℝ) ≤ H) →
    let Q := P.toPrefixData
    let μ := P.M unitCutoff
    let ν := cond (P.M (scaleCutoff (b * d) unitCutoff)) (Q.phase (b * d))
    let L := initial P H
    let R := @CodingRawSpec.inverse Ω mΩ Q (b * d) (@PrefixModel.dilationInverse Ω mΩ P (b * d))
    MeasurableSet[L] (@PrefixData.phase Ω mΩ Q (b * d)) ∧
    MeasurableSet[L] (@PrefixData.cutoffEvent Ω mΩ Q (scaleCutoff (b * d) unitCutoff)) ∧
    @aeClosure Ω mΩ μ (L.comap (@PrefixData.D Ω mΩ Q (b * d))) = @aeClosure Ω mΩ μ L ∧
    @aeClosure Ω mΩ ν (L.comap R) = @aeClosure Ω mΩ ν L

def incrementIdentificationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (b d : ℕ+) (n : ℕ),
    (∀ p : Nat.Primes, p.val ∣ (b * d).val → (p.val : ℝ) ≤ H) →
    ∀ᵐ x ∂seedLaw P, ∀ (C : ℝ) (w : Marks H C) (ξ s : ℝ) (i : Fin n),
      targetDrop O H C w b d i (upperSample P b d x) ξ s =
        groupIncrement O H C w b d ξ (fun x => word O n x i) x s

def conditionalResidualStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (b d : ℕ+) (n : ℕ) (Y : Ω → Fin n → ℝ),
    Measurable[P.toPrefixData.completedSpace] Y →
    (∀ x i, |Y x i| ≤ 1) →
    ∀ᵐ x ∂seedLaw P, ∀ (C : ℝ) (w : Marks H C) (ξ : ℝ) (i : Fin n),
      let y := upperSample P b d x
      let V := fun x => word O n x i
      let R := fun x => word O n x i - Y x i
      (∀ s, groupIncrement O H C w b d ξ V x s ≤
        2 * groupIncrement O H C w b d ξ (fun x => Y x i) x s +
        2 * groupIncrement O H C w b d ξ R x s) ∧
      (∀ s, 0 ≤ groupIncrement O H C w b d ξ R x s) ∧
      (∑ s ∈ scoreLevels P H C w y ξ, groupIncrement O H C w b d ξ R x s) ≤
        (seedLaw P)[(fun x => |R x| ^ 2) | initial P H] x

/-- Equation (rescost) in temporary units. The seed error hypothesis uses
the unit prefix. The offset, marks, auxiliary factor and seed are independent. -/
def weightedResidualStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (c : CodingWeightSpec.Cutoff primes) (F₀ η M₀ : ℝ) (n : ℕ) (Y : Ω → Fin n → ℝ),
    π.usesPrimes primes → (∀ p ∈ primes, (p.val : ℝ) ≤ F₀) →
    (∀ z, CodingWeightSpec.weight π c z ∈ Set.Icc 0 M₀) →
    Measurable[P.toPrefixData.completedSpace] Y → (∀ x i, |Y x i| ≤ 1) →
    0 < n → weightedError O unitCutoff (CodingWeightSpec.weight π c) Y ≤ η →
    ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+, AdmissibleMultiplier H C b.val →
      (∫ x, ∫ d : ℕ, ∫ w, ∫ ξ,
        if hd : 0 < d then
          let a : ℕ+ := ⟨d, hd⟩
          selectionWeight P H C D w b a n (upperSample P b a x) *
            retainedResidual O H C w b a ξ (CodingWeightSpec.weight π c) Y x
        else 0 ∂offsetLaw ∂marksLaw H C D ∂auxiliaryLaw H ∂seedLaw P) ≤ (n : ℝ) * η

end
end OrdinaryV89.CodingResidualSpec
