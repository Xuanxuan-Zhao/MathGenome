import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ArithmeticShiftLaws.UnitValuationsSpec

open ResidueSpecs

noncomputable section

local instance : MeasurableSpace profiniteIntValueˣ := borel _
local instance : BorelSpace profiniteIntValueˣ := ⟨rfl⟩

/-- Normalization of Haar measure by the mass of the entire compact unit group. -/
def unitHaar : Measure profiniteIntValueˣ :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

abbrev unitHaarType := type_of% unitHaar

def valuationLawStatement : Prop :=
  iIndepFun valuationValue haarValue ∧
    ∀ (p : Nat.Primes) (k : ℕ), (haarValue.map (valuationValue p)) {k} =
      (1 - (p.val : ℝ≥0∞)⁻¹) * ((p.val : ℝ≥0∞)⁻¹) ^ k

def jointUnitValuationLawStatement : Prop :=
  haarValue.map (fun z => ((fun p => valuationValue p z), ResidueQuotientSpec.unitPart z)) =
    (haarValue.map (fun z p => valuationValue p z)).prod unitHaar

/-- Invariance on each dilation's domain and under every compatible unit implies
measurable dependence only on the valuation vector. -/
def factorsThroughValuationsStatement : Prop :=
  ∀ {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    (C : ℝ), 0 < C → ∀ (f : profiniteIntValue × ℝ → S),
    let I := Ioo (0 : ℝ) C
    let μ := haarValue.prod (volume.restrict I)
    AEMeasurable f μ →
    (∀ l : ℝ, 0 < l →
      ∀ᵐ x ∂μ, l * x.2 ∈ I → f x = f (x.1, l * x.2)) →
    (∀ a : profiniteIntValueˣ,
      ∀ᵐ x ∂μ, f x = f ((a : profiniteIntValue) * x.1, x.2)) →
    ∃ g : (Nat.Primes → ℕ) → S, Measurable g ∧
      ∀ᵐ x ∂μ, f x = g (fun p => valuationValue p x.1)

end
end ArithmeticShiftLaws.UnitValuationsSpec
