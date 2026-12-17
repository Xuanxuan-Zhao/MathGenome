import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GoodLocalAgreement
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalRatio

open MeasureTheory

namespace ComplexShiftLimits.LocalComparisonSpec

open ResidueSpec LocalPairsSpec RadialSpec TopCoordinatesSpec CosetTestSpec
open OrdinaryV89 (PrimeIntegers)

noncomputable section

/-- Two descriptions with the same erased signal identify the good local data
and the indicated power of the leading phase. With no erasure and identical
data they identify the whole local and polynomial paths. -/
def localComparisonStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (k : ℕ) (P₁ P₂ : Ω → ShiftSpec.Path Circle),
    MeasurePreserving T μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ IsPhasePolynomial k (P₂ x)) →
    (∀ᵐ x ∂μ, ∀ h : ℤ,
      radialMask B (translate h (Z₁ x)) = radialMask B (translate h (Z₂ x))) →
    (∀ᵐ x ∂μ, ∀ h : ℤ, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ₁ w₁ (Z₁ x) h * P₁ x h =
        localFactorPath χ₂ w₂ (Z₂ x) h * P₂ x h) →
    let L := comparisonModulus B k χ₁ χ₂
    ∀ᵐ x ∂μ,
      (∀ p : B, ∃ b : PrimeIntegers p.val,
        (Z₂ x - Z₁ x) p.val = (p.val.val : PrimeIntegers p.val) * b) ∧
      (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) ∧
      (∀ p, PhaseActive B χ₁ w₁ p → (Z₂ x - Z₁ x) p = 0) ∧
      (∀ h j : ℤ, (h : ZMod (L : ℕ)) = (j : ZMod (L : ℕ)) →
        translate h (Z₁ x) ∈ radialLiveSet B →
        translate j (Z₁ x) ∈ radialLiveSet B →
        P₂ x h / P₁ x h = P₂ x j / P₁ x j) ∧
      (1 ≤ k → leadingDifference k (P₁ x) ^ (L.val ^ k) =
        leadingDifference k (P₂ x) ^ (L.val ^ k)) ∧
      (B = ∅ → χ₁ = χ₂ → w₁ = w₂ →
        localFactorPath χ₁ w₁ (Z₁ x) = localFactorPath χ₂ w₂ (Z₂ x) ∧ P₁ x = P₂ x)

end
end ComplexShiftLimits.LocalComparisonSpec
