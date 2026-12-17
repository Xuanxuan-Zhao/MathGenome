import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPieces
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveProgressions
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PeriodicDifference
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases

open MeasureTheory
open OrdinaryV89 (PrimeIntegers)

namespace ComplexShiftLimits.GoodLocalAgreementSpec

open ResidueSpec LocalPairsSpec LiveModulusSpec TopCoordinatesSpec RadialSpec
open LocalUniformity.Compatible (haar residue)

noncomputable section

/-- Finite residue dependence of the translated quotient identifies the two local
pairs. A nonzero displacement is possible only for trivial pairs. -/
def identifyLocalPairsStatement : Prop :=
  ∀ (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : ShiftSpec.Phase)
    (p : Nat.Primes) (a : PrimeIntegers p) (e : ℕ) (g : ZMod (p.val ^ e) → Circle),
    (fun y => localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a))
      =ᵐ[haar p.val] (fun y => g (LocalUniformity.Compatible.residue p.val e y)) →
    localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p ∧
      (a ≠ 0 → localPhasePair χ₁ w₁ p = (1, 1) ∧ localPhasePair χ₂ w₂ p = (1, 1))

/-- Good-prime comparison in a stationary coupling of the erased live signals.
The inner Haar assertion gives the difference equation for almost every displacement. -/
def goodLocalAgreementStatement : Prop :=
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
    let q : ℕ+ := ⟨Nat.lcm χ₁.level.val χ₂.level.val,
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero χ₁.level.ne_zero χ₂.level.ne_zero)⟩
    let L := (liveModulus B k q : ℕ)
    ∀ᵐ x ∂μ, ∀ p : Nat.Primes, p ∉ B →
      let a := (Z₂ x - Z₁ x) p
      (∃ c : Circle, (PeriodicDifferenceSpec.difference p L)^[k + 1]
        (fun y => localPhasePiece χ₁ w₁ p y / localPhasePiece χ₂ w₂ p (y + a))
          =ᵐ[haar p.val] fun _ => c) ∧
      localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p ∧
      (a ≠ 0 → localPhasePair χ₁ w₁ p = (1, 1) ∧ localPhasePair χ₂ w₂ p = (1, 1))

end
end ComplexShiftLimits.GoodLocalAgreementSpec
