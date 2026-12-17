import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialComparison
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalComparison
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedTop

open MeasureTheory

namespace ComplexShiftLimits.FiniteTestNecessitySpec

open ShiftSpec ResidueSpec RadialSpec TopCoordinatesSpec CosetTestSpec
open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec PhaseModelSpec

noncomputable section

/-- Consequences of equality of the erased signals in a stationary coupling.
No restriction on the two top distributions is needed. -/
def congruenceStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase)
    (k : ℕ) (P₁ P₂ : Ω → Path Circle),
    MeasurePreserving S μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x)) →
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) →
    (∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ IsPhasePolynomial k (P₂ x)) →
    (∀ᵐ x ∂μ, ∀ h : ℤ,
      radialMask B (translate h (Z₁ x)) = radialMask B (translate h (Z₂ x))) →
    (∀ᵐ x ∂μ, ∀ h : ℤ, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ₁ w₁ (Z₁ x) h * P₁ x h =
        localFactorPath χ₂ w₂ (Z₂ x) h * P₂ x h) →
    let L := comparisonModulus B k χ₁ χ₂
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) ∧
    (∀ᵐ x ∂μ,
      ∀ z : ℤ, (z : ZMod (L : ℕ)) = residue L.val (Z₁ x) →
        (residue L.val (Z₂ x - Z₁ x), fun n => P₂ x (n - z) / P₁ x (n - z)) ∈
          comparisonCandidates B k χ₁ χ₂ w₁ w₂) ∧
    (∀ᵐ x ∂μ, leadingDifference k (P₂ x) / leadingDifference k (P₁ x) ∈
      comparisonPhases B k χ₁ χ₂ w₁ w₂)

/-- The same necessity argument applies to stationary couplings over the
conditional site laws themselves, including when either top is frozen. -/
def kernelCongruenceStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    (B₁ B₂ : Set Nat.Primes) (a₁ : RadialLogWeights B₁) (a₂ : RadialLogWeights B₂) (ℓ₁ ℓ₂ : ℝ)
    (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (r : Positive) (ρ : MaskNoise)
    (M₁ M₂ : ResidueMask) (k : ℕ) (P₁ P₂ : Ω → Path Circle),
    MeasurePreserving S μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x)) →
    AdmissibleRadial B₁ a₁ → AdmissibleRadial B₂ a₂ →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∈ B₁, w₁ p.val = 1) → (∀ p ∈ B₂, w₂ p.val = 1) →
    RepresentsRadialMask M₁ B₁ a₁ ℓ₁ (localFactor χ₁ w₁) →
    RepresentsRadialMask M₂ B₂ a₂ ℓ₂ (localFactor χ₂ w₂) →
    (∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ IsPhasePolynomial k (P₂ x)) →
    (∀ᵐ x ∂μ, ∀ h : ℤ,
      maskSiteKernel M₁ r ρ h (Z₁ x, P₁ x) = maskSiteKernel M₂ r ρ h (Z₂ x, P₂ x)) →
    (∃ hB : B₁ = B₂, (hB ▸ a₁) = a₂ ∧ ℓ₁ = ℓ₂) ∧
    let L := comparisonModulus B₁ k χ₁ χ₂
    (∀ p ∉ B₁, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) ∧
    (∀ᵐ x ∂μ,
      ∀ z : ℤ, (z : ZMod (L : ℕ)) = residue L.val (Z₁ x) →
        (residue L.val (Z₂ x - Z₁ x), fun n => P₂ x (n - z) / P₁ x (n - z)) ∈
          comparisonCandidates B₁ k χ₁ χ₂ w₁ w₂) ∧
    (∀ᵐ x ∂μ, leadingDifference k (P₂ x) / leadingDifference k (P₁ x) ∈
      comparisonPhases B₁ k χ₁ χ₂ w₁ w₂)

def topPowerStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase)
    (k : ℕ) (T₁ T₂ : Ω → Circle),
    AEMeasurable T₁ μ → AEMeasurable T₂ μ →
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) →
    (∀ᵐ x ∂μ, T₂ x / T₁ x ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂) →
    let Ξ := comparisonPhases B k χ₁ χ₂ w₁ w₂
    let m := (comparisonPhases B k χ₁ χ₁ w₁ w₁).ncard
    Ξ.Nonempty ∧ ∀ ξ ∈ Ξ,
      μ.map (fun x => T₂ x ^ m) = μ.map (fun x => ξ ^ m * T₁ x ^ m)

/-- From equality at a common noise representative, compare the original
(source) leading laws and recover the finite coset test. -/
def alignedStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (r : Positive) (ρ : MaskNoise)
    (M₁ M₂ : ResidueMask) (s₁ s₂ : TopLawSpec.PhaseModel),
    AdmissibleRadial B a → AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) →
    RepresentsRadialMask M₁ B a ℓ (localFactor χ₁ w₁) →
    RepresentsRadialMask M₂ B a ℓ (localFactor χ₂ w₂) →
    maskLaw M₁ r ρ s₁.degree (complexTopLaw s₁) =
      maskLaw M₂ r ρ s₂.degree (complexTopLaw s₂) →
    s₁.degree = s₂.degree ∧
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) ∧
    let k := s₁.degree
    let Ξ := comparisonPhases B k χ₁ χ₂ w₁ w₂
    let m := (comparisonPhases B k χ₁ χ₁ w₁ w₁).ncard
    Ξ.Nonempty ∧ ∀ ξ ∈ Ξ,
      (complexTopLaw s₂).map (fun t => t ^ m) =
        (complexTopLaw s₁).map (fun t => ξ ^ m * t ^ m)

def sourceData : PhaseModelData →
    Option (ModelCharacter × Phase × TopLawSpec.PhaseModel × ProbabilityMeasure Circle)
  | .haar => none
  | .fixed _ χ w t η => some (χ, w, .fixed t η, fixedNoise)
  | .moving _ χ w d β ρ => some (χ, w, .moving d β, ρ)

/-- Necessary comparisons for the actual nonzero complex laws. In the
rooted branches there is a common noise representative that preserves
both source top laws and gives the same observed laws. -/
def observedStatement : Prop :=
  ∀ (B₁ B₂ : Set Nat.Primes) (a₁ : RadialLogWeights B₁) (a₂ : RadialLogWeights B₂)
    (ℓ₁ ℓ₂ : ℝ) (p₁ p₂ : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B₁ a₁ ℓ₁ p₁) →
    IsAdmissibleComplexModel (.nonzero B₂ a₂ ℓ₂ p₂) →
    complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₁) = complexModelLaw (.nonzero B₂ a₂ ℓ₂ p₂) →
    (∃ hB : B₁ = B₂, (hB ▸ a₁) = a₂ ∧ ℓ₁ = ℓ₂) ∧
    phaseModelRootOrder p₁ = phaseModelRootOrder p₂ ∧
    ∀ χ₁ w₁ s₁ ν₁ χ₂ w₂ s₂ ν₂,
      sourceData p₁ = some (χ₁, w₁, s₁, ν₁) →
      sourceData p₂ = some (χ₂, w₂, s₂, ν₂) →
      (∃ v, ν₂ = NoiseSpec.rotateLaw v ν₁) ∧
      (∃ (r : Positive) (ρ : MaskNoise) (M₁ M₂ : ResidueMask),
        r.val = phaseModelRootOrder p₁ ∧
        (ρ.val = ν₁ ∨ ρ.val = ν₂) ∧
        ((∀ t η, s₁ ≠ .fixed t η ∧ s₂ ≠ .fixed t η) ∨ ρ.val = fixedNoise) ∧
        RepresentsRadialMask M₁ B₁ a₁ ℓ₁ (localFactor χ₁ w₁) ∧
        RepresentsRadialMask M₂ B₂ a₂ ℓ₂ (localFactor χ₂ w₂) ∧
        maskLaw M₁ r ρ s₁.degree (complexTopLaw s₁) =
          complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₁) ∧
        maskLaw M₂ r ρ s₂.degree (complexTopLaw s₂) =
          complexModelLaw (.nonzero B₂ a₂ ℓ₂ p₂)) ∧
      s₁.degree = s₂.degree ∧
      (∀ p ∉ B₁, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) ∧
      let k := s₁.degree
      let Ξ := comparisonPhases B₁ k χ₁ χ₂ w₁ w₂
      let m := (comparisonPhases B₁ k χ₁ χ₁ w₁ w₁).ncard
      Ξ.Nonempty ∧ ∀ ξ ∈ Ξ,
        (complexTopLaw s₂).map (fun t => t ^ m) =
          (complexTopLaw s₁).map (fun t => ξ ^ m * t ^ m)

end
end ComplexShiftLimits.FiniteTestNecessitySpec
