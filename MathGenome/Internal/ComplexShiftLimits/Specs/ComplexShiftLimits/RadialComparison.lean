import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel

open MeasureTheory

namespace ComplexShiftLimits.RadialComparisonSpec

open ResidueSpec RadialSpec

/-- Compare the radial parts of two nonzero descriptions in any stationary coupling.
The phase parameters enter the radii only through the two real centres. -/
def compareRadiiStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    (B₁ B₂ : Set Nat.Primes) (a₁ : RadialLogWeights B₁) (a₂ : RadialLogWeights B₂)
    (ℓ₁ ℓ₂ : ℝ),
    AdmissibleRadial B₁ a₁ → AdmissibleRadial B₂ a₂ →
    MeasurePreserving T μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    (∀ᵐ x ∂μ, ∀ h : ℤ,
      Real.exp ℓ₁ * radialRadiusPath B₁ a₁ (Z₁ x) h =
        Real.exp ℓ₂ * radialRadiusPath B₂ a₂ (Z₂ x) h) →
    ∃ hB : B₁ = B₂, (hB ▸ a₁) = a₂ ∧ ℓ₁ = ℓ₂ ∧
      ∀ᵐ x ∂μ,
        (∀ p : B₁, residue p.val.val (Z₂ x - Z₁ x) = 0) ∧
        (∀ p : {p : Nat.Primes // p ∉ B₁}, a₁ p ≠ 0 →
          (Z₂ x - Z₁ x) p.val = 0)

/-- In the independent Haar branch the radial data suffice for equality of laws. -/
def haarLawOfEqualRadialDataStatement : Prop :=
  ∀ (B₁ B₂ : Set Nat.Primes) (a₁ : RadialLogWeights B₁) (a₂ : RadialLogWeights B₂)
    (ℓ₁ ℓ₂ : ℝ) (hB : B₁ = B₂), (hB ▸ a₁) = a₂ → ℓ₁ = ℓ₂ →
    ComplexModelSpec.complexModelLaw (.nonzero B₁ a₁ ℓ₁ .haar) =
      ComplexModelSpec.complexModelLaw (.nonzero B₂ a₂ ℓ₂ .haar)

end ComplexShiftLimits.RadialComparisonSpec
