import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskCoset

open MeasureTheory

namespace ComplexShiftLimits.MaskSufficiencySpec

open ShiftSpec ResidueSpec AbstractMaskSpec MaskAdmissibilitySpec

/-- Fixed-top laws agree for every admissible ratio of top coefficients. -/
def frozenMaskLawEqStatement : Prop :=
  ∀ (M₁ M₂ : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t₁ t₂ : Circle),
    t₂ / t₁ ∈ maskLeadingSet k M₁ M₂ →
    frozenMaskLaw M₁ r ρ k t₁ = frozenMaskLaw M₂ r ρ k t₂

/-- A common powered top law, with the cross-coset translation, suffices. -/
def maskLawEqStatement : Prop :=
  ∀ (M₁ M₂ : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ₁ τ₂ : ProbabilityMeasure Circle) (ξ : Circle),
    ξ ∈ maskLeadingSet k M₁ M₂ →
    let m := (maskLeadingSet k M₁ M₁).ncard
    (τ₂ : Measure Circle).map (fun t => t ^ m) =
      (τ₁ : Measure Circle).map (fun t => (ξ * t) ^ m) →
    maskLaw M₁ r ρ k τ₁ = maskLaw M₂ r ρ k τ₂

/-- In the Haar branch only the translated radii affect the observed law. -/
def haarMaskLawEqStatement : Prop :=
  ∀ (M₁ M₂ : ResidueMask) (a : ProfiniteInt),
    (∀ᵐ z ∂residueHaar, M₁.radius z = M₂.radius (z + a)) →
    haarMaskLaw M₁ = haarMaskLaw M₂

end ComplexShiftLimits.MaskSufficiencySpec
