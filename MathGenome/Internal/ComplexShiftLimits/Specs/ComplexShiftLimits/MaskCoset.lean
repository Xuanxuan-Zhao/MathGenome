import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskAdmissibility

namespace ComplexShiftLimits.MaskCosetSpec

open AbstractMaskSpec MaskAdmissibilitySpec

/-- The possible leading ratios for self-comparison form a finite circle subgroup. -/
def finiteSelfLeadingSetStatement : Prop :=
  ∀ (k : ℕ) (M : ResidueMask), ∃ H : Subgroup Circle,
    (H : Set Circle) = maskLeadingSet k M M ∧ (H : Set Circle).Finite

/-- A nonempty cross-comparison set is a translate of the common self-comparison set. -/
def leadingSetCosetStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask),
    maskLeadingSet k M₁ M₂ = ∅ ∨
      ∃ t₀ ∈ maskLeadingSet k M₁ M₂,
        maskLeadingSet k M₁ M₁ = maskLeadingSet k M₂ M₂ ∧
        maskLeadingSet k M₁ M₂ = (fun t => t₀ * t) '' maskLeadingSet k M₁ M₁

end ComplexShiftLimits.MaskCosetSpec
