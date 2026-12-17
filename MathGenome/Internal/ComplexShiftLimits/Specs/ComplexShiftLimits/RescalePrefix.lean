import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EndpointAction

open Filter
open scoped Topology

namespace ComplexShiftLimits.RescalePrefixSpec

open ShiftSpec ComplexModelSpec EndpointActionSpec

/-- The shorter-prefix conclusion, including the zero law. A sequence of
positive integral endpoints may have any ratio tending to the stated value. -/
def shorterPrefixStatement : Prop :=
  ∀ (f : Positive → ℂ) (N M : ℕ → Positive) (X : ProcessLaw ℂ) (c : ℝ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    0 < c → c ≤ 1 →
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c) →
    ∃ hX : X ∈ ComplexModelLaws,
      IsOrdinaryShiftLimitAlong f M (endpointAction c ⟨X, hX⟩).val

/-- Extension to larger prefixes for a nonzero finite original limit. -/
def longerPrefixStatement : Prop :=
  ∀ (f : Positive → ℂ) (N M : ℕ → Positive) (X : ProcessLaw ℂ) (c : ℝ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ zeroComplexLaw → 1 < c →
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c) →
    ∃ hX : X ∈ ComplexModelLaws,
      IsOrdinaryShiftLimitAlong f M (endpointAction c ⟨X, hX⟩).val

end ComplexShiftLimits.RescalePrefixSpec
