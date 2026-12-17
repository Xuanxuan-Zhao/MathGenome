import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.A1Transfer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.Transfer

namespace ArithmeticShiftLaws.A1Transfer

open ComplexShiftLimits.Companion
open Filter

/-- Transfer for the zero-extended arrays, with one extraction for all window scales. -/
theorem transfer : A1TransferSpec.transferStatement := by
  intro k hk h d hh
  obtain ⟨c₀, C₀', hc₀, hC₀', htransfer⟩ := Transfer.transfer k hk h d hh
  refine ⟨c₀, C₀', hc₀, hC₀', ?_⟩
  intro N v α ψ H hlim
  -- Both array predicates constrain only positive inputs and use the same dilation mean.
  have H' : ArrayDataSpec.ArrayHypothesis N v α := H
  -- The correlation definitions agree by unfolding the prefix average and zero extension.
  obtain ⟨φ, γ, L, hφ, hγ, hcorr, hwin, hbridge, K, Bₘ, hchoose⟩ :=
    htransfer N v α ψ H' hlim
  -- At each natural start the signed window uses exactly the upstream block word.
  refine ⟨φ, γ, L, hφ, hγ, hcorr, hwin, hbridge, K, Bₘ, ?_, hchoose⟩
  obtain ⟨_, _, hlow, hupp, _⟩ := hchoose 1 le_rfl
  simpa only [mul_one] using hlow.trans hupp

end ArithmeticShiftLaws.A1Transfer
