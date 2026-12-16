import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LocalInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInversePeriodic

namespace ShiftLimits.LocalInverse

theorem chosenPairBounds.{u, v} : LocalInverseSpec.chosenPairBoundsStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨X₀, H₀, Q, D, C, hX₀, hH₀, hQ, hD, hC, bounds⟩ :=
    OrdinaryV89.SharpPair.chosenPairBounds B F hF η hη
  refine ⟨X₀, H₀, Q, D, C, hX₀, hH₀, hQ, hD, hC, ?_⟩
  intro X H f a hX hH hHX hf hmult hchoice hbias
  exact bounds X H f a hX hH hHX hf
    ((OrdinaryV89.multiplicative_dichotomy f).mpr hmult) hchoice hbias

/-- The upstream proof uses the chosen pair for the model Euler product and
for the long-twist bound on the simultaneous approximation remainder. -/
theorem originalTwist.{u, v} : LocalInverseSpec.originalTwistStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc, inverse⟩ :=
    OrdinaryV89.LocalInverse.originalTwist B F hF η hη
  refine ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc, ?_⟩
  intro X H f hX hH hHX hf hmult hbias
  obtain ⟨ξ, τ, hcond, hdist, hheight, hodd, hfull⟩ :=
    inverse X H f hX hH hHX hf ((OrdinaryV89.multiplicative_dichotomy f).mpr hmult) hbias
  exact ⟨ξ, τ, hcond, hdist, hheight, hodd, fun hcomplete => hfull hcomplete.2⟩

theorem periodicTwist.{u, v} : LocalInverseSpec.periodicTwistStatement.{u, v} := by
  intro N k d M B F hF w hw η hη
  obtain ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc, inverse⟩ :=
    OrdinaryV89.LocalInversePeriodic.periodicTwist B F hF w hw η hη
  refine ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc, ?_⟩
  intro X H f hX hH hHX hf hmult hbias
  obtain ⟨ξ, τ, hcond, hdist, hheight, hodd, hfull⟩ :=
    inverse X H f hX hH hHX hf ((OrdinaryV89.multiplicative_dichotomy f).mpr hmult) hbias
  exact ⟨ξ, τ, hcond, hdist, hheight, hodd, fun hcomplete => hfull hcomplete.2⟩

end ShiftLimits.LocalInverse
