import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzEmbeddings
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzPairing
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.WeakLorentzBanach
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Lorentz

/-! Lorentz embeddings, pairing, and the weak norm. -/

namespace AN06.Interpolation

universe u v

private theorem weakNormFormula : LorentzSpec.WeakNormFormula.{u, v} := by
  intro X E _ _ μ p p' f hp
  unfold WeakLorentzBanachSpec.normValue
  rw [one_div, hp.inv_sub_one]

/-- The full Lorentz proposition, including the weak and infinite-primary
endpoint conventions. -/
theorem lorentz : LorentzSpec.Lorentz.{u, v} :=
  ⟨@lorentzSize_self_eq_eLpNorm,
    @memLp_iff_lorentzSize_self_lt_top,
    @lorentzSize_le_of_secondary_le,
    @lorentzSize_lt_top_of_secondary_le,
    @lorentz_pairing,
    weakNormFormula,
    weakLorentzNorm_comparison,
    weakLorentz_banach,
    weakLorentzNorm_zero_measure,
    @lorentzSize_top_eq_weakSize,
    @lorentzEndpointSize_eq_eLpNorm,
    @antitone_rearrangement,
    @rearrangement_rightContinuous⟩

end AN06.Interpolation
