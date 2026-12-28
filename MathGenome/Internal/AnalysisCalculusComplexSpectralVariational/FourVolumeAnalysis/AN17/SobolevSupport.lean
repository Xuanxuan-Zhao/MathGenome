import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevSupport
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.FourierSobolev.P102.Trace.OrdinaryTrace

open VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Sobolev

/-- Each coordinate has the same compact support bound. The scalar result
uses zeroExtension_compact and interior mollification, and the coordinate
equivalence transports the resulting closures to the full graph norm. -/
theorem mem_zero_of_compact_support : Spec.CompactSupportZero := by
  intro d m Ω p u K hK hΩ hu
  rw [zero_mem_iff_coordinates]
  intro i
  apply P102.Trace.Ordinary.mem_sobolevZero_of_compactSupport
    (show p.ennreal ≠ ⊤ from ENNReal.ofReal_ne_top)
  change P102.U4.HasCompactSupportIn (P102.U4.sobolevUnderlying (toCoordinates Ω p u i))
  rw [toCoordinates_value]
  refine ⟨⟨K, hK⟩, hΩ, ?_⟩
  filter_upwards [hu, coordinateLp_ae Ω p i (value Ω m p u)] with x hx hi hxK
  rw [hi, hx hxK]
  rfl

end FourVolumeAnalysis.AN17.Sobolev
