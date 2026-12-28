import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Moreau
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.EnvelopeGradient

namespace FourVolumeAnalysis.AN17
universe u

theorem proximalObjective_eq : Specs.proximalObjective_eq.{u} := by
  intro H _ _ f μ x y
  rw [norm_sub_rev x y]
  rfl

/-- Envelope conclusions of Theorem 9.1 for every positive step size. -/
theorem moreauEnvelope_regular : Specs.moreauEnvelope_regular.{u} := by
  intro H _ _ _ f hp hc hl μ hμ
  exact ⟨VariationalNotes.ConvexAnalysis.realMoreauEnvelope_coe f hp hc hl μ hμ,
    VariationalNotes.ConvexAnalysis.realMoreauEnvelope_convex f hp hc hl μ hμ,
    VariationalNotes.ConvexAnalysis.realMoreauEnvelope_hasFDerivAt f hp hc hl μ hμ,
    VariationalNotes.ConvexAnalysis.moreauGradient_lipschitz f hp hc hl μ hμ⟩

end FourVolumeAnalysis.AN17
