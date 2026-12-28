import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Moreau
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_04

namespace FourVolumeAnalysis.AN17
universe u

/-- Theorem 9.1, with the proximal map identified with the AN09 resolvent. -/
theorem subgradient_resolvent_and_envelope :
    Specs.subgradient_resolvent_and_envelope.{u} := by
  intro H _ _ _ f hp hc hl μ hμ
  have hm := (AN09.hilbertSubdifferential_maximal f hp hc hl).1
  have hr := AN09.hilbertSubdifferential_resolvent f hp hc hl μ hμ
  have he : proximalMap f μ = AN09.resolvent (AN09.hilbertSubdifferential f) μ :=
    funext fun x => (hr x).1.symm
  refine ⟨hm, ?_, VariationalNotes.ConvexAnalysis.moreauEnvelope_eq_objective
    f hp hc hl μ hμ, he, ?_, moreauEnvelope_regular f hp hc hl μ hμ⟩
  · intro x p
    rw [he]
    exact (hr x).2 p
  · rw [he]
    exact AN09.resolvent_firm hm hμ

end FourVolumeAnalysis.AN17
