import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hilbert.LaxMilgramSolvability

namespace FourVolumes.EQ01.C07_01
open FourVolumes.EQ01.Forms
universe u v

theorem lax_milgram : Spec.LaxMilgram.{u,v} := by
  intro 𝕜 V _ _ _ _ a α hα hc f
  -- Reversing the slots preserves the diagonal and puts the test vector first.
  obtain ⟨x, hx, hnorm, huniq⟩ :=
    ExpandedFA.Hilbert.LaxMilgramSolvability.solvability 𝕜 V (testFirst a) α ⟨hα, hc⟩ f
  refine ⟨x, (equation_iff a x f).mpr hx, ?_, fun y hy =>
    huniq y ((equation_iff a y f).mp hy)⟩
  rwa [div_eq_mul_inv, mul_comm ‖f‖] at hnorm

end FourVolumes.EQ01.C07_01
