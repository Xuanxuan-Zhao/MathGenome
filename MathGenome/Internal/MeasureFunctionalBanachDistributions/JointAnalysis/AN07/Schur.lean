import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Schur
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Schur

namespace JointAnalysis.AN07.Schur

universe u

theorem schur : Spec.schur.{u} := by
  intro 𝕜 _ x l hx
  apply ExpandedFA.P1.Schur.schur_property 𝕜 x l
  intro f
  have hc := WeakBilin.eval_continuous (topDualPairing 𝕜 (lp (fun _ : ℕ => 𝕜) 1)).flip f
  exact (hc.tendsto (toWeakSpace 𝕜 _ l)).comp hx

end JointAnalysis.AN07.Schur
