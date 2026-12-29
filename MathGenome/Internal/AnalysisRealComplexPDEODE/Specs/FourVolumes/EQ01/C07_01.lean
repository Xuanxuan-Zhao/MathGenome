import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms

namespace FourVolumes.EQ01.C07_01.Spec
open FourVolumes.EQ01.Forms.Spec
universe u v

/-- EQ01-C07-01. The bounded form is itself the operator into the antidual. -/
def LaxMilgram : Prop :=
  ∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] (a : Form 𝕜 V V) (α : ℝ),
    0 < α → (∀ x : V, α * ‖x‖ ^ 2 ≤ RCLike.re (a x x)) →
    ∀ f : Antidual 𝕜 V, ∃ x : V, a x = f ∧ ‖x‖ ≤ α⁻¹ * ‖f‖ ∧
      ∀ y : V, a y = f → y = x

end FourVolumes.EQ01.C07_01.Spec
