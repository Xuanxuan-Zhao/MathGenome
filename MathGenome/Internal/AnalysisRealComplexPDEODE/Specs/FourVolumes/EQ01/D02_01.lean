import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

namespace FourVolumes.EQ01.D02_01.Spec
open Forms.Spec Triple.Spec OperatorForm.Spec ExpandedFA.Semigroups
universe u v w

/-- Equality as partial linear maps specifies the full generator domain. -/
def generationType : Prop :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (α ω : ℝ),
    0 < α → (∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v) + ω * ‖i.val v‖ ^ 2) →
    ∃ S : C0Semigroup 𝕜 H, Evolution.Expected.GeneratorValue S = -(part i a) ∧
      ∀ t, ‖S.operators t‖ ≤ Real.exp (ω * (t : ℝ))

end FourVolumes.EQ01.D02_01.Spec
