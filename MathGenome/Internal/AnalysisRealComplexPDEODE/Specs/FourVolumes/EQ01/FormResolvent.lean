import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm

namespace FourVolumes.EQ01.FormResolvent.Spec
open Forms.Spec Triple.Spec OperatorForm.Spec
universe u v w

/-- Hilbert dissipativity, domain density and the two-sided inverse given by
the shifted variational problem in the proof of EQ01-D02-01. -/
def formResolventType : Prop :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (α ω : ℝ),
    0 < α → (∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v) + ω * ‖i.val v‖ ^ 2) →
    let B := part i a
    (∀ x : B.domain, RCLike.re (paperInner 𝕜 (-(B x + (ω : 𝕜) • (x : H))) (x : H)) ≤ 0) ∧
    Dense (B.domain : Set H) ∧
    ∀ r : ℝ, 0 < r →
      let L : B.domain → H := fun x => B x + ((ω + r : ℝ) : 𝕜) • (x : H)
      ∃ R : H → B.domain, Function.LeftInverse R L ∧ Function.RightInverse R L ∧
        ∀ h, ∃ v, i.val v = (R h : H) ∧ shiftedForm i a (ω + r) v = j i h

end FourVolumes.EQ01.FormResolvent.Spec
