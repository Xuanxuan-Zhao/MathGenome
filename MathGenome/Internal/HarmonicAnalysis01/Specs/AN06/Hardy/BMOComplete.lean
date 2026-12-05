import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOData

/-! Banach completeness in AN-06, Theorem 3.2. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Hardy

noncomputable section

open Specs.AN06.Fourier (Euclidean)

/-- The canonical normed complex quotient is complete, with the ball
oscillation norm and the operations induced by pointwise operations. -/
def bmoBanach : Prop :=
  ∀ d : ℕ, 0 < d →
    CompleteSpace (BMO d) ∧
    (∀ f : BMOFunction d,
      ‖classOf f‖ =
        ⨆ p : Euclidean d × {r : ℝ // 0 < r},
          (volume.real (Metric.ball p.1 p.2.val))⁻¹ *
            ∫ y in Metric.ball p.1 p.2.val, ‖f.val y - ballMean f.val p.1 p.2.val‖) ∧
    (∀ f g : BMOFunction d,
      ∃ h : LocallyIntegrable (f.val + g.val) volume ∧ bmoENorm (f.val + g.val) < ∞,
        classOf ⟨f.val + g.val, h⟩ = classOf f + classOf g) ∧
    (∀ (c : ℂ) (f : BMOFunction d),
      ∃ h : LocallyIntegrable (c • f.val) volume ∧ bmoENorm (c • f.val) < ∞,
        classOf ⟨c • f.val, h⟩ = c • classOf f)

end

end Specs.AN06.Hardy
