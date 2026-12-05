import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels

/-! # The two-cancellation case of the (T(1)) criterion -/

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Specs.FourierAN06.Testing

open _root_.FourierAN06.Testing.Reproducing (L2 Kernel IsReproducingPair)

noncomputable section

/-- A compactly supported smooth test as a Lebesgue (L^2) class. -/
private abbrev testToL2 {d : ℕ} (f : Test d) : L2 d :=
  (f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
    f.hasCompactSupport).toLp (f : Euclidean d → ℂ)

/-- Boundedness of the cancellative form, using any normalized reproducing pair. -/
def cancellativeL2BoundType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d), WeakBoundedness T.toTestForm →
    (∀ g : meanZeroTests d, constantTestAction T.toTestForm g = 0) →
    (∀ g : meanZeroTests d, adjointConstantTestAction T.toTestForm g = 0) →
    ∀ {ψ Φ : Kernel d}, IsReproducingPair ψ Φ →
      ∃ C : ℝ≥0, ∀ f g : Test d, ‖T f g‖ ≤ (C : ℝ) * ‖testToL2 f‖ * ‖testToL2 g‖

/-- The unique bounded linear extension, with the pairing linear in the input.
Mathlib's complex inner product is linear in its second argument. -/
def cancellativeL2ExtensionType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d), WeakBoundedness T.toTestForm →
    (∀ g : meanZeroTests d, constantTestAction T.toTestForm g = 0) →
    (∀ g : meanZeroTests d, adjointConstantTestAction T.toTestForm g = 0) →
    ∃! A : L2 d →L[ℂ] L2 d, ∀ f g : Test d, ⟪testToL2 g, A (testToL2 f)⟫_ℂ = T f g

end

end Specs.FourierAN06.Testing
