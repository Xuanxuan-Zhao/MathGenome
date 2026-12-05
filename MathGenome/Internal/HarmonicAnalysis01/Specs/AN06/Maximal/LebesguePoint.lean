import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The centered Lebesgue point condition in AN-06, Theorem 1.7. -/

open Filter MeasureTheory
open scoped Topology

namespace Specs.AN06.Maximal

universe u

def lebesguePointType : Type (u + 1) :=
  ∀ {d : ℕ} [NeZero d] {F : Type u} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F) (_hf : LocallyIntegrable f volume),
    Fourier.Euclidean d → Prop

/-- The mean oscillation uses the value of the given representative at the center. -/
def IsLebesguePoint : lebesguePointType.{u} := fun f _ x =>
  Tendsto
    (fun r : ℝ => (volume.real (Metric.ball x r))⁻¹ *
      ∫ y in Metric.ball x r, ‖f y - f x‖ ∂volume)
    (𝓝[>] (0 : ℝ)) (𝓝 0)

end Specs.AN06.Maximal
