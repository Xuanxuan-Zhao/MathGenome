import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLocalErrorData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Metric Filter
namespace A056.LocalError

def constancySpec : Prop :=
  ∀ {m : ℕ} (B : Disk m) {f : ℕ → E m → ℝ} {b : ℝ}
    {G : ℕ → LocalVectorMeasure B.domain (E m)}
    {M : ℕ → LocalVectorMeasure B.domain (Mat m)},
    Data B.domain f b G M →
    (∀ a r, 0 ≤ r → closedBall a r ⊆ B.domain →
      TendstoInMeasure (volume.restrict (closedBall a r)) f atTop (fun _ => b)) ∧
    ((∀ i, ∀ᵐ x ∂B.measure, ∃ z : ℤ, f i x = z) → ∃ z : ℤ, b = z)

end A056.LocalError
