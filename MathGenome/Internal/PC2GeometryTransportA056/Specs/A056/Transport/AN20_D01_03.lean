import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory Set
open scoped ENNReal
namespace A056.OTTransportData.Spec

/-- D01-03. The Hessian is the derivative of the Euclidean gradient.
The inverse only needs C¹ regularity on the image. -/
def branchEquation : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)} {u : E n → ℝ} {T S : E n → E n} {O : Set (E n)},
    Input μ ν f g Λ → Solution μ ν Λ u T S →
    IsOpen O → ContDiffOn ℝ 2 u O →
    let G := gradient u
    ContDiffOn ℝ 1 G O →
    (∃ R : E n → E n, LeftInvOn R G O ∧ ContDiffOn ℝ 1 R (G '' O)) →
    let J := fun x => g (G x) * ENNReal.ofReal (LinearMap.det (fderiv ℝ G x).toLinearMap)
    (∀ᵐ x ∂(euclideanVolume n).restrict O, J x = f x) ∧
    (ContinuousOn f O → ContinuousOn g (G '' O) → EqOn J f O)

end A056.OTTransportData.Spec
