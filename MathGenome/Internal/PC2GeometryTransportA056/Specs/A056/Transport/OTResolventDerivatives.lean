import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTResolvent
import Mathlib.Analysis.InnerProductSpace.Positive

open MeasureTheory
namespace A056.OTPotential.ResolventSpec

/-- The two resolvents have symmetric positive semidefinite differentials
on a common set of full Lebesgue measure. -/
def derivatives : Prop :=
  ∀ {d : ℕ} {t : ℝ}, 0 < t → t < 1 →
    ∀ {u : E d → EReal} {S T : E d → E d},
    (∀ z, (1-t) • S z + t • T z = z) →
    (∀ z, HasGradientAt (conjugate (quadraticPotential (1-t) t u)) (S z) z) →
    (∀ z, HasGradientAt (conjugate (quadraticPotential t (1-t) (conjugate u))) (T z) z) →
    LipschitzWith (Real.toNNReal (1 / (1-t))) S →
    LipschitzWith (Real.toNNReal (1 / t)) T →
    ∀ᵐ z ∂volume, _root_.DifferentiableAt ℝ S z ∧ _root_.DifferentiableAt ℝ T z ∧
      (fderiv ℝ S z).IsPositive ∧ (fderiv ℝ T z).IsPositive ∧
      (1-t) • fderiv ℝ S z + t • fderiv ℝ T z = ContinuousLinearMap.id ℝ (E d)

end A056.OTPotential.ResolventSpec
