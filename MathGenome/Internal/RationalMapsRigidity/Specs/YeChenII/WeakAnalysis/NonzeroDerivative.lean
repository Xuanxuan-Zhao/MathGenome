import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.SmoothResolvent
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcbeurling

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace YeChenII.NonzeroDerivativeSpec

open DiskSpec QcSpec CauchyKernelSpec MultiplierL2Spec ResolventSpec

/-- An inverse-radius estimate outside a disk. -/
def Decays (f : ℂ → ℂ) : Prop :=
  ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ z : ℂ, R < ‖z‖ → ‖f z‖ ≤ C / ‖z‖

/-- The two smooth Cauchy potentials for the coefficient and its complex
derivative yield a normalized solution with positive real Jacobian. -/
def smooth_principal_derivative_type : Prop :=
  ∀ (β : ℂ → ℂ) (k : ℝ), ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ z, ‖β z‖ ≤ k) → k < 1 →
    ∃ (u u₂ : PlaneL2) (f f₂ H w : ℂ → ℂ),
      Solves beurling β β u ∧ Solves beurling (planeDz β) β u₂ ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f₂ ∧
      HasCompactSupport f ∧ HasCompactSupport f₂ ∧
      f =ᵐ[planeArea] u ∧ f₂ =ᵐ[planeArea] u₂ ∧
      H = (fun z => z + transform f z) ∧ w = transform f₂ ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ w ∧
      (∀ z, planeDbar H z = β z * planeDz H z) ∧
      (∀ z, planeDbar w z - β z * planeDz w z = planeDz β z) ∧
      Decays (fun z => H z - z) ∧
      (let Q := fun z => Complex.exp (-w z) * planeDz H z - 1
       (∀ z, planeDbar Q z = β z * planeDz Q z) ∧
       (∃ R > (0 : ℝ), DifferentiableOn ℂ Q {z | R < ‖z‖}) ∧
       Decays Q ∧ Q = 0) ∧
      (∀ z, planeDz H z = Complex.exp (w z)) ∧
      ∀ z, 0 < (fderiv ℝ H z).det ∧
        (fderiv ℝ H z).det = (1 - ‖β z‖ ^ 2) * ‖planeDz H z‖ ^ 2

end YeChenII.NonzeroDerivativeSpec
