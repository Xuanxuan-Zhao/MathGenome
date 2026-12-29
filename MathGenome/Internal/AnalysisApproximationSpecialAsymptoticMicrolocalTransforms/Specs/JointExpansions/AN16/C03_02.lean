import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.EndpointDecay

open MeasureTheory Set
open scoped ContDiff
namespace JointExpansions.AN16

/-- The AC representative includes its right trace at zero.
The derivative representative is prescribed only almost everywhere. -/
def InitialDerivative (f g : ℝ → ℂ) : Prop :=
  (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval f 0 R) ∧
  ∀ᵐ t ∂halfLine, HasDerivAt f (g t) t

namespace Expected
def laplaceDerivative : Prop :=
  ∀ (f g : ℝ → ℂ) (s : ℂ), InitialDerivative f g →
    LaplaceMem s.re 1 f → LaplaceMem s.re 1 g →
    laplace g s = s * laplace f s - f 0

def laplaceHigherDerivative : Prop :=
  ∀ (m : ℕ) (F : ℕ → ℝ → ℂ) (s : ℂ),
    (∀ j < m, InitialDerivative (F j) (F (j+1))) →
    (∀ j ≤ m, LaplaceMem s.re 1 (F j)) →
    laplace (F m) s = s^m * laplace (F 0) s -
      ∑ j ∈ Finset.range m, s^(m-1-j) * F j 0

/-- Whole-line distribution identity evaluated on every complex smooth compact
test. Integrating on the open half-line implements extension by zero. -/
def zeroExtensionDerivative : Prop :=
  ∀ (f g : ℝ → ℂ), InitialDerivative f g →
    ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun t => f t * deriv φ t) halfLine ∧
      Integrable (fun t => g t * φ t) halfLine ∧
      -(∫ t, f t * deriv φ t ∂halfLine) =
        (∫ t, g t * φ t ∂halfLine) + f 0 * φ 0
end Expected
end JointExpansions.AN16
