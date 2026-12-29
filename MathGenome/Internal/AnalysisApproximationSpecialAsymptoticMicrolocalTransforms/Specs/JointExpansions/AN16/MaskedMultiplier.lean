import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform

noncomputable section
open MeasureTheory JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces)
namespace JointExpansions.AN16.MaskedMultiplier

variable {n : ℕ}

def normal (a : Direction n → ℂ) (f : E n → ℂ) :=
  backprojection (fun v s => (↑(‖a v‖ ^ 2) : ℂ) * R f v s)

def symbol (a : Direction n → ℂ) (ξ : E n) : ℂ :=
  if h : ξ ≠ 0 then
    let v := (homeomorphUnitSphereProd (E n) ⟨ξ, h⟩).1
    (2 * (Real.pi : ℂ)) ^ (n-1) * (↑((‖ξ‖ ^ (n-1))⁻¹) : ℂ) *
      (↑(‖a v‖ ^ 2) + ↑(‖a ⟨-v.val, by simp⟩‖ ^ 2))
  else 0

def Expected.identity : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ a : Direction n → ℂ, Continuous a →
    LocallyIntegrable (symbol a) volume ∧
    ∀ f : SchwartzMap (E n) ℂ,
      Integrable (fun ξ => symbol a ξ * fourier f ξ) ∧
      ∃ u : Tempered n, Induces u (normal a f) ∧
        Induces (fourierDual u) (fun ξ => symbol a ξ * fourier f ξ)

end JointExpansions.AN16.MaskedMultiplier
