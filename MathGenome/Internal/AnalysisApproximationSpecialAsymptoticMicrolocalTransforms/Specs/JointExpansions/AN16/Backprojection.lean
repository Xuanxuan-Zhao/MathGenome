import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16

def backprojection {n : ℕ} (g : Direction n → ℝ → ℂ) (x : E n) : ℂ :=
  ∫ v, g v (dot x v.val) ∂surfaceMeasure n

namespace Backprojection.Expected

def formulaType := {n : ℕ} → (Direction n → ℝ → ℂ) → E n → ℂ

def pointwise : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ g : Direction n → ℝ → ℂ,
    Continuous (Function.uncurry g) →
    (∃ C : ℝ, ∀ v s, ‖g v s‖ ≤ C) →
    ∀ x : E n, Integrable (fun v : Direction n => g v (dot x v.val)) (surfaceMeasure n)

def adjoint : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (g : Direction n → ℝ → ℂ),
    uniformSchwartzHyperplane g →
    (∀ x : E n, Integrable (fun v : Direction n => g v (dot x v.val)) (surfaceMeasure n)) ∧
    ContDiff ℝ ∞ (backprojection g) ∧
    Integrable (fun p : Direction n × ℝ => R f p.1 p.2 * conj (g p.1 p.2))
      ((surfaceMeasure n).prod offsetVolume) ∧
    Integrable (fun x => f x * conj (backprojection g x)) (euclideanVolume n) ∧
    hyperplaneIntegral (fun v s => R f v s * conj (g v s)) =
      ∫ x, f x * conj (backprojection g x) ∂euclideanVolume n

end Backprojection.Expected
end JointExpansions.AN16
