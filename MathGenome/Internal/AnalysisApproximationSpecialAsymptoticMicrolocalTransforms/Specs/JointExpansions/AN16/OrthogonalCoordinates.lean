import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberVolume
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff ENNReal
namespace JointExpansions.AN16.OrthogonalCoordinates.Expected

-- A fixed model fiber perp c, with a jointly smooth ambient extension.
-- The same ambient formula gives both directions of the chart.
def frame : Prop :=
  ∀ {n : ℕ} (c : Direction n), ∃ F : E n × E n → E n,
    ContDiffOn ℝ ∞ F {p | p.1 + c.val ≠ 0} ∧
    Measurable (fun p : (↥(Metric.ball c 2)) × E n => F (p.1.val.val, p.2)) ∧
    ∀ v ∈ Metric.ball c 2, ∃ A : E n ≃ₗᵢ[ℝ] E n,
      A c.val = v.val ∧ (∀ x, F (v.val, x) = A x) ∧ Function.Involutive A ∧
      ∃ e : perp c ≃ₗᵢ[ℝ] perp v, ∀ y, (e y).val = A y.val

def cover : Prop :=
  ∀ n : ℕ, ∃ s : Finset (Direction n),
    (∀ v : Direction n, ∃ c ∈ s, v ∈ Metric.ball c 1) ∧
    ∀ c ∈ s, IsCompact (closure (Metric.ball c 1)) ∧
      closure (Metric.ball c 1) ⊆ Metric.ball c 2

def integrals : Prop :=
  ∀ {m n : ℕ} {V : Submodule ℝ (E m)} (v : Direction n)
    (e : V ≃ₗᵢ[ℝ] perp v),
    (∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : perp v → B),
      (∫ x, f (e x) ∂subspaceVolume V) = ∫ y, f y ∂subspaceVolume (perp v)) ∧
    ∀ f : perp v → ℝ≥0∞,
      (∫⁻ x, f (e x) ∂subspaceVolume V) = ∫⁻ y, f y ∂subspaceVolume (perp v)

end JointExpansions.AN16.OrthogonalCoordinates.Expected
