import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Quadrature
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Quadrature.Spec

def lpObstruction : Prop :=
  ∀ {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (q : Rule n) {a b : ℝ} (h : onInterval μ q a b)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    (∃ i, (∑ j : Fin n, if q.node j = q.node i then q.weight j else 0) ≠ 0) →
    ¬ ∃ L : Lp ℝ p μ →L[ℝ] ℝ, ∀ f : C(Set.Icc a b, ℝ),
      ∀ hf : MemLp (representative h.1 f) p μ,
        L (hf.toLp _) = evaluate q (representative h.1 f)

end JointExpansions.AN13.Quadrature.Spec
