import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.WeakComparison

open MeasureTheory P201Specs
open scoped ENNReal Matrix.Norms.Elementwise

namespace Specs.Geo0701.HarmonicReplacement

/-- The homogeneous replacement on a coordinate ball in the affine space
determined by an ordered, nonzero boundary datum in Sobolev form. -/
def ExistsReplacementStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (p : Space n) (r : ℝ), 0 < r →
    let Ω : Domain n := ⟨Metric.ball p r, Metric.isOpen_ball⟩
    ∀ (A : Dirichlet.MatrixField n), MemLp A ∞ (domainMeasure Ω) →
      ∀ lam : ℝ, 0 < lam → Dirichlet.Elliptic Ω A lam → Dirichlet.Symmetric Ω A →
        ∀ (u w : H ℝ Ω 1),
          WeakComparison.Supersolution Ω A (fun _ => 0) (fun _ => 0) u →
          w ∉ hZeroSubmodule ℝ Ω →
          (∀ᵐ x ∂domainMeasure Ω, 0 ≤ hUnderlying Ω 1 w x ∧
            hUnderlying Ω 1 w x ≤ hUnderlying Ω 1 u x) →
          ∃ (h : H ℝ Ω 1) (z : H10 ℝ Ω),
            h = w + z.val ∧
            InteriorH2.WeakEquation Ω (fun x => Dirichlet.matrixOperator (A x)) h
              (fun _ => 0) ∧
            (∀ᵐ x ∂domainMeasure Ω, 0 ≤ hUnderlying Ω 1 h x ∧
              hUnderlying Ω 1 h x ≤ hUnderlying Ω 1 u x) ∧
            h ≠ 0

end Specs.Geo0701.HarmonicReplacement
