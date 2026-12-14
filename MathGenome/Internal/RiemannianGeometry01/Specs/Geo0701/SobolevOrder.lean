import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.WeakComparison

open MeasureTheory P201Specs
open scoped ENNReal Matrix.Norms.Elementwise

namespace Specs.Geo0701.SobolevOrder

/-- Adding an almost everywhere nonpositive H¹ function to an H¹₀ function
leaves its positive part in H¹₀. In particular this applies on coordinate balls. -/
def PositivePartAddMemStatement : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (z : H10 ℝ Ω) (w : H ℝ Ω 1),
    (∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 w x ≤ 0) →
    Truncation.positivePart Ω (z.val + w) ∈ hZeroSubmodule ℝ Ω

/-- Zero-load weak comparison with boundary order expressed by an H¹₀
correction and an almost everywhere nonpositive H¹ function. -/
def ComparisonStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Domain n,
    Bornology.IsBounded (Ω : Set (Space n)) →
    ∀ (A : Dirichlet.MatrixField n), MemLp A ∞ (domainMeasure Ω) →
    ∀ lam : ℝ, 0 < lam → Dirichlet.Elliptic Ω A lam →
    ∀ (u v : H ℝ Ω 1) (z : H10 ℝ Ω) (w : H ℝ Ω 1),
    u - v = z.val + w →
    (∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 w x ≤ 0) →
    WeakComparison.Subsolution Ω A (fun _ => 0) (fun _ => 0) u →
    WeakComparison.Supersolution Ω A (fun _ => 0) (fun _ => 0) v →
    ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 u x ≤ hUnderlying Ω 1 v x

end Specs.Geo0701.SobolevOrder
