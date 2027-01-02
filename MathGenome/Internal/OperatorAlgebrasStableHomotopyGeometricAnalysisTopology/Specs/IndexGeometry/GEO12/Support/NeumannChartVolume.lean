import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannCharts

open MeasureTheory ExpandedFA.Sobolev ExpandedFA.Distributions
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal

namespace IndexGeometry.GEO12.Neumann.Localization

def ChartVolume : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
  ∀ (δ B : ℝ), 0 < δ → 1 ≤ B → ∀ χ : X → ℝ,
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b g U Φ, Patch b g δ B χ U Φ →
  ∀ R : ℝ, 0 ≤ R → ∀ (z : S ball 2 2) (f : Lp ℝ p μ), ‖f‖ ≤ R →
    (∀ α, (∑ j, natIndex α j) ≤ 1 → eLpNorm (z.val α) p μ ≤ ENNReal.ofReal R) →
    (∀ᵐ x ∂μ, -(∑ i, ∑ j, density g x * g i j x * z.val (hidx j i) x) = f x) →
    ∃ (u : S (Ω b) 2 2) (e : I × I → Lp ℝ ∞ (ν b)) (F : Lp ℝ p (ν b)),
      Localized b χ Φ z u ∧ (∀ k, ‖e k‖ ≤ δ) ∧ ‖F‖ ≤ C * R ∧
      (∀ᵐ y ∂ν b, -(∑ j, u.val (hidx j j) y) -
        ∑ k : I × I, e k y * u.val (hidx k.1 k.2) y = F y) ∧
      ∀ H : ℝ, 0 ≤ H →
        (∀ α, (∑ j, natIndex α j) = 2 → eLpNorm (u.val α) p (ν b) ≤ ENNReal.ofReal H) →
        ∀ α, (∑ j, natIndex α j) = 2 →
          eLpNorm (z.val α) p (μ.restrict U) ≤ ENNReal.ofReal (C * (R + H))

end IndexGeometry.GEO12.Neumann.Localization
