import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.Mihlin
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.ResolventSymbol

/-! Uniform Laplacian resolvents (AN06-D03-09). -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Specs.AN06.Multipliers.Resolvent

open Specs.AN06.Fourier (Euclidean L2)
open Specs.AN06.Fourier.Tempered (laplacian regularLp)
open Mihlin (Exponent StrongOperator HasL2Symbol Agrees PairwiseCompatible)

noncomputable section

/-- A compatible family of extensions of the canonical (L^2) multiplier,
with uniform bounds, the distributional inverse equation, and strong
convergence as the parameter tends to zero through positive reals. -/
def uniformLaplacianResolventsType : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∃ (C : Exponent → ℝ≥0) (J₂ : ℝ → L2 d →L[ℂ] L2 d)
      (J : ℝ → ∀ p : Exponent, StrongOperator d p),
      (∀ s : ℝ, 0 < s →
        HasL2Symbol (J₂ s) (symbol s) ∧
        (∀ p, Agrees (J₂ s) p (J s p)) ∧ PairwiseCompatible (J s)) ∧
      ∀ p : Exponent,
        (∀ s : ℝ, 0 < s →
          ‖J s p‖ ≤ (C p : ℝ) ∧
          ‖ContinuousLinearMap.id ℂ _ - J s p‖ ≤ 1 + (C p : ℝ)) ∧
        (∀ (s : ℝ), 0 < s → ∀ f : Lp ℂ p.val (volume : Measure (Euclidean d)),
          regularLp (J s p f) -
            ((s : ℂ) / (2 * (Real.pi : ℂ)) ^ 2) • laplacian d (regularLp (J s p f)) =
            regularLp f) ∧
        ∀ f : Lp ℂ p.val (volume : Measure (Euclidean d)),
          Tendsto (fun s : ℝ => ‖J s p f - f‖) (𝓝[>] 0) (𝓝 0)

end
end Specs.AN06.Multipliers.Resolvent
