import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.CircleMaximal

/-! The maximal inequality and almost-everywhere convergence in AN06-C01-12. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The strong maximal estimate for finite exponents and convergence of the ordinary
symmetric Fourier partial sums for every exponent strictly greater than one. -/
def CarlesonHunt : Prop :=
  CircleMaximalBound ∧
    ∀ (p : ℝ≥0∞), 1 < p →
      ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f p AddCircle.haarAddCircle →
        ∀ᵐ x ∂AddCircle.haarAddCircle,
          Tendsto (fun N : ℕ => AN06.Fourier.DirichletSumsSpec.partialSum N f x)
            atTop (𝓝 (f x))

end Specs.FourierAN06.TimeFrequency
