import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.UniformLimits

open Filter SingleVariableAnalysis
open scoped Topology

namespace Specs.FourVolumes.AN01

def uniform_limit_of_equicontinuous_dense : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (g : ℕ → Set.Icc a b → ℝ) (E : Set (Set.Icc a b)),
    Dense E →
    (∀ x ∈ E, ∃ l : ℝ, Tendsto (fun n => g n x) atTop (𝓝 l)) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x y : Set.Icc a b),
      |x.val - y.val| < δ → |g n x - g n y| < ε) →
    ∃ f : Set.Icc a b → ℝ, RealUniformConverges g f

end Specs.FourVolumes.AN01
