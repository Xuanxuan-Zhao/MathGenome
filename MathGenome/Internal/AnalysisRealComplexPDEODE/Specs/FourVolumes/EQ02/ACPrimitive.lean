import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_02

open Set MeasureTheory FourVolumes.EQ02

namespace Specs.FourVolumes.EQ02.ACPrimitive
universe u

def iff_integralType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    LocalCaratheodory U f → OrdConnected I → GraphIn U I x → s ∈ I →
    ((LocallyACOn I x ∧ (∀ᵐ t ∂volume.restrict I, HasDerivAt x (f t (x t)) t) ∧ x s = ξ) ↔
      ContinuousOn x I ∧ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r))

def rebaseType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    ACSolution U f I x → ∀ s ∈ I, IntegralSolutionAt U f I x s

def joinType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    ACSolution U f I x → ACSolution U f J y → I ∩ J = {s} → x s = y s →
    ∃ z : ℝ → E, EqOn z x I ∧ EqOn z y J ∧ ACSolution U f (I ∪ J) z ∧
      PrimitiveOn (I ∪ J) z (fun t => f t (z t))

end Specs.FourVolumes.EQ02.ACPrimitive
