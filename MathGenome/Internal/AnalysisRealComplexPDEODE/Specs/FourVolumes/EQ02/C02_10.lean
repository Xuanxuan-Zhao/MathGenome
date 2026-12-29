import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Polygons
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Exp

open Set
namespace FourVolumes.EQ02.Specs
universe u

/-- Uniform error on the whole interval of length b - s. The exact path
uses the integral criterion of C01-01, also meaningful on a singleton. -/
def eulerUniformErrorType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set (ℝ × E)} {f : ℝ → E → E} {M L s b : ℝ}
    (p : PolygonData E s b) {x : ℝ → E},
    fieldValue B f M → eulerValue p f → GraphIn B (Icc s b) p.path →
    GraphIn B (Icc s b) x → ContinuousOn x (Icc s b) →
    (∀ t ∈ Icc s b, x t = p.path s + ∫ r in s..t, f r (x r)) →
    0 ≤ L →
    (∀ t ∈ Icc s b, ∀ y z, (t, y) ∈ B → (t, z) ∈ B → ‖f t y - f t z‖ ≤ L * ‖y - z‖) →
    ∀ t ∈ Icc s b, ‖p.path t - x t‖ ≤
      (b - s) * Real.exp (L * (b - s)) * deltaValue B f M (meshValue p)

def eulerClassicalErrorType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set (ℝ × E)} {f : ℝ → E → E} {M L s b : ℝ}
    (p : PolygonData E s b) {x : ℝ → E},
    fieldValue B f M → eulerValue p f → GraphIn B (Icc s b) p.path →
    ClassicalIVP B f (Icc s b) x s (p.path s) →
    0 ≤ L →
    (∀ t ∈ Icc s b, ∀ y z, (t, y) ∈ B → (t, z) ∈ B → ‖f t y - f t z‖ ≤ L * ‖y - z‖) →
    ∀ t ∈ Icc s b, ‖p.path t - x t‖ ≤
      (b - s) * Real.exp (L * (b - s)) * deltaValue B f M (meshValue p)

end FourVolumes.EQ02.Specs
