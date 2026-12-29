import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
namespace FourVolumes.EQ02.StripTypes

def bounded_strip : Prop :=
  ∀ {f : ℝ → ℝ → ℝ} {a b s ξ M : ℝ},
    a < b → s ∈ Icc a b →
    ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) →
    (∀ p ∈ (Icc a b ×ˢ (univ : Set ℝ)), ‖f p.1 p.2‖ ≤ M) →
    ∃ x, ClassicalIVP (Icc a b ×ˢ univ) f (Icc a b) x s ξ

end FourVolumes.EQ02.StripTypes
