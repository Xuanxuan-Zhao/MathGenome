import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_07
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Metric D13Unified
namespace FourVolumes.EQ02
universe u

/-- Chetaev's criterion, with the strict test as an alternative hypothesis.
The common radius may be shrunk to meet all the local conditions. -/
def chetaevSpec : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E),
    TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval →
    LocallyLipschitzOn F.domain (F.toODE.eval 0) →
    0 ∈ F.domain → F.toODE.eval 0 0 = 0 →
    ∀ (G : Set E) (V : E → ℝ) (r : ℝ), IsOpen G → 0 ∈ frontier G → 0 < r →
    ContDiffOn ℝ 1 V (G ∩ ball 0 r) →
    ContinuousOn V (closure G ∩ ball 0 r) →
    (∀ x ∈ G ∩ ball 0 r, 0 < V x) →
    (∀ x ∈ frontier G ∩ ball 0 r, V x = 0) →
    let f := F.toODE.eval 0
    ((∀ x ∈ G ∩ ball 0 r, 0 ≤ LyapunovDerivative V f x) ∧
      (¬ ∃ y, CompleteOrbitIn F.domain f
        {x ∈ G ∩ ball 0 r | LyapunovDerivative V f x = 0} y) ∨
      (∀ x ∈ G ∩ ball 0 r, 0 < LyapunovDerivative V f x)) →
    ¬ StableAt F.toODE.domain F.toODE.eval 0

end FourVolumes.EQ02
