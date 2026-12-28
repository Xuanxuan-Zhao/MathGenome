import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch03.TrianglePrimitiveCriterion
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Specs.FourVolumeAnalysis.AN04.C01_03
open _root_.D12Complex Metric

/-- The triangle test uses the real convex hull of any three vertices. -/
def goursat_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), HolomorphicOn U f → ZeroTriangleIntegrals U f

def diskPrimitive_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), HolomorphicOn U f →
    ∀ (a : ℂ) (r : ℝ), 0 < r → ball a r ⊆ U →
      ∃ F, HolomorphicOn (ball a r) F ∧ ∀ z ∈ ball a r, deriv F z = f z

def cauchyFormula_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (U : Set ℂ) (f : ℂ → ℂ),
    0 < r → HolomorphicOn U f → closedBall a r ⊆ U →
    ∀ z ∈ ball a r, ∀ n : ℕ, iteratedDeriv n f z =
      (n.factorial : ℂ) / (2 * Real.pi * Complex.I) *
        (CycleDefs.circlePath_value a r).integral (fun w => f w / (w - z) ^ (n + 1))

def cauchyEstimate_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (U : Set ℂ) (f : ℂ → ℂ),
    0 < r → HolomorphicOn U f → closedBall a r ⊆ U →
    ∃ b ∈ sphere a r, (∀ w ∈ sphere a r, ‖f w‖ ≤ ‖f b‖) ∧
      ∀ n : ℕ, ‖iteratedDeriv n f a‖ ≤ (n.factorial : ℝ) / r ^ n * ‖f b‖

def holomorphicDerivatives_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), HolomorphicOn U f → ∀ n : ℕ,
    HolomorphicOn U (iteratedDeriv n f) ∧
      ∀ z ∈ U, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f z) z

def morera_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → ContinuousOn f U →
    ZeroTriangleIntegrals U f → HolomorphicOn U f

end Specs.FourVolumeAnalysis.AN04.C01_03
