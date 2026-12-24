import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakLevel
import Mathlib.Analysis.Complex.Basic

noncomputable section

open MeasureTheory Set Topology

namespace Specs.YeChenExp.HomeomorphismDerivative

/-- The classical real differential agrees almost everywhere with the weak
Cartesian columns of a planar Sobolev homeomorphism. -/
def ae_homeomorphism_hasFDerivAt_type : Prop :=
  ∀ {U : Set ℂ} {f dx dy : ℂ → ℂ},
    IsOpenEmbedding (fun z : U => f z) →
    WeakData.HasWeakGradientOn U f dx dy →
    ∀ᵐ z ∂Base.planeArea.restrict U,
      HasFDerivAt f (Complex.reCLM.smulRight (dx z) + Complex.imCLM.smulRight (dy z)) z

/-- At a point of classical differentiability, positive local winding implies
a nonnegative real Jacobian. The winding condition is in the same coordinates
as the source and target differentials. -/
def jac_nonneg_of_positive_winding_type : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ},
    IsOpen U → z ∈ U → ContinuousOn f U → DifferentiableAt ℝ f z →
    (∃ R > (0 : ℝ), Metric.closedBall z R ⊆ U ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        WeakData.HasPositiveUnitWinding (fun t =>
          f (z + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) - f z)) →
    0 ≤ Base.Jac f z

end Specs.YeChenExp.HomeomorphismDerivative
