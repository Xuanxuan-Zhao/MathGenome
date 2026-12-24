import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMulti
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section

open Set Metric

namespace YeChenII.ClWeightedSpec

open ClParamdefsSpec (ParameterSpace)

abbrev reciprocalMultiplierSum_type := (ℂ → ℂ) → ℂ → ℝ → ℂ

/-- The fixed-point multiplicity is the vanishing order of the fixed-point equation. -/
def reciprocalMultiplierSum : reciprocalMultiplierSum_type := fun G c r => by
  classical
  exact ∑ᶠ z : ℂ, if z ∈ ball c r ∧ G z = z then
    (analyticOrderNatAt (fun w => G w - w) z : ℂ) / deriv G z else 0

/-- The positive boundary integral of the logarithmic derivative weighted by the
reciprocal multiplier. Its value also covers disks with no fixed points. -/
def weightedFixedPointFormula_type : Prop :=
  ∀ {V : Set ℂ} {G : ℂ → ℂ} {c : ℂ} {r : ℝ},
    0 < r → IsOpen V → closedBall c r ⊆ V → DifferentiableOn ℂ G V →
    (∀ z ∈ closedBall c r, deriv G z ≠ 0) →
    (∀ z ∈ sphere c r, G z ≠ z) →
    {z ∈ ball c r | G z = z}.Finite ∧
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun z => (deriv G z - 1) / (deriv G z * (G z - z))) c r =
      reciprocalMultiplierSum G c r

/-- Joint holomorphy in the parameter and the plane coordinate implies holomorphy
of the weighted sum, even at collisions of fixed points. -/
def weightedFixedPointHolomorphic_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {V : Set ℂ}
    {G : ParameterSpace n → ℂ → ℂ} {c : ℂ} {r : ℝ},
    0 < r → IsOpen U → IsOpen V → closedBall c r ⊆ V →
    DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => G p.1 p.2) (U ×ˢ V) →
    (∀ t ∈ U, ∀ z ∈ closedBall c r, deriv (G t) z ≠ 0) →
    (∀ t ∈ U, ∀ z ∈ sphere c r, G t z ≠ z) →
    DifferentiableOn ℂ (fun t => reciprocalMultiplierSum (G t) c r) U

end YeChenII.ClWeightedSpec
