import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Filter Set
open scoped Asymptotics Topology

namespace Specs.YeChenExp.MThreeMetric

open Exp MThreeData Geometry

/-- The fixed-scale behavior of the logarithmic density ratio in the comparison argument. -/
def threeMarked_metricEnds_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData},
    Admissible c l s →
    ∀ᶠ k in l,
      let U := X c (s k)
      let V := Y c (s k)
      let u := fun z => Real.log (hyperbolicDensity U z / hyperbolicDensity V z)
      (∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ U ∩ V, R < ‖z‖ → u z < M) ∧
      (∀ p ∈ U \ V, Tendsto u (𝓝[V] p) atBot) ∧
      (∀ p, p ∉ U → p ∉ V → ∃ M : ℝ, ∀ᶠ z in 𝓝[U ∩ V] p, u z ≤ M)

/-- Equation (8.8), including both barriers in the comparison region. -/
def threeMarked_metricComparison_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ},
    Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
    ∀ᶠ k in l, ∀ z ∈ Y c (s k), d (s k) ≤ ‖z‖ → h c (s k) - 2 * A k ≤ z.re →
      hyperbolicDensity (X c (s k)) z ≤ hyperbolicDensity (Y c (s k)) z

end Specs.YeChenExp.MThreeMetric
