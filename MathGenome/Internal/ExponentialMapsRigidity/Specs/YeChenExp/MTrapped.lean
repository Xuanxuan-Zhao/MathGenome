import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpoint
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNonradial
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter Function MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.MTrapped

open Base (planeArea)
open Exp (f PeriodicPoint)
open MEndpoint (endpointLimitSet)
open MNonradial (IsRadial)

/-- Failure of almost-everywhere accumulation at zero yields a positive-area family
of bounded orbits approaching the endpoint limit set and a forward-trapped set
of positive field area inside an injectivity neighborhood. -/
def exists_trapped_field_set_type : Prop :=
  ∀ (lam : ℂ) (μ : ℂ → ℂ), Standing.Standing_value lam μ →
    (¬ ∀ᵐ x ∂planeArea, ‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f lam)^[j] x)) →
    ∃ (c : ℝ) (N A O : Set ℂ), 0 < c ∧ c < 1 / 4 ∧
      planeArea N = 0 ∧ (f lam) ⁻¹' N = N ∧
      (f lam) ⁻¹' ({x | ‖μ x‖ = 1} \ N) = {x | ‖μ x‖ = 1} \ N ∧
      NullMeasurableSet A planeArea ∧ 0 < planeArea A ∧
      A ⊆ {x | ‖μ x‖ = 1} \ N ∧
      (∀ x ∈ A,
        4 * c < ⨅ j : ℕ, ‖(f lam)^[j] x‖ ∧
        ¬ Tendsto (fun j : ℕ => ‖(f lam)^[j] x‖) atTop atTop ∧
        ¬ IsRadial lam x ∧
        (¬ ∃ m p : ℕ, PeriodicPoint lam p ((f lam)^[m] x)) ∧
        Bornology.IsBounded (range fun j : ℕ => (f lam)^[j] x) ∧
        (∀ w, MapClusterPt w atTop (fun j : ℕ => (f lam)^[j] x) →
          w ∈ endpointLimitSet lam c) ∧
        Tendsto (fun j : ℕ => Metric.infDist ((f lam)^[j] x) (endpointLimitSet lam c))
          atTop (𝓝 0)) ∧
      IsOpen O ∧ Bornology.IsBounded O ∧ endpointLimitSet lam c ⊆ O ∧
      O ⊆ {z | c / 2 < ‖z‖} ∧ InjOn (f lam) O ∧
      0 < planeArea ((⋂ j : ℕ, ((f lam)^[j]) ⁻¹' O) ∩ ({x | ‖μ x‖ = 1} \ N))

end Specs.YeChenExp.MTrapped
