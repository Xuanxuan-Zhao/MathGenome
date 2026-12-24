import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Filter Set Metric
open scoped Topology
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)

namespace Specs.YeChenExp.MNoClusterFiberPropagation

/-- Lifts of two points in a common half-disk can be chosen with uniformly
comparable distances to a point outside the covering domain. -/
def lift_near_boundary_type : Prop :=
  ∀ {W X : Set ℂ} {H : ℂ → ℂ} {p x : ℂ} {R : ℝ},
    PlaneHolomorphicCover W X H → p ∉ W → 0 < R → ball x R ⊆ X →
    ∃ K : ℝ, 0 < K ∧
      ∀ y ∈ ball x (R / 2), ∀ y' ∈ ball x (R / 2), ∀ z ∈ W, H z = y →
        ∃ z' ∈ W, H z' = y' ∧ dist z' p ≤ K * dist z p

/-- A cluster value in the base forces every fiber to accumulate at the
same point outside the covering domain. -/
def covering_fibers_approach_boundary_type : Prop :=
  ∀ {W X : Set ℂ} {H : ℂ → ℂ} {p w : ℂ},
    IsConnected W → PlaneHolomorphicCover W X H → p ∉ W → w ∈ X →
    ∀ s : ℕ → ℂ, (∀ n, s n ∈ W) →
      Tendsto s atTop (𝓝 p) → Tendsto (H ∘ s) atTop (𝓝 w) →
      ∀ v ∈ X, ∀ ε : ℝ, 0 < ε → ∃ z ∈ W, H z = v ∧ dist z p < ε

/-- If the image of the intersection with an open set omits a point of the
base, no point of the base is a cluster value at a boundary point in that open set. -/
def no_cluster_of_omitted_value_type : Prop :=
  ∀ {W X A : Set ℂ} {H : ℂ → ℂ} {v : ℂ},
    IsOpen W → IsConnected W → PlaneHolomorphicCover W X H → IsOpen A →
    v ∈ X → v ∉ H '' (W ∩ A) →
    ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ s : ℕ → ℂ,
      (∀ n, s n ∈ W) → Tendsto s atTop (𝓝 p) →
      ¬ Tendsto (H ∘ s) atTop (𝓝 w)

end Specs.YeChenExp.MNoClusterFiberPropagation
