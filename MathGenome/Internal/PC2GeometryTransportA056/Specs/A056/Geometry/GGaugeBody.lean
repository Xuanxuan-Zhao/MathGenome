import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_01
import Mathlib.Analysis.Convex.Gauge

open scoped Pointwise RealInnerProductSpace
open Metric
universe u
namespace A056.Geometry.GGaugeBodySpec

def gauge_body : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n)), 0 ∈ interior (K : Set (E n)) →
    (∃ P : ConvexBody (E n), (P : Set (E n)) = diamondPolar K ∧
      gauge (K : Set (E n)) = bodySupport P) ∧
    Continuous (gauge (K : Set (E n))) ∧
    (∀ x y : E n, gauge K (x + y) ≤ gauge K x + gauge K y) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ x : E n, gauge K (a • x) = a * gauge K x) ∧
    (∀ x : E n, 0 ≤ gauge K x ∧ (gauge K x = 0 ↔ x = 0)) ∧
    {x : E n | gauge K x ≤ 1} = (K : Set (E n))

def gauge_norm_iff : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n)), 0 ∈ interior (K : Set (E n)) →
    ((∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (e : X ≃ₗ[ℝ] E n), (∀ x, ‖x‖ = gauge K (e x)) ∧
        e '' closedBall 0 1 = (K : Set (E n))) ↔ (K : Set (E n)) = -(K : Set (E n)))

def gauge_dual : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n)), 0 ∈ interior (K : Set (E n)) →
    (K : Set (E n)) = -(K : Set (E n)) →
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (e : X ≃ₗ[ℝ] E n), (∀ x, ‖x‖ = gauge K (e x)) →
      ∃ D : E n ≃ₗ[ℝ] (X →L[ℝ] ℝ), ∀ y,
        (∀ x, D y x = ⟪e x, y⟫) ∧ ‖D y‖ = gauge (diamondPolar K) y ∧
        gauge (diamondPolar K) y = bodySupport K y

def realize_norm : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    let n := Module.finrank ℝ X
    ∃ (e : X ≃ₗ[ℝ] E n) (K : ConvexBody (E n)),
      0 ∈ interior (K : Set (E n)) ∧ (K : Set (E n)) = -(K : Set (E n)) ∧
      e '' closedBall 0 1 = (K : Set (E n)) ∧ ∀ x, ‖x‖ = gauge K (e x)

end A056.Geometry.GGaugeBodySpec
