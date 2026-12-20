import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ConeAlgebra

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open Specs.Geo0702.Causal.Conventions
open Set
open scoped RealInnerProductSpace

universe u

/-- Lorentz orthonormal coordinates with the time axis pointing into the chosen
future component. The spatial norm is Euclidean. -/
def AdaptedCoordinatesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M),
    ∃ e : TangentSpace S p ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))),
      (∀ x y, g.toPseudoMetric.form p x y =
        -(e x).1 * (e y).1 + ⟪(e x).2, (e y).2⟫) ∧
      (∀ v, v ∈ o.future p ↔ ‖(e v).2‖ < (e v).1) ∧
      (∀ v, v ∈ o.past p ↔ (e v).1 < -‖(e v).2‖) ∧
      (∀ v, v ∈ o.closedFuture p ↔ ‖(e v).2‖ ≤ (e v).1) ∧
      (∀ v, v ∈ @closure _ (fiberTopology S p) (o.past p) ↔
        (e v).1 ≤ -‖(e v).2‖)

def ConeConvexityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M),
    Convex ℝ (o.closedFuture p) ∧
    Convex ℝ (@closure _ (fiberTopology S p) (o.past p)) ∧
    (∀ x ∈ o.future p, ∀ y ∈ o.closedFuture p, x + y ∈ o.future p) ∧
    (∀ x ∈ o.past p, ∀ y ∈ @closure _ (fiberTopology S p) (o.past p),
      x + y ∈ o.past p)

def ReverseCauchySchwarzType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M)
    (x y : TangentSpace S p), x ∈ o.closedFuture p → y ∈ o.closedFuture p →
    Real.sqrt (-g.toPseudoMetric.form p x x) * Real.sqrt (-g.toPseudoMetric.form p y y)
      ≤ -g.toPseudoMetric.form p x y

def ReverseCauchySchwarzEqualityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M)
    (x y : TangentSpace S p), x ∈ o.closedFuture p → y ∈ o.closedFuture p →
    x ≠ 0 → y ≠ 0 →
    (-g.toPseudoMetric.form p x y =
      Real.sqrt (-g.toPseudoMetric.form p x x) * Real.sqrt (-g.toPseudoMetric.form p y y)
      ↔ ∃ r : ℝ, 0 < r ∧ y = r • x)

def TimeDirectionSignType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M) (t v : TangentSpace S p), t ∈ o.future p →
    g.toPseudoMetric.form p v v ≤ 0 →
    (v ∈ o.closedFuture p ↔ g.toPseudoMetric.form p t v ≤ 0) ∧
    (v ∈ @closure _ (fiberTopology S p) (o.past p) ↔ 0 ≤ g.toPseudoMetric.form p t v) ∧
    (v ∈ o.futureCausal p ↔ g.toPseudoMetric.form p t v < 0) ∧
    (v ∈ @closure _ (fiberTopology S p) (o.past p) \ {0} ↔
      0 < g.toPseudoMetric.form p t v)

def TimelikeOrthogonalPositiveType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (p : M) (t v : TangentSpace S p), IsTimelike g.toPseudoMetric t →
    v ≠ 0 → g.toPseudoMetric.form p t v = 0 → 0 < g.toPseudoMetric.form p v v

end Specs.Geo0702.Causal.ConeAlgebra
