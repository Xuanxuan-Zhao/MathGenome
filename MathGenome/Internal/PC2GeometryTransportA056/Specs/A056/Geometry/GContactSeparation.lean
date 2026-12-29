import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids
import Mathlib.Analysis.InnerProductSpace.Trace

open scoped RealInnerProductSpace
open InnerProductSpace
universe u
namespace A056.Geometry.GContactSeparationSpec

def contactCone_closed : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), IsCompact S → (∀ x ∈ S, ‖x‖ = 1) →
    IsClosed (PointedCone.hull ℝ ((fun x : V => (rankOne ℝ x x, x)) '' S) :
      Set ((V →L[ℝ] V) × V))

def contactSeparation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), IsCompact S → (∀ x ∈ S, ‖x‖ = 1) → ¬ HasMomentDecomposition S →
    ∃ (A : V →ₗ[ℝ] V) (v : V), A.IsSymmetric ∧ 0 < LinearMap.trace ℝ V A ∧
      ∀ x ∈ S, ⟪x, A x⟫ + ⟪v, x⟫ < 0

end A056.Geometry.GContactSeparationSpec
