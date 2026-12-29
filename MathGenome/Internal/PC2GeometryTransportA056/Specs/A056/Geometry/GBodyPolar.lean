import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GNearest
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped RealInnerProductSpace
open Metric
universe u
namespace A056.Geometry.GBodyPolarSpec

def diamondPolar_antitone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K L : Set V}, K ⊆ L → diamondPolar L ⊆ diamondPolar K

def diamondPolar_bounds : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {r R : ℝ}, 0 < r → r ≤ R →
    closedBall 0 r ⊆ K → K ⊆ closedBall 0 R →
    closedBall 0 R⁻¹ ⊆ diamondPolar K ∧ diamondPolar K ⊆ closedBall 0 r⁻¹

def diamondPolar_body : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V}, IsCompact K → Convex ℝ K → (0 : V) ∈ interior K →
    (∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ closedBall 0 r ⊆ K ∧ K ⊆ closedBall 0 R) ∧
    IsClosed (diamondPolar K) ∧ Convex ℝ (diamondPolar K) ∧
    IsCompact (diamondPolar K) ∧ (0 : V) ∈ interior (diamondPolar K) ∧
    diamondPolar (diamondPolar K) = K

def diamondPolar_image : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V ≃ₗ[ℝ] V) (K : Set V),
    diamondPolar (T '' K) = (LinearMap.adjoint T.symm.toLinearMap) '' diamondPolar K

end A056.Geometry.GBodyPolarSpec
