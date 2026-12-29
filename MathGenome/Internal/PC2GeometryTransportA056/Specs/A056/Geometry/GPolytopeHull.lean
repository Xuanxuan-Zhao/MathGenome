import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

open scoped Pointwise
universe u v
namespace A056.Geometry.GPolytopeHullSpec

def nonempty_iff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, P.Nonempty ∧ IsPolytope P ↔
      ∃ S : Set V, S.Finite ∧ S.Nonempty ∧ P = convexHull ℝ S

def affineImage : Prop :=
  ∀ {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (f : V →ᵃ[ℝ] W) {P : Set V}, IsPolytope P → IsPolytope (f '' P)

def sum : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} (s : Finset ι) (P : ι → Set V),
      (∀ i ∈ s, IsPolytope (P i)) → IsPolytope (∑ i ∈ s, P i)

end A056.Geometry.GPolytopeHullSpec
