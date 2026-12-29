import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import Mathlib.Analysis.Convex.Cone.Basic

open scoped Pointwise
universe u
namespace A056.Geometry.C01_04Spec

def polarCone_closedCone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), ∃ C : ProperCone ℝ V, polarCone S = (C : Set V)

def dualCone_closedCone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), ∃ C : ProperCone ℝ V, dualCone S = (C : Set V)

def dualCone_eq_neg_polarCone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), dualCone S = -polarCone S

def polarCone_polarCone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), polarCone (polarCone S) = closure (PointedCone.hull ℝ S : Set V)

def dualCone_dualCone : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), dualCone (dualCone S) = closure (PointedCone.hull ℝ S : Set V)

end A056.Geometry.C01_04Spec
