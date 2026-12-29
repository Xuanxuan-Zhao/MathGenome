import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls

universe u
namespace A056.Geometry.C01_05Spec

def conicHull_independent : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V) (x : V), x ∈ PointedCone.hull ℝ S → x ≠ 0 →
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y • y) = x ∧
      LinearIndepOn ℝ id (↑t : Set V) ∧ t.card ≤ Module.finrank ℝ (Submodule.span ℝ S)

def isClosed_conicHull : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), S.Finite → IsClosed (PointedCone.hull ℝ S : Set V)

end A056.Geometry.C01_05Spec
