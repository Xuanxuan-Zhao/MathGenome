import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanData

open Filter Topology
open scoped RealInnerProductSpace
universe u v
namespace A056.Geometry.GFanApproxSpec

def summand : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q R U : ConvexBody V), IsSimplePolytope (U : Set V) →
    (∀ x ∈ (U : Set V).extremePoints ℝ, ∃ y ∈ ((Q + R : ConvexBody V) : Set V).extremePoints ℝ,
      normalCone (U : Set V) x ⊆ normalCone ((Q + R : ConvexBody V) : Set V) y) →
    (∀ x ∈ (U : Set V).extremePoints ℝ, ∃ q ∈ Q,
      ∀ w ∈ normalCone (U : Set V) x, bodySupport Q w = ⟪w,q⟫) ∧
    ∀ ε : ℝ, 0 < ε → IsSimplePolytope ((Q + ε • U : ConvexBody V) : Set V) ∧
      SameNormalFan (U : Set V) ((Q + ε • U : ConvexBody V) : Set V)

def simultaneous : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Finite ι] (K : ι → ConvexBody V), 2 ≤ Module.finrank ℝ V →
    ∃ (P : ℕ → ι → ConvexBody V) (U : ℕ → ConvexBody V),
      (∀ m, IsSimplePolytope (U m : Set V) ∧ ∀ i, IsSimplePolytope (P m i : Set V) ∧
        SameNormalFan (U m : Set V) (P m i : Set V)) ∧
      ∀ i, Tendsto (fun m => P m i) atTop (𝓝 (K i))

end A056.Geometry.GFanApproxSpec
