import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.C01_03Spec

def properSeparation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C D : Set V), C.Nonempty → D.Nonempty → Convex ℝ C → Convex ℝ D →
    ((∃ u : V, (∀ c ∈ C, ∀ d ∈ D, ⟪u, d⟫ ≤ ⟪u, c⟫) ∧
      ∃ c ∈ C, ∃ d ∈ D, ⟪u, d⟫ < ⟪u, c⟫) ↔
      Disjoint (intrinsicInterior ℝ C) (intrinsicInterior ℝ D))

def uniformGap : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C D : Set V), C.Nonempty → D.Nonempty → Convex ℝ C → Convex ℝ D →
    Disjoint C D → IsCompact C → IsClosed D →
    ∃ (u : V) (δ : ℝ), 0 < δ ∧ ∀ c ∈ C, ∀ d ∈ D, δ ≤ ⟪u, c⟫ - ⟪u, d⟫

def halfspaceIntersection : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V), S.Nonempty →
    (⋂ (u : V) (_ : u ≠ 0) (a : ℝ) (_ : S ⊆ {x | ⟪u, x⟫ ≤ a}),
      {x | ⟪u, x⟫ ≤ a}) = closure (convexHull ℝ S)

end A056.Geometry.C01_03Spec
