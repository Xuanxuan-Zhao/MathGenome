import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets
import Mathlib.Order.Cover

universe u
namespace A056.Geometry.C02_06Spec
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def lattice : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, IsPolyhedron P → P.Nonempty →
    {F | IsFace P F}.Finite ∧ IsFace P ∅ ∧ IsFace P P ∧
    ∀ F G, IsFace P F → IsFace P G →
      IsFace P (F ∩ G) ∧
      ∃ H, IsFace P H ∧ F ∪ G ⊆ H ∧ ∀ K, IsFace P K → F ∪ G ⊆ K → H ⊆ K

def facets : Prop := GFacetsSpec.facet_bijection.{u}

/-- Exactly the attainable lengths of saturated chains from the empty face. -/
def ranks : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, IsPolyhedron P → P.Nonempty →
    ∀ (F : {S // IsFace P S}) (n : ℕ),
    (∃ c : ℕ → {S // IsFace P S}, (c 0).val = ∅ ∧ c n = F ∧
      ∀ i < n, c i ⋖ c (i+1)) ↔
    (F.val = ∅ ∧ n = 0) ∨ (F.val.Nonempty ∧
      n = affineDim F.val - Module.finrank ℝ (Submodule.span ℝ (lineality P)) + 1 ∧
      (IsPolytope P → n = affineDim F.val + 1))

end A056.Geometry.C02_06Spec
