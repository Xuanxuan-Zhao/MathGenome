import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDrawing

universe u
namespace A056.GSeparateStrandsSpec

/-- Separation of multiple crossings in the construction for GEO-04 D03.03.
The input allows arbitrarily many edges through the same interior point. -/
def separateStrands : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    (∀ (a b : V) (h : G.Adj a b),
      D.edge ⟨s(a,b), h⟩ = segment ℝ (D.point a) (D.point b)) →
    (∀ (e : G.edgeSet) (v : V), D.point v ∉ D.edgeInterior e) →
    (∀ e f : G.edgeSet, e ≠ f → ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
      (∀ v : V, v ∈ e.val → v ∉ f.val) ∧ D.TransverseAt e f x) →
    ∃ P : PlaneDrawing G, P.point = D.point ∧ P.Good ∧
      ∀ e f : G.edgeSet, e ≠ f →
        (P.edgeInterior e ∩ P.edgeInterior f).Subsingleton ∧
        ((P.edgeInterior e ∩ P.edgeInterior f).Nonempty →
          (D.edgeInterior e ∩ D.edgeInterior f).Nonempty)

end A056.GSeparateStrandsSpec
