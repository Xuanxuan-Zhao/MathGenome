import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes

namespace Specs.JointGeometry.GEO13_Triangulation

open Set GEO13_OMin GEO13_Complexes

universe u v w

local instance {F : Type u} [LinearOrder F] : TopologicalSpace F := Preorder.topology F

/-- A closed bounded definable set and its finite family of definable subsets admit
a compatible rational triangulation. The model can be constructed in the same
ambient coordinate dimension. -/
def closedTriangulationStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n k : ℕ} (A : Set (Fin n → F)) (B : Fin k → Set (Fin n → F)),
      Definable E A → IsClosed A → (∃ b : F, ∀ x ∈ A, ∀ j, |x j| ≤ b) →
      (∀ i, Definable E (B i) ∧ B i ⊆ A) →
      ∃ K : FiniteSimplicialComplex F n, CompatibleTriangulation E K A B

/-- An arbitrary definable set and its finite family of definable subsets admit
a compatible rational triangulation by a union of open simplices. -/
def definableTriangulationStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n k : ℕ} (A : Set (Fin n → F)) (B : Fin k → Set (Fin n → F)),
      Definable E A → (∀ i, Definable E (B i) ∧ B i ⊆ A) →
      ∃ (K : FiniteSimplicialComplex F n) (S : Set (Finset (Fin n → F))),
        CompatibleTriangulationOn E K S A B

end Specs.JointGeometry.GEO13_Triangulation
