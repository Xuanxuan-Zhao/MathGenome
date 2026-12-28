import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_25
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.QuillenAdjunction

open CategoryTheory HomotopicalAlgebra Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitQuillen
open OrbitWFS

def statement : Prop :=
  OrbitModels.statement.{u} ∧
  ∀ (M : ModelCategory SSet.{u}), Spec.IsKanQuillen M →
  ∀ (G : Type u) [Group G] [Finite G]
    [D : ModelCategory (Diagram G)] [E : ModelCategory (GSSet G)],
    weakEquivalences (Diagram G) = weak evaluation →
    fibrations (Diagram G) = fib evaluation →
    cofibrations (Diagram G) = cof evaluation →
    weakEquivalences (GSSet G) = weak (fun A => Spec.Phi G ⋙ evaluation A) →
    fibrations (GSSet G) = fib (fun A => Spec.Phi G ⋙ evaluation A) →
    ∃ adj : Spec.L G ⊣ Spec.Phi G,
      (∀ (F : Diagram G) (X : GSSet G) (p : (Spec.L G).obj F ⟶ X)
        (A : Orbit G) (n : SimplexCategoryᵒᵖ) (v : (F.obj (op A)).obj n)
        (x : Coset A.subgroup),
        (((adj.homEquiv F X p).app (op A)).app n v).val x =
          p.hom.app n (Quot.mk (Spec.Glue F n) ⟨A,x,v⟩)) ∧
      DerivedFormalization.Model.IsQuillen adj ∧
      (∃ (Q : Diagram G ⥤ Diagram G) (q : Q ⟶ 𝟭 (Diagram G)),
        ∀ F, Spec.diagramCellular (Q.obj F) ∧ IsCofibrant (Q.obj F) ∧
          (∀ A n, HasLiftingProperty (SSet.boundary n).ι ((q.app F).app A)) ∧
          Spec.objectwiseWeak (q.app F) ∧
          (IsCofibrant F → ∃ i : F ⟶ Q.obj F, i ≫ q.app F = 𝟙 F)) ∧
      (∀ F, IsCofibrant F → IsIso (adj.unit.app F)) ∧
      ∀ F X, IsCofibrant F → IsFibrant X → ∀ p : (Spec.L G).obj F ⟶ X,
        Spec.fixedPointWeak p ↔ Spec.objectwiseWeak (adj.homEquiv F X p)

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitQuillen
