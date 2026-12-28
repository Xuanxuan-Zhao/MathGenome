import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitQuillen
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.QuillenEquivalence

open CategoryTheory HomotopicalAlgebra Opposite DerivedFormalization DerivedFormalization.Model
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
open OrbitWFS

/-- Both model structures, the orbit adjunction with its coend formula,
and the equivalence on the associated homotopy categories. -/
def Spec.orbitQuillenEquivalenceType : Prop :=
  ∀ (M : ModelCategory SSet.{u}), Spec.IsKanQuillen M →
  ∀ (G : Type u) [Group G] [Finite G],
  ∃ (D : FunctorialModelCategory (Diagram G)) (E : FunctorialModelCategory (GSSet G)),
    letI := D
    letI := E
    weakEquivalences (Diagram G) = weak evaluation ∧
    fibrations (Diagram G) = fib evaluation ∧
    cofibrations (Diagram G) = cof evaluation ∧
    weakEquivalences (GSSet G) = weak (fun A => Spec.Phi G ⋙ evaluation A) ∧
    fibrations (GSSet G) = fib (fun A => Spec.Phi G ⋙ evaluation A) ∧
    cofibrations (GSSet G) = cof (fun A => Spec.Phi G ⋙ evaluation A) ∧
    ∃ adj : Spec.L G ⊣ Spec.Phi G,
      (∀ (F : Diagram G) (X : GSSet G) (p : (Spec.L G).obj F ⟶ X)
        (A : Orbit G) (n : SimplexCategoryᵒᵖ) (v : (F.obj (op A)).obj n)
        (x : Coset A.subgroup),
        (((adj.homEquiv F X p).app (op A)).app n v).val x =
          p.hom.app n (Quot.mk (Spec.Glue F n) ⟨A,x,v⟩)) ∧
      IsQuillen adj ∧
      (∀ F X, IsCofibrant F → IsFibrant X → ∀ p : (Spec.L G).obj F ⟶ X,
        Spec.fixedPointWeak p ↔ Spec.objectwiseWeak (adj.homEquiv F X p)) ∧
      ∃ (c : Replacement (Diagram G)) (d : Replacement (GSSet G))
        (a : DerivedAdjunctionData adj c d), a.left.IsEquivalence ∧ a.right.IsEquivalence

end JointTopology.Homotopy.Equivariant.Simplicial
