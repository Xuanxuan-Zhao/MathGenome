import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_25

open CategoryTheory Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

/-- Natural comparisons before localizing, with the unit specified on coend generators. -/
def elmendorfComparison : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
  ∃ (Q : Diagram G ⥤ Diagram G) (q : Q ⟶ 𝟭 (Diagram G))
    (adj : L G ⊣ Phi G)
    (e : Q ≅ (Q ⋙ L G) ⋙ Phi G)
    (r : (Q ⋙ L G) ⋙ Phi G ⟶ 𝟭 (Diagram G))
    (s : Phi G ⋙ (Q ⋙ L G) ⟶ 𝟭 (GSSet G)),
    (∀ F, diagramCellular (Q.obj F) ∧ objectwiseWeak (q.app F)) ∧
    (∀ (F : Diagram G) (A : Orbit G) (n : SimplexCategoryᵒᵖ)
      (x : (F.obj (op A)).obj n) (t : Coset A.subgroup),
      (((adj.unit.app F).app (op A)).app n x).val t =
        Quot.mk (Glue F n) ⟨A,t,x⟩) ∧
    (∀ F, e.hom.app F = adj.unit.app (Q.obj F) ∧
      r.app F = e.inv.app F ≫ q.app F ∧ objectwiseWeak (r.app F)) ∧
    (∀ X, adj.homEquiv _ X (s.app X) = q.app ((Phi G).obj X) ∧
      (Phi G).map (s.app X) = r.app ((Phi G).obj X) ∧ fixedPointWeak (s.app X)) ∧
    (∀ {F D : Diagram G} (f : F ⟶ D), objectwiseWeak f →
      fixedPointWeak ((Q ⋙ L G).map f))

end JointTopology.Homotopy.Equivariant.Simplicial.Spec
