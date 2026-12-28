import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAdjunction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitPushout
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace JointTopology.Homotopy.Equivariant.Simplicial.Cells
variable {G : Type u} [Group G]

/-- Successive attachments, allowing simultaneous families and filtered unions
of inclusions. Empty diagrams and pushouts are independent of representatives. -/
inductive Cellular : Diagram G → Prop where
  | empty (F : Diagram G) (h : ∀ A n, IsEmpty ((F.obj A).obj n)) : Cellular F
  | iso {F D : Diagram G} (e : F ≅ D) (h : Cellular F) : Cellular D
  | step {F D : Diagram G} {I : Type u} (H : I → Orbit G) (d : I → ℕ)
      (a : diagrams H (fun i => (SSet.boundary (d i) : SSet.{u})) ⟶ F)
      (b : diagrams H (fun i => SSet.stdSimplex.obj (SimplexCategory.mk (d i))) ⟶ D)
      (j : F ⟶ D)
      (p : IsPushout (attachDiagram H (fun i => (SSet.boundary (d i)).ι)) a b j)
      (h : Cellular F) : Cellular D
  | limit {J : Type v} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J (Type u)]
      (D : J ⥤ Diagram G) (c : Cocone D) (hc : IsColimit c)
      (hm : ∀ {i j} (f : i ⟶ j), Mono (D.map f))
      (h : ∀ i, Cellular (D.obj i)) : Cellular c.pt

def realization : Prop :=
  Spec.coendAdjunction.{u} ∧ Spec.tensorComparison.{u} ∧
  ∀ (G : Type u) [Group G] [Finite G], ∃ adj : Spec.L G ⊣ Spec.Phi G,
    (∀ (F : Diagram G) (A : Orbit G) (n : SimplexCategoryᵒᵖ)
      (x : (F.obj (op A)).obj n) (q : Coset A.subgroup),
      (((adj.unit.app F).app (op A)).app n x).val q =
        Quot.mk (Spec.Glue F n) ⟨A,q,x⟩) ∧
    ∀ F : Diagram G, Cellular.{u,v} F → IsIso (adj.unit.app F)
end JointTopology.Homotopy.Equivariant.Simplicial.Cells
