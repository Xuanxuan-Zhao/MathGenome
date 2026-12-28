import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimTests

open CategoryTheory Limits MorphismProperty
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

/-- From the empty diagram, attach families of representable boundary cells
at each natural-number stage and take the colimit. -/
def diagramCellular {G : Type u} [Group G] (F : Diagram G) : Prop :=
  (coproducts.{u} (Factor.generators Factor.boundaries (diagramTensor (G := G)))).pushouts.transfiniteCompositionsOfShape
    ℕ (initial.to F)

def cellReplacement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    ∃ (Q : Diagram G ⥤ Diagram G) (q : Q ⟶ 𝟭 (Diagram G)),
      ∀ F : Diagram G, diagramCellular (Q.obj F) ∧
        (∀ (A : (Orbit G)ᵒᵖ) (n : ℕ),
          HasLiftingProperty (SSet.boundary n).ι ((q.app F).app A)) ∧
        objectwiseWeak (q.app F)

end JointTopology.Homotopy.Equivariant.Simplicial.Spec
