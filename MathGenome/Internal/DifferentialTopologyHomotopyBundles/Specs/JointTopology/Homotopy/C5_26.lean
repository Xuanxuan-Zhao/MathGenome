import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HElmendorf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFixedRealize
import Mathlib.CategoryTheory.Localization.Equivalence

open CategoryTheory
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

/-- Both directions of the equivalence are specified up to natural isomorphism
after precomposition with the canonical localization functors. -/
def inverseAfterLocalization {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty C) (V : MorphismProperty D) (P : C ⥤ D) (R : D ⥤ C) : Prop :=
  ∃ E : W.Localization ≌ V.Localization,
    Nonempty (W.Q ⋙ E.functor ≅ P ⋙ V.Q) ∧ Nonempty (V.Q ⋙ E.inverse ≅ R ⋙ W.Q)

/-- The comparison map exhibits each diagram as weakly equivalent to the fixed
diagram of LQF. The realization assertion applies to all actions, including LQF. -/
def simplicialElmendorf : Prop :=
  realizationSpec.{u} ∧
  ∀ (G : Type u) [Group G] [Finite G],
    ∃ (Q : Diagram G ⥤ Diagram G) (q : Q ⟶ 𝟭 (Diagram G))
      (r : (Q ⋙ L G) ⋙ Phi G ⟶ 𝟭 (Diagram G)),
      (∀ F, diagramCellular (Q.obj F) ∧ objectwiseWeak (q.app F) ∧
        objectwiseWeak (r.app F)) ∧
      inverseAfterLocalization (fun _ _ f => fixedPointWeak f)
        (fun _ _ f => objectwiseWeak f) (Phi G) (Q ⋙ L G)

end JointTopology.Homotopy.Equivariant.Simplicial.Spec
