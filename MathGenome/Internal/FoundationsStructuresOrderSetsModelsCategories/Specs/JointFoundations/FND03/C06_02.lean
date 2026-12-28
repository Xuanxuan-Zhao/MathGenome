import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FineUltra

open FirstOrder FirstOrder.Language Filter
universe i u v w
namespace Specs.JointFoundations.FND03

def ultrapowerDiagonal_type : Prop := diagonalElementary_type.{i,u,v,w}

def finitePartCompactness_type : Prop := compactnessUltraproduct_type.{u,v}

/-- Membership is tested only on nonempty structures. The ambient universe
contains the language and is arbitrary above that size. -/
def elementaryClassCriterion_type : Prop :=
  ∀ (L : Language.{u,v}) (K : ∀ M : Type (max u v w), L.Structure M → Prop),
    (∃ T : L.Theory, ∀ (M : Type (max u v w)) [s : L.Structure M] [Nonempty M],
      K M s ↔ M ⊨ T) ↔
    (∀ (M N : Type (max u v w)) [s : L.Structure M] [t : L.Structure N]
      [Nonempty M] [Nonempty N], M ≅[L] N → K M s → K N t) ∧
    (∀ (I : Type (max u v w)) [Nonempty I] (U : Ultrafilter I)
      (M : I → Type (max u v w)) [s : ∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
      (∀ i, K (M i) (s i)) → K ((U : Filter I).Product M) inferInstance)

end Specs.JointFoundations.FND03
