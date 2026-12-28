import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LatticePoints

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Points

namespace Specs.JointFoundations.FND07.Points

/-- Recovery for every realization of the clopen upset lattice and its spectrum.
Both directions of the homeomorphism are internal graphs. -/
def priestleyRecovery_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T R, priestley E X T R →
  ∀ A z i u, upsetLattice E X T R A z i u →
  ∀ Y Q S W, spectrum E A z X i u Y Q S W →
  ∃ f, isContinuous E X T Y W f ∧
    (∀ x F, graphValue E f x F ↔ E x X ∧ (∀ U, E U F ↔ E U A ∧ E x U)) ∧
    (∀ x y F G, graphValue E f x F → graphValue E f y G →
      (graphValue E R x y ↔ graphValue E Q F G)) ∧
    (∀ F, E F Y → ∃! x, graphValue E f x F) ∧
    ∃ g, isContinuous E Y W X T g ∧ ∀ F x, graphValue E g F x ↔ graphValue E f x F

end Specs.JointFoundations.FND07.Points
