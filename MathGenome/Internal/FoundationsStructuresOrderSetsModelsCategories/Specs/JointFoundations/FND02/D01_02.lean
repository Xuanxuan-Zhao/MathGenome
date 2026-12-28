import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SplittingPreparation

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def stationarySplitting_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, regularUncountable E k →
  ∀ s, isStationary E k s →
  ∃ p, graphOn E p k ∧
    (∀ i u, graphValue E p i u → setIncl E u s ∧ isStationary E k u) ∧
    (∀ i j u v x, graphValue E p i u → graphValue E p j v → E x u → E x v → i = j) ∧
    ∀ x, E x s → ∃ i u, E i k ∧ graphValue E p i u ∧ E x u

end Specs.JointFoundations.FND02
