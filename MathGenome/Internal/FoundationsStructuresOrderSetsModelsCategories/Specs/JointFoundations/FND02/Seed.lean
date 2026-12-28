import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def seedUltrafilter_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop) (M : Set V) (j : V → M) (κ : V),
    modelsZF E → classEmbedding E M j → criticalPoint E M j κ →
    ∀ I z, E z (j I).val →
    ∃ U, (∀ A, E A U ↔ boolSubset E A I ∧ E z (j A).val) ∧
      powerUltrafilter E I U ∧ kappaComplete E κ I U

def criticalSeed_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop) (M : Set V) (j : V → M) (κ : V),
    modelsZF E → classEmbedding E M j → criticalPoint E M j κ →
    E κ (j κ).val ∧ ∃ U, (∀ A, E A U ↔ boolSubset E A κ ∧ E κ (j A).val) ∧
      measureOn E κ U ∧ normalOnPositiveSets E U ∧
      (uncountableInitialOrdinal E κ → normalMeasure E κ U)

end Specs.JointFoundations.FND02
