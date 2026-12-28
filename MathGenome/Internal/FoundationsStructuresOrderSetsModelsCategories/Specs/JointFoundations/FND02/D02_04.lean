import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Seed

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- A single formula defines each forward map from its generating measure. -/
def measurableEmbedding_type : Prop :=
  ∃ J : ClassRec.Rel 1, ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
    (∀ σ ∈ ZFC, satisfies E σ default) → ∀ k U,
    uncountableInitialOrdinal E k → measureOn E k U →
    ∃ (M : Set V) (j : V → M), classEmbedding E M j ∧
      definesClassMap E M j J (fun _ => U) ∧ criticalPoint E M j k

/-- The converse applies to arbitrary class embeddings with set restrictions. -/
def measurabilityEquivalences_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
    (∀ σ ∈ ZFC, satisfies E σ default) → ∀ k, uncountableInitialOrdinal E k →
    (measurableCardinal E k → satisfies E (stronglyInaccessible ()) (fun _ => k)) ∧
    (measurableCardinal E k ↔
      ∃ (M : Set V) (j : V → M), classEmbedding E M j ∧ criticalPoint E M j k) ∧
    (measurableCardinal E k ↔ ∃ U, normalMeasure E k U) ∧
    ∀ (M : Set V) (j : V → M), classEmbedding E M j → criticalPoint E M j k →
      ∃ U, normalMeasure E k U ∧ ∀ A, E A U ↔ boolSubset E A k ∧ E k (j A).val

end Specs.JointFoundations.FND02
