import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Seed

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- Closure quantifies over all ambient set functions, without requiring
the sequence to be definable in the target. The argument needs no further
regularity or cardinal assumptions on κ and λ. -/
def supercompactReverse_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop) (M : Set V) (j : V → M) (κ lam : V),
    modelsZF E → satisfies E choiceAx default →
    classEmbedding E M j → criticalPoint E M j κ → E lam (j κ).val →
    (∀ f, graphOn E f lam → (∀ x y, E x lam → graphValue E f x y → y ∈ M) → f ∈ M) →
    ∃ P z U, smallSubsetSpace E κ lam P ∧ z ∈ M ∧
      (∀ y, E y z ↔ ∃ x, E x lam ∧ (j x).val = y) ∧
      E z (j P).val ∧ (∀ A, E A U ↔ boolSubset E A P ∧ E z (j A).val) ∧
      fineUltrafilter E κ lam P U ∧ normalSmallSubsetUltrafilter E κ lam P U ∧
      kappaComplete E κ P U

end Specs.JointFoundations.FND02
