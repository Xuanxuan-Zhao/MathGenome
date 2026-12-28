import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_03

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def measureCountable_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop), modelsZF E →
    ∀ k I U, uncountableInitialOrdinal E k → kappaComplete E k I U →
      countablyComplete E I U

def measureEmbedding_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ k I U, uncountableInitialOrdinal E k →
    powerUltrafilter E I U → kappaComplete E k I U →
    ∀ (R S T : V → V → Prop) (D : V → Prop) (M : Set V) (F : V → V → Prop)
      (j : V → M), Scott.laws E I U R S T →
    (∀ A, D A ↔ ∃ f, S f A) → Collapse.iso E D T M F →
    classEmbedding E M j →
    (∀ x, ∃ f A, graphOn E f I ∧ (∀ i, E i I → graphValue E f i x) ∧
      S f A ∧ F A (j x).val) →
    (∀ a, E a k → (j a).val = a) ∧
    (I = k → nonprincipalUltrafilter E k U →
      criticalPoint E M j k ∧ E k (j k).val ∧
      ∃ f A z, graphOn E f k ∧ (∀ i, E i k → graphValue E f i i) ∧
        S f A ∧ F A z ∧ E z (j k).val ∧ ∀ a, E a k → E a z)

end Specs.JointFoundations.FND02
