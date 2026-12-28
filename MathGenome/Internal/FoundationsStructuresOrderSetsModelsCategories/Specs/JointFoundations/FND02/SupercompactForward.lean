import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureEmbedding

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def supercompactForward_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) → ∀ k l P U,
  uncountableInitialOrdinal E k → satisfies E (regularCardinal ()) (fun _ => k) →
  satisfies E (initialOrdinal ()) (fun _ => l) → (E k l ∨ k = l) →
  fineUltrafilter E k l P U → normalOnPositiveSets E U → kappaComplete E k P U →
  ∃ (M : Set V) (j : V → M), definableClassEmbedding E M j (fun _ : Fin 1 => U) ∧
    criticalPoint E M j k ∧ E l (j k).val ∧
    (∀ g, graphOn E g l → (∀ a x, E a l → graphValue E g a x → x ∈ M) → g ∈ M) ∧
    ∃ R S T D F f A z e, Rank.ranks E R ∧ Scott.laws E P U R S T ∧
      (∀ B, D B ↔ ∃ h, S h B) ∧ Collapse.iso E D T M F ∧
      (∀ x, ∃ h B, graphOn E h P ∧ (∀ i, E i P → graphValue E h i x) ∧
        S h B ∧ F B (j x).val) ∧
      graphOn E f P ∧ (∀ i, E i P → graphValue E f i i) ∧ S f A ∧ F A z ∧
      z ∈ M ∧ (∀ y, E y z ↔ ∃ a, E a l ∧ y = (j a).val) ∧
      e ∈ M ∧ graphOn E e l ∧ (∀ a, E a l → graphValue E e a (j a).val) ∧
      ∀ a b, E a l → E b l → (E a b ↔ E (j a).val (j b).val)

end Specs.JointFoundations.FND02
