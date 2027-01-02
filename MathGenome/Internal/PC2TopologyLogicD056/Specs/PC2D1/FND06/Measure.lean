import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.Measure.Expected

def predicate := ∀ {V : Type u} [Nonempty V], (V → V → Prop) → V → Prop

def measurable {V : Type u} [Nonempty V] (E : V → V → Prop) (k : V) : Prop :=
  Core.uncountableInitialOrdinal E k ∧
    ∃ U, Core.nonprincipalUltrafilter E k U ∧ Core.kappaComplete E k k U

def normal : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ k, measurable E k → ∃ U, Core.normalMeasure E k U

def inaccessible : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ k, measurable E k → Core.satisfies E (Core.stronglyInaccessible ()) (fun _ => k)

/-- The target is a transitive class. classEmbedding includes every set restriction
and elementarity for each standard formula. -/
def seed : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ k, Core.uncountableInitialOrdinal E k → ∀ (M : Set V) (j : V → M),
    Core.classEmbedding E M j → Core.criticalPoint E M j k →
    ∃ U, Core.normalMeasure E k U ∧ ∀ A, E A U ↔ Core.boolSubset E A k ∧ E k (j A).val

end PC2D1.FND06.Measure.Expected
