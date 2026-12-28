import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Truth
open JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

/-- The parameter graph fixes the other slots of the assignment.
For a unary predicate use the same slot twice. No standardness
restriction is placed on codes, variable indices or parameters. -/
def codedInstance {M : Type w} [Nonempty M] (E : M → M → Prop)
    (P : Programs) (K e o c params i j x y : M) : Prop :=
  ∃ s, finiteSeq E K o s ∧ setIncl E params s ∧ graphValue E s i x ∧
    graphValue E s j y ∧ TrueAt E P false K e K c s

def rankModel_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (k : α),
  satisfies E (stronglyInaccessible k) v →
  ∀ {n} (q : Rel n) (u : Fin n → M) (r : Rel 0) (w₀ : Fin 0 → M),
  hierarchy E (instanceRel E r w₀) (instanceRel E q u) →
  ∃ K, instanceRel E q u (v k) K ∧ Core.transSet E K ∧
    (∃ inst : Nonempty {x // E x K}, letI := inst; ∀ σ ∈ ZFC,
      satisfies (fun x y : {x // E x K} => E x.val y.val) σ default) ∧
    ∃ e, StructureOK E false K e K ∧
      (∀ x y, E x K → E y K → (graphValue E e x y ↔ E x y)) ∧
      ∀ (P : Programs) (o c params i j a : M), E a K →
      (∃ b, E b K ∧ ∀ x, E x b ↔ E x a ∧ codedInstance E P K e o c params i i x x) ∧
      ((∀ x, E x a → ∃! y, E y K ∧ codedInstance E P K e o c params i j x y) →
       ∃ b, E b K ∧ ∀ y, E y b ↔ ∃ x, E x a ∧ E y K ∧ codedInstance E P K e o c params i j x y)

end Specs.JointFoundations.FND02
