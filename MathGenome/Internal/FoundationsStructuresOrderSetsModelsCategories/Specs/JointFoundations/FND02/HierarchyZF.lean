import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassReflection

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Codes
namespace JointFoundations.FND02.Core.Constructible
variable {M : Type w} (E : M → M → Prop)

def adjClosed (s : M) : Prop :=
  (∃ z, Omega.voidSet E z ∧ E z s) ∧
  ∀ x y, E x s → E y s → ∃ z, E z s ∧ ∀ t, E t z ↔ E t x ∨ t = y

/-- Vω as the least set containing ∅ and closed under adjunction. -/
def hereditarilyFiniteSets (m : M) : Prop :=
  adjClosed E m ∧ ∀ s, adjClosed E s → setIncl E m s

def hierarchyModel (W : Set M) : Prop :=
  innerModel E ZF W ∧
  (∀ x ∈ W, ∃ y ∈ W, ∀ t, E t y ↔ t ∈ W ∧ setIncl E t x) ∧
  ∀ {n : ℕ} (p : BinaryForm (Fin n)) (v : Fin n → W) (a : W),
    (∀ x : W, E x.val a.val → ∃ y : W,
      inside E W p (fun i => i.elim y (fun j => j.elim x v))) →
    ∃ b : W, ∀ x : W, E x.val a.val → ∃ y : W, E y.val b.val ∧
      inside E W p (fun i => i.elim y (fun j => j.elim x v))

end JointFoundations.FND02.Core.Constructible

namespace Specs.JointFoundations.FND02
def hierarchyZF_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, Omega.leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  (∃ m, level E P false false o o m ∧ hereditarilyFiniteSets E m) ∧
  ∀ a, hierarchyModel E {x | ∃ i m, level E P false false a i m ∧ E x m} ∧
    hierarchyModel E {x | ∃ i m, level E P true false a i m ∧ E x m} ∧
    hierarchyModel E {x | ∃ i m, level E P false true a i m ∧ E x m}
end Specs.JointFoundations.FND02
