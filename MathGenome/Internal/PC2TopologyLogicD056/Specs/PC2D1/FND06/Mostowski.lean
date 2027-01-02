import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import Mathlib.SetTheory.ZFC.Ordinal

universe u v
namespace PC2D1.FND06.Mostowski
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Collapse
open JointFoundations.FND02.Core.Recursion

def Images {α : Type v} (r : α → α → Prop) (c : α → ZFSet.{u}) : Prop :=
  ∀ x b, b ∈ c x ↔ ∃ y, r y x ∧ c y = b

def TransitiveIso {α : Type u} (r : α → α → Prop) (B : ZFSet.{u}) (c : α → ZFSet.{u}) : Prop :=
  B.IsTransitive ∧ (∀ z, z ∈ B ↔ ∃ x, c x = z) ∧ Function.Injective c ∧
    ∀ x y, r x y ↔ c x ∈ c y

namespace Expected
def sets : Prop := Specs.JointFoundations.FND02.mostowski_type.{u}

def classes : Prop :=
  ∀ {k} (D : Dom k) (R : Rel k),
  ∃ (B : Dom k) (q : Rel k), ∀ {M : Type u} [Nonempty M] (E : M → M → Prop),
  SetTheory.models E Core.ZF → ∀ v : Fin k → M, setLikeRel E D R v → wellFoundedSets E D R v →
  extensional (point E D v) (instanceRel E R v) →
  iso E (point E D v) (instanceRel E R v) (point E B v) (instanceRel E q v) ∧
  equation E (point E D v) (instanceRel E R v) (instanceRel E q v) ∧
  (∀ {l} (s : Rel l) (u : Fin l → M) (C : M → Prop),
    iso E (point E D v) (instanceRel E R v) C (instanceRel E s u) →
    (∀ z, C z ↔ point E B v z) ∧ (∀ x z, instanceRel E s u x z ↔ instanceRel E q v x z)) ∧
  (∀ x, point E D v x → ∃ a, downward E D R v a ∧ E x a) ∧
  ∀ a, downward E D R v a →
    (∃ r, represents E D R v a r) ∧
    ∀ r, represents E D R v a r →
      minimalProperty E a r ∧ extensional (fun x => E x a) (graphValue E r) ∧
      ∃ b f, setIso E a r b f ∧ (∀ x z, graphValue E f x z ↔ E x a ∧ instanceRel E q v x z) ∧
        ∀ d g, setIso E a r d g → d = b ∧ g = f

def externalCollapse : Prop :=
  ∀ {α : Type u} (r : α → α → Prop), WellFounded r →
    (∀ x y, (∀ t, r t x ↔ r t y) → x = y) →
    ∃ B c, TransitiveIso r B c ∧ Images r c ∧
      ∀ C g, TransitiveIso r C g → C = B ∧ g = c

/-- A map onto all predecessors at each point intertwines the collapses.
Taking the second map to be inclusion gives pointwise fixation. -/
def restriction : Prop :=
  ∀ {α β : Type u} (r : α → α → Prop) (s : β → β → Prop), WellFounded r →
    ∀ (j : α → β), (∀ x b, s b (j x) ↔ ∃ y, r y x ∧ j y = b) →
    ∀ (c : α → ZFSet.{u}) (d : β → ZFSet.{u}), Images r c → Images s d → ∀ x, d (j x) = c x

def fixes : Prop :=
  ∀ (H T : Set ZFSet.{u}), T ⊆ H → (∀ x ∈ T, ∀ y ∈ x, y ∈ T) →
    ∀ (c : H → ZFSet.{u}), Images (fun x y : H => x.val ∈ y.val) c →
      ∀ x : H, x.val ∈ T → c x = x.val

end Expected
end PC2D1.FND06.Mostowski
