import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_01

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

namespace Specs.JointFoundations.FND02.LocalTest

/-- S can include the finite support from forcingTheorem and any additional
sentences used by the particular test. -/
def Ground (S : Finset L.Sentence) (N : ZFSet.{u}) :=
  Nonempty ↥N ∧ transSet Vmem N ∧ Countable ↥N ∧
  (∀ σ ∈ S, truth (inner Vmem N) σ default) ∧
  ∀ P R o p, P ∈ N → isForcing Vmem P R o → p ∈ P →
    ∃ G, isGeneric Vmem N P R G ∧ p ∈ G

/-- j is the inverse collapse followed by inclusion. -/
def setTransfer_type : Prop :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    ∀ S : Finset L.Sentence, (∀ σ ∈ S, truth (inner Vmem M) σ default) →
    ∀ {α : Type} [Countable α] (a : α → ↥M),
    ∃ N : ZFSet.{u}, Ground S N ∧ ∃ (j : ↥N → ↥M) (b : α → ↥N),
      Function.Injective j ∧ j ∘ b = a ∧
      ∀ {β : Type} (φ : Form β) (v : β → ↥N),
        truth (inner Vmem N) φ v ↔ truth (inner Vmem M) φ (j ∘ v)

/-- Simultaneous agreement on the requested standard formulas at every
tuple in the collapse, with a prescribed tuple in the embedding's range. -/
def classTransfer_type : Prop :=
  ∀ S : Finset L.Sentence, (∀ σ ∈ S, truth (M := ZFSet.{u}) Vmem σ default) →
    ∀ (Φ : List (Σ n, TupleForm n)) {α : Type} [Countable α] (a : α → ZFSet.{u}),
    ∃ N : ZFSet.{u}, Ground S N ∧ ∃ (j : ↥N → ZFSet.{u}) (b : α → ↥N),
      Function.Injective j ∧ j ∘ b = a ∧
      (∀ x y, x.val ∈ y.val ↔ j x ∈ j y) ∧
      ∀ n (φ : TupleForm n), Sigma.mk n φ ∈ Φ → ∀ v : Fin n → ↥N,
        truth (inner Vmem N) φ v ↔ truth Vmem φ (j ∘ v)

def liftTest_type : Prop :=
  ∀ (S : Finset L.Sentence) {n} (φ : TupleForm n),
    (∀ N : ZFSet.{u}, Ground S N → ∀ v, truth (inner Vmem N) φ v) →
    (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, truth (inner Vmem M) σ default) → ∀ v, truth (inner Vmem M) φ v) ∧
    ((∀ σ ∈ S, truth (M := ZFSet.{u}) Vmem σ default) → ∀ v, truth Vmem φ (v : Fin n → ZFSet.{u}))

end Specs.JointFoundations.FND02.LocalTest
