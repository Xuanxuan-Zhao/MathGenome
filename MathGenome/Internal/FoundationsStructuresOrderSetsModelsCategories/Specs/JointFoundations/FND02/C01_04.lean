import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_03

universe w
namespace JointFoundations.FND02.Core.Collapse
variable {M : Type w} (E : M → M → Prop) (D : M → Prop) (R : M → M → Prop)

def extensional := ∀ x, D x → ∀ y, D y → (∀ t, D t → (R t x ↔ R t y)) → x = y

def equation (F : M → M → Prop) :=
  ∀ x z, F x z → ∀ b, E b z ↔ ∃ t, D t ∧ R t x ∧ F t b

def iso (B : M → Prop) (F : M → M → Prop) :=
  (∀ z, B z → ∀ b, E b z → B b) ∧
  (∀ x z, F x z → D x) ∧
  (∀ x, D x → ∃! z, F x z) ∧
  (∀ z, B z ↔ ∃ x, F x z) ∧
  (∀ x y z, F x z → F y z → x = y) ∧
  ∀ x y a b, F x a → F y b → (R x y ↔ E a b)

def setIso (A r B f : M) :=
  graphOn E f A ∧ iso E (fun x => E x A) (graphValue E r) (fun z => E z B) (graphValue E f)
end JointFoundations.FND02.Core.Collapse

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Recursion
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Collapse
namespace Specs.JointFoundations.FND02

def mostowski_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ A r, minimalProperty E A r →
  extensional (fun x => E x A) (graphValue E r) →
  ∃ B f, setIso E A r B f ∧ equation E (fun x => E x A) (graphValue E r) (graphValue E f) ∧
    ∀ C g, setIso E A r C g → C = B ∧ g = f

def classMostowski_type : Prop := ∀ {k} (D : Dom k) (R : Rel k),
  ∃ (B : Dom k) (q : Rel k), ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ v : Fin k → M, setLikeRel E D R v → wellFoundedSets E D R v →
  extensional (point E D v) (instanceRel E R v) →
  iso E (point E D v) (instanceRel E R v) (point E B v) (instanceRel E q v) ∧
  equation E (point E D v) (instanceRel E R v) (instanceRel E q v) ∧
  ∀ {l} (s : Rel l) (u : Fin l → M) (C : M → Prop),
    iso E (point E D v) (instanceRel E R v) C (instanceRel E s u) →
    (∀ z, C z ↔ point E B v z) ∧ (∀ x z, instanceRel E s u x z ↔ instanceRel E q v x z)

end Specs.JointFoundations.FND02
