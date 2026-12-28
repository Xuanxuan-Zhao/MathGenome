import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetSatisfaction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Relativize

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth
universe w
namespace Specs.JointFoundations.FND02

def satisfactionUnique_type : Prop :=
  ∀ (M : Type w) [Nonempty M] (R : M → M → Prop),
    letI := interpret R
    ∃! S : JointFoundations.FND03.Satisfaction L ℕ M, JointFoundations.FND03.Satisfies S

def standardSat_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m →
  ∀ (R : {x // E x m} → {x // E x m} → Prop),
    (∀ x y, graphValue E e x.val y.val ↔ R x y) →
  ∀ {α : Type} (p : Form α) (f : α → ℕ) (v : α → {x // E x m}) s,
    finiteSeq E m o s → (∀ i, graphValue E s (D.ops.num (f i)).val (v i).val) →
    (TrueAt E P false m e m (D.ops.num (code (tree f p))).val s ↔ truth R p v)

def finiteSat_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m →
  ∀ k (p : TupleForm k) (v : Fin k → {x // E x m}),
    let c := D.ops.num (code (tree Fin.val p))
    let R := fun x y : {x // E x m} => graphValue E e x.val y.val
    (∃ s, finiteSeq E m o s ∧ ∀ i, graphValue E s (D.ops.num i.val).val (v i).val) ∧
    ∀ s, finiteSeq E m o s → (∀ i, graphValue E s (D.ops.num i.val).val (v i).val) →
    ∃ q, finiteSeq E m (width D c).val q ∧ isRestriction E s (width D c).val q ∧
      (OnTuple D P false m e m c q ↔ truth R p v)

def setSatGuard_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m, ¬ voidSet E m → ∃ e, StructureOK E false m e m ∧
    (∀ x y, E x m → E y m → (graphValue E e x y ↔ E x y)) ∧
    ∀ {α : Type} (p : Form α) (f : α → ℕ) (v : α → {x // E x m}) s,
    finiteSeq E m o s → (∀ i, graphValue E s (D.ops.num (f i)).val (v i).val) →
    (TrueAt E P false m e m (D.ops.num (code (tree f p))).val s ↔
     truth E (translate (mem none (some none)) some p) (fun i => i.elim m (Subtype.val ∘ v)))

def guardedAbsolute_type : Prop :=
  setInterpretation_type.{w} ∧ classInterpretation_type.{w} ∧ deltaZeroAbsolute_type.{w}

end Specs.JointFoundations.FND02
