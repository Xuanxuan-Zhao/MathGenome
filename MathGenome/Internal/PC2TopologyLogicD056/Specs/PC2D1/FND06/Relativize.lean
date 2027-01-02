import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_02

open FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core Core.Truth Core.Absolute Core.Omega Codes
open PC2D1.FND06.SetTheory
universe u
namespace PC2D1.FND06.Relativize

def guard {M : Type u} (c : ClassCode M) {β : Type} (g : Fin c.arity → β) :=
  Formula.relabel (Option.map g) c.predicate

def sepForm {M : Type u} (c : ClassCode M) {n : ℕ} (p : Form (Option (Fin n))) :
    Form (Option (Fin (n + c.arity))) :=
  Core.translate (guard c (fun j => some (finSumFinEquiv (.inr j))))
    (Option.map (fun i => finSumFinEquiv (.inl i))) p

def repForm {M : Type u} (c : ClassCode M) {n : ℕ} (p : BinaryForm (Fin n)) :
    BinaryForm (Fin (n + c.arity)) :=
  guard c (fun j => some (finSumFinEquiv (.inr j))) ⊓
    Core.translate (guard c (fun j => some (some (finSumFinEquiv (.inr j)))))
      (Option.map (Option.map (fun i => finSumFinEquiv (.inl i)))) p

namespace Expected
def restriction : Prop :=
  Specs.JointFoundations.FND02.interpretation_type.{u} ∧
  Specs.JointFoundations.FND02.restrictedQuantifiers_type.{u} ∧
  Specs.JointFoundations.FND02.setInterpretation_type.{u} ∧
  Specs.JointFoundations.FND02.deltaZeroAbsolute_type.{u}

def parameters : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {α : Type} (p : Form α) (s : α → Core.classSet E c),
    Core.satisfies E (relative c p) (Sum.elim (Subtype.val ∘ s) c.params) ↔ Core.inside E (Core.classSet E c) p s

def substitution : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {α β : Type} (p : Form α) (t : α → L.Term β) (s : β → Core.classSet E c),
    letI := Core.interpret (sub E (Core.classSet E c))
    Core.satisfies E (relative c (BoundedFormula.subst p t)) (Sum.elim (Subtype.val ∘ s) c.params) ↔
      Core.inside E (Core.classSet E c) p (fun i => (t i).realize s)

def separate : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {n : ℕ} (p : Form (Option (Fin n))), Core.satisfies E (Core.separation (sepForm c p)) default →
    ∀ (v : Fin n → Core.classSet E c) (a : M), (∀ x, E x a → x ∈ Core.classSet E c) →
    ∃ b, ∀ x, E x b ↔ E x a ∧ ∃ hx : x ∈ Core.classSet E c,
      Core.inside E (Core.classSet E c) p (fun i => i.elim ⟨x,hx⟩ v)

def replace : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {n : ℕ} (p : BinaryForm (Fin n)), Core.satisfies E (Core.replacement (repForm c p)) default →
    ∀ (v : Fin n → Core.classSet E c) (a : M), (∀ x, E x a → x ∈ Core.classSet E c) →
    let R := fun x y : Core.classSet E c => Core.inside E (Core.classSet E c) p
      (fun i => i.elim y (fun j => j.elim x v))
    (∀ x : Core.classSet E c, E x.val a → ∃! y, R x y) →
    ∃ b, ∀ y, E y b ↔ ∃ x : Core.classSet E c, E x.val a ∧ ∃ hy : y ∈ Core.classSet E c, R x ⟨y,hy⟩

def tables : Prop :=
  Specs.JointFoundations.FND02.internalTruth_type.{u} ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), models E Core.ZF →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ b m e a r, Graph D b m e a r → ∀ n c s h, D.accepts b n c →
    finiteSeq E m o s → finiteSeq E m n.val h →
    (Holds E r c.val s h ↔ Step D m e a r n c s h)

def displayed : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), models E Core.ZF →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ A : SetStructure E,
    (∀ {α : Type} (p : Form α) (f : α → ℕ) (v : α → {x // E x A.domain}) s,
      finiteSeq E A.domain o s → (∀ i, Core.graphValue E s (D.ops.num (f i)).val (v i).val) →
      (TrueAt E P false A.domain A.edges A.domain (D.ops.num (code (tree f p))).val s ↔
        codedTruth A p v)) ∧
    ∀ n (v : Fin n → {x // E x A.domain}), ∃ s, finiteSeq E A.domain o s ∧
      ∀ i, Core.graphValue E s (D.ops.num i.val).val (v i).val

def absolute : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence), (T : L.Theory) ⊆ Core.ZF ∧
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), models E Core.ZF →
      (∃ o, leastInductive E o ∧ ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      ∀ (S : Set M) [Nonempty S], Core.transitiveClass E S → Models (sub E S) T →
      ∃ o : S, leastInductive (sub E S) o ∧ leastInductive E o.val ∧
      ∃ D : Machine E o.val, D.Laws ∧ D.represents P ∧ D.codeSets ∧
      ∃ I : Machine (sub E S) o, Syntax E S P D I ∧ Evaluation E S P D I ∧
      ∀ b (m e a r : S) (t : M), StructureOK E b m.val e.val a.val →
        Graph I b m e a r → Graph D b m.val e.val a.val t →
        ∀ (s : S), finiteSeq E m.val o.val s.val → ∀ (c : Num E o.val) (h : M),
          Holds E r.val c.val s.val h ↔ Holds E t c.val s.val h

end Expected
end PC2D1.FND06.Relativize
