import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TInterpret

namespace PC2D1.FND04.TCalls
open TCodes TCodes.Alphabet TInterpret.Internal JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
universe v
variable {M : Type v}

def Prepend (c : Alphabet M) (E : M → M → Prop) (j S : M) :=
  (∃ r, j = c.p r r) ∨ ∃ x e r, j = c.p (c.p x e) r ∧ E (c.p e r) S

def Tail (c : Alphabet M) (E : M → M → Prop) (e r : M) :=
  Generated E (Prepend c E) (c.p e r)

variable [Nonempty M]
def Semantics (c : Alphabet M) (E : M → M → Prop) (U one o : M) (H : HeadRule M) :=
  let R := interpret c E H
  Machine c R ∧ Readable E R ∧ Functional R ∧
  (∀ (j : Fin 36) r a z, R (c.atom (c.n j.val)) r c.nil a z ↔
    Execute c E (Generated E (Rule c E H)) (table c E U one o j.val) a z) ∧
  (∀ s x y r d, c.Accepted E (c.sub s x y) → Matches c R E s r d → More R x r y d) ∧
  (∀ r z, At c R (c.atom (c.encHead .univ)) r z ↔ z = U) ∧
  (∀ r e z, At c R (c.join (c.atom (c.encHead .el)) e) r z ↔ E z U ∧ At c R e r z)

def Calls (c : Alphabet M) (E : M → M → Prop) (e : M) (R : Eval M) :=
  ∀ e' l d t a r i xs u δ ρ z, Tail c E e e' →
    c.Accepted E (c.append l (c.p (c.decl d t a) r) e') →
    c.Accepted E (c.sizeOfList r i) → c.Accepted E (c.call i xs u) →
    ListValue c R E δ xs ρ → At c R t ρ z → At c R u δ z

namespace Expected
def suffixes : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c →
  (∀ {α : Type} (i j : α), D E (fun s => Tail c E (s i) (s j))) ∧
  (∀ r, Tail c E r r) ∧
  (∀ e s r, Tail c E e s → Tail c E s r → Tail c E e r) ∧
  (∀ r, Tail c E c.nil r ↔ r = c.nil) ∧
  (∀ x e r, Tail c E (c.p x e) r ↔ c.p x e = r ∨ Tail c E e r) ∧
  ∀ l r e, c.Accepted E (c.append l r e) → Tail c E e r

def evaluator : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ U one o e, c.Accepted E (c.ok e) →
  ∃ H : HeadRule M, HeadD E H ∧ Semantics c E U one o H ∧ Calls c E e (interpret c E H)
end Expected
end PC2D1.FND04.TCalls
