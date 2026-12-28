import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalFilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosedHull

universe w
namespace JointFoundations.FND02.Core.LocalPower
variable {M : Type w} (E : M → M → Prop)

def Domain (k K B : M) :=
  transSet E B ∧ isCardOf E B k ∧ E k B ∧ setIncl E k B ∧ setIncl E K B ∧
  Closed.ClosedUnder E k B ∧
  ∀ hn : Nonempty {x // E x B}, @Hereditary.modelsMinus {x // E x B}
    (fun x y => E x.val y.val) hn

-- Projection from representatives directly onto the transitive collapse.
-- Its kernel and the pulled back membership relation are specified by
-- the equality and membership cases of Los.
def Los (k B A U F N π : M) :=
  ∀ {n : ℕ} (p : TupleForm n) (f : Fin n → M) (v : Fin n → {x // E x N}),
    (∀ i, E (f i) F) → (∀ i, graphValue E π (f i) (v i).val) →
    ∃ t, E t A ∧ (∀ ξ, E ξ t ↔ E ξ k ∧
      ∃ s : Fin n → {x // E x B}, (∀ i, graphValue E (f i) ξ (s i).val) ∧
        inside E {x | E x B} p s) ∧
      (inside E {x | E x N} p v ↔ E t U)

def Embedding (k K B N j : M) :=
  graphOn E j B ∧ (∀ x y, graphValue E j x y → E y N) ∧
  (∀ {α : Type} (p : Form α) (v : α → {x // E x B}) (u : α → {x // E x N}),
    (∀ i, graphValue E j (v i).val (u i).val) →
    (inside E {x | E x B} p v ↔ inside E {x | E x N} p u)) ∧
  (∀ x, E x K → graphValue E j x x) ∧ (∀ x, E x k → graphValue E j x x) ∧
  (∃ l, graphValue E j k l ∧ isOrdSet E l ∧ E k l) ∧
  Closed.ClosedUnder E k N

def Construction (k K B : M) :=
  ∃ A U F N π j,
    (∀ a, E a A ↔ E a B ∧ setIncl E a k) ∧ Local.result E k A U ∧
    (∀ f, E f F ↔ E f B ∧ graphOn E f k) ∧
    transSet E N ∧ graphOn E π F ∧ (∀ y, E y N ↔ ∃ f, graphValue E π f y) ∧
    Los E k B A U F N π ∧
    (∀ x y, graphValue E j x y ↔ ∃ f, graphValue E π f y ∧
      ∀ ξ, E ξ k → graphValue E f ξ x) ∧ Embedding E k K B N j


open Omega Truth Codes

def MembershipStructure (B e : M) :=
  StructureOK E false B e B ∧ ∀ x y, E x B → E y B → (graphValue E e x y ↔ E x y)

def Along (f s t : M) :=
  ∀ i x, graphValue E s i x → ∀ y, graphValue E t i y → graphValue E f x y

def RowAt (s ξ t : M) :=
  ∀ i f, graphValue E s i f → ∀ y, graphValue E t i y → graphValue E f ξ y

def CodedLos [Nonempty M] {o : M} (D : Machine E o) (P : Programs)
    (k B A U F N π e d : M) :=
  ∀ s, finiteSeq E F o s → ∃ v, finiteSeq E N o v ∧ Along E π s v ∧
    ∀ c : Num E o, D.accepts false D.ops.zero c →
      ∃ t, E t A ∧ (∀ ξ, E ξ t ↔ E ξ k ∧
        ∃ r, finiteSeq E B o r ∧ RowAt E s ξ r ∧ TrueAt E P false B e B c.val r) ∧
        (TrueAt E P false N d N c.val v ↔ E t U)

def CodedElementary [Nonempty M] {o : M} (D : Machine E o) (P : Programs)
    (B N j e d : M) :=
  ∀ s, finiteSeq E B o s → ∃ v, finiteSeq E N o v ∧ Along E j s v ∧
    ∀ c : Num E o, D.accepts false D.ops.zero c →
      (TrueAt E P false B e B c.val s ↔ TrueAt E P false N d N c.val v)

def CodedConstruction [Nonempty M] {o : M} (D : Machine E o) (P : Programs) (k K B : M) :=
  ∃ A U F N π j,
    (∀ a, E a A ↔ E a B ∧ setIncl E a k) ∧ Local.result E k A U ∧
    (∀ f, E f F ↔ E f B ∧ graphOn E f k) ∧
    transSet E N ∧ graphOn E π F ∧ (∀ y, E y N ↔ ∃ f, graphValue E π f y) ∧
    Los E k B A U F N π ∧
    (∀ x y, graphValue E j x y ↔ ∃ f, graphValue E π f y ∧
      ∀ ξ, E ξ k → graphValue E f ξ x) ∧ Embedding E k K B N j ∧
    ∃ e d, MembershipStructure E B e ∧ MembershipStructure E N d ∧
      CodedLos E D P k B A U F N π e d ∧ CodedElementary E D P B N j e d

end JointFoundations.FND02.Core.LocalPower

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.LocalPower
namespace Specs.JointFoundations.FND02

def localEmbedding_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k,
  satisfies E (stronglyInaccessible ()) (fun _ => k) →
  satisfies E (treeProperty ()) (fun _ => k) →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u k K →
  ∀ B, Domain E k K B → Construction E k K B

def localEmbeddingCoded_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k,
  satisfies E (stronglyInaccessible ()) (fun _ => k) →
  satisfies E (treeProperty ()) (fun _ => k) →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u k K →
  ∀ B, Domain E k K B → ∀ o, Omega.leastInductive E o →
  ∀ (D : Codes.Machine E o) (P : Truth.Programs), D.Laws → D.represents P →
  Closed.Schemes E D P B → CodedConstruction E D P k K B

end Specs.JointFoundations.FND02
