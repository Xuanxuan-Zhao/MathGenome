import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.Absolute
open Omega Codes Truth Constructible

variable {M : Type w} (E : M → M → Prop) (S : Set M)
abbrev sub (x y : S) := E x.val y.val
def Down := ∀ x y, E x y → y ∈ S → x ∈ S

def Models [Nonempty M] (T : Finset L.Sentence) :=
  ∀ σ ∈ T, satisfies E σ default

def Powers (o : S) :=
  ∀ (m n : S), E n.val o.val → ∃ p : S,
    (∀ q : S, E q.val p.val ↔ finiteSeq (sub E S) m n q) ∧
    (∀ q : M, E q p.val ↔ finiteSeq E m.val n.val q)

abbrev liftNum {o : S} (c : Num (sub E S) o) : Num E o.val := ⟨c.val.val,c.property⟩

variable [Nonempty M] [Nonempty S] (P : Programs)

def Syntax {o : S} (D : Machine E o.val) (I : Machine (sub E S) o) :=
  I.Laws ∧ I.represents P ∧ I.codeSets ∧
  (∀ s i j c, liftNum E S (I.exec s i j c) =
    D.exec s (liftNum E S i) (liftNum E S j) (liftNum E S c)) ∧
  (∀ b n c, I.accepts b n c ↔ D.accepts b (liftNum E S n) (liftNum E S c)) ∧
  ∀ b c, I.sectionOK b c ↔ D.sectionOK b (liftNum E S c)

def Evaluation {o : S} (D : Machine E o.val) (I : Machine (sub E S) o) :=
  ∀ b (m e a : S), StructureOK E b m.val e.val a.val →
    (∃! r, Graph I b m e a r) ∧
    (∀ r, Graph I b m e a r → ∀ c s,
      TrueAt (sub E S) P b m e a c s ↔ Holds (sub E S) r c s I.ops.zero.val) ∧
    ∀ c, I.accepts b I.ops.zero c → ∀ q : S,
      finiteSeq E m.val (width D (liftNum E S c)).val q.val →
      (∃ s, finiteSeq (sub E S) m o s ∧ isRestriction (sub E S) s (width I c).val q) ∧
      (OnTuple I P b m e a c q ↔ OnTuple D P b m.val e.val a.val (liftNum E S c) q.val)

def Stages :=
  (∀ a : S, ∃ t : S, closureGraph (sub E S) a t ∧ closureGraph E a.val t.val) ∧
  (∀ b (a m : S), ∃! d : S, Constructible.operation (sub E S) P b a m d) ∧
  (∀ b (a m d : S), Constructible.operation (sub E S) P b a m d ↔
    Constructible.operation E P b a.val m.val d.val) ∧
  ∀ u b (a i : S), (isOrdSet (sub E S) i ↔ isOrdSet E i.val) ∧
    (isOrdSet E i.val → ∃! m, level (sub E S) P u b a i m) ∧
    ∀ m : S, level (sub E S) P u b a i m ↔ level E P u b a.val i.val m.val

def Agreement :=
  ∃ o : S, leastInductive (sub E S) o ∧ leastInductive E o.val ∧ Powers E S o ∧
    (∃ D : Machine E o.val, D.Laws ∧ D.represents P ∧ D.codeSets ∧
      ∃ I : Machine (sub E S) o, Syntax E S P D I ∧ Evaluation E S P D I) ∧
    Stages E S P

end JointFoundations.FND02.Core.Absolute

namespace Specs.JointFoundations.FND02
open _root_.JointFoundations.FND02 _root_.JointFoundations.FND02.Core
open Absolute Codes Omega Truth

def hierarchyAbsoluteness_type : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence), (T : L.Theory) ⊆ ZF ∧
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P

end Specs.JointFoundations.FND02
