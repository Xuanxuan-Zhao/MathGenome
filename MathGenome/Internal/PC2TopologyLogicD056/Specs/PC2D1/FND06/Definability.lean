import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HOD

open JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
universe u
namespace PC2D1.FND06.Definability
variable {M : Type u} [Nonempty M] (E : M → M → Prop) {o : M}
  (D : Machine E o) (P : Programs) (V : Rel 0)

/-- Ordinal slots below n, the real at n and the candidate at its successor k. -/
def solves (w m e c n k f r y : M) :=
  E y m ∧ ∃ s, finiteSeq E m w s ∧ agree E n f s ∧ graphValue E s n r ∧
    graphValue E s k y ∧ TrueAt E P false m e m c s

def defines (d : Description M) (r x : M) :=
  setIncl E r o ∧ E d.len o ∧
  ∃ k, nextSet E d.len k ∧
    (∃ c b : Num E o, d.formula = c.val ∧ k = b.val ∧
      D.accepts false D.ops.zero c ∧ ¬ E (D.ops.succ b).val (width D c).val) ∧
    ∃ m e, rel E V d.stage m ∧ Core.membershipGraph E m e ∧ E r m ∧
      finiteSeq E m d.len d.params ∧
      (∀ i a, graphValue E d.params i a → isOrdSet E a ∧ E a d.stage) ∧
      ∀ y, solves E P o m e d.formula d.len k d.params r y ↔ y = x

def realOD (x : M) := ∃ d r, defines E D P V d r x

def W := Core.hereditaryOD E (realOD E D P V)

/-- The segment height is included and bounds all other ordinal parameters.
The formula index is the last lexicographic coordinate. -/
def before (d e : Description M) :=
  E d.stage e.stage ∨ d.stage = e.stage ∧
    (E d.len e.len ∨ d.len = e.len ∧
      (lex E d.len d.params e.params ∨ d.params = e.params ∧ E d.formula e.formula))

namespace Expected
def available : Prop :=
  ∃ (Q : Programs) (rank U : Rel 0), ∀ {A : Type u} [Nonempty A] (R : A → A → Prop),
    modelsZF R → hierarchy R (rel R rank) (rel R U) ∧
    ∀ w, leastInductive R w → ∃ I : Machine R w, Context I Q

def firstOrder : Prop :=
  ∀ (Q : Programs) (U : Rel 0), ∃ (desc : TupleForm 6) (od hereditary : Dom 0),
    ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w} (I : Machine R w), Context I Q →
    (∀ (d : Description A) r x, Core.satisfies R desc ![d.stage,d.formula,d.len,d.params,r,x] ↔
      defines R I Q U d r x) ∧
    (∀ x, point R od Fin.elim0 x ↔ realOD R I Q U x) ∧
    ∀ x, point R hereditary Fin.elim0 x ↔ x ∈ W R I Q U

def least : Prop :=
  ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w} (I : Machine R w)
    (Q : Programs) (U : Rel 0) (T : A → A → Prop), Context I Q → hierarchy R T (rel R U) →
    ∀ p, Def4 R p → (∀ d, p d → ∃ r x, defines R I Q U d r x) → (∃ d, p d) →
      ∃! d, p d ∧ ∀ e, p e → ¬ before R e d

def join : Prop :=
  ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w} (I : Machine R w)
    (Q : Programs), Context I Q →
    (∀ n f, graphOn R f n → ∃ z, setIncl R z w ∧
      ∀ (i : Num R w) r, graphValue R f i.val r → setIncl R r w →
        ∀ j : Num R w, R (I.ops.pair i j).val z ↔ R j.val r) ∧
    ∀ {n : ℕ} (v : Fin n → A), (∀ i, setIncl R (v i) w) →
      ∃ z, setIncl R z w ∧ ∀ i (j : Num R w), R (I.ops.pair (I.ops.num i.val) j).val z ↔ R j.val (v i)

def odType := ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w}, Machine R w →
  Programs → Rel 0 → A → Prop
def classType := ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w}, Machine R w →
  Programs → Rel 0 → Set A
def recordType := ∀ {A : Type u} [Nonempty A] (R : A → A → Prop) {w}, Machine R w →
  Programs → Rel 0 → Description A → A → A → Prop
def orderType := ∀ {A : Type u}, (A → A → Prop) → Description A → Description A → Prop
end Expected
end PC2D1.FND06.Definability
