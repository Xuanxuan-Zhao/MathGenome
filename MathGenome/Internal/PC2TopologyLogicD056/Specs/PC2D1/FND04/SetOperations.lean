import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetFamilies
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion

universe u
namespace PC2D1.FND04.SetOperations
open SetFamilies JointFoundations.FND02.Core
noncomputable section
variable {G H : ZFSet.{u}}
def V (x y : ZFSet.{u}) := x ∈ y
def sumFamily (A : Family G) (B : Family (extend A)) : Family G :=
  fun g => extend (G := A g) (fun a => B (tag A g a))

def splitMap (A : Family G) (w : H → extend A) :
    Σ r : H → G, Term (reindex A r) :=
  ⟨fun h => (components A (w h)).1, fun h => (components A (w h)).2⟩

def pairMap (A : Family G) (p : Σ r : H → G, Term (reindex A r)) : H → extend A :=
  fun h => tag A (p.1 h) (p.2 h)

variable {M : Type u} (E : M → M → Prop)
def Paired (w r t : M) : Prop :=
  ∀ h g a z, graphValue E r h g → graphValue E t h a → graphValue E w h z →
    kuratowski E g a z

def DataOver (H G A r b t : M) : Prop :=
  IsReindex E H G r A b ∧ IsTerm E H b t

def SumAt (B g X S : M) : Prop :=
  ∀ z, E z S ↔ ∃ a p Y b, E a X ∧ kuratowski E g a p ∧
    graphValue E B p Y ∧ E b Y ∧ kuratowski E a b z

def IsSum (G A B S : M) : Prop :=
  IsFamily E G S ∧ ∀ g X Y, graphValue E A g X → graphValue E S g Y → SumAt E B g X Y

namespace Expected
def actual : Prop := ∀ {G H : ZFSet.{u}} (A : Family G),
  IsFamily V G (graph G A) ∧
  (∀ g y, graphValue V (graph G A) g y ↔ ∃ i : G, i.val = g ∧ A i = y) ∧
  (∀ f, IsFamily V G f → ∃! F : Family G, graph G F = f) ∧
  (∀ r : H → G, IsMap V H G (mapGraph r) ∧
    IsReindex V H G (mapGraph r) (graph G A) (graph H (reindex A r)) ∧
    IsLift V H G (mapGraph r) (graph G A) (graph H (reindex A r))
      (extend A) (extend (reindex A r)) (mapGraph (lift A r))) ∧
  (∀ f, IsMap V H G f → ∃! r : H → G, mapGraph r = f) ∧
  (∀ t : Term A, IsTerm V G (graph G A) (termGraph t)) ∧
  (∀ f, IsTerm V G (graph G A) f → ∃! t : Term A, termGraph t = f) ∧
  IsExtension V G (graph G A) (extend A) ∧
  (∀ B : Family (extend A), IsSum V G (graph G A) (graph (extend A) B)
    (graph G (sumFamily A B))) ∧
  (∀ x y z : ZFSet.{u}, kuratowski V x y z ↔ z = ZFSet.pair x y)

def correspondence : Prop := ∀ {G H K : ZFSet.{u}} (A : Family G),
  (∀ w : H → extend A, pairMap A (splitMap A w) = w) ∧
  (∀ p : Σ r : H → G, Term (reindex A r), splitMap A (pairMap A p) = p) ∧
  (∀ (w : H → extend A) (s : K → H), splitMap A (w ∘ s) =
    ⟨(splitMap A w).1 ∘ s, reindexTerm (A := reindex A (splitMap A w).1) (splitMap A w).2 s⟩) ∧
  ∀ (r : H → G) (t : Term (reindex A r)) (s : K → H),
    pairMap A ⟨r ∘ s, reindexTerm (A := reindex A r) t s⟩ = pairMap A ⟨r,t⟩ ∘ s

def internal : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop),
  modelsZF E →
  (∀ x y, ∃! z, kuratowski E x y z) ∧
  (∀ x y a b z, kuratowski E x y z → kuratowski E a b z → x = a ∧ y = b) ∧
  (∀ H G r f, IsMap E H G r → IsFamily E G f → ∃! b, IsReindex E H G r f b) ∧
  ∀ G A, IsFamily E G A →
    (∃! D, IsExtension E G A D) ∧
    ∀ D, IsExtension E G A D →
      (∀ B, IsFamily E D B → ∃! S, IsSum E G A B S) ∧
      (∀ H r b D', IsReindex E H G r A b → IsExtension E H b D' →
        ∃! l, IsLift E H G r A b D D' l) ∧
      (∀ H w, IsMap E H D w →
        ∃! p : M × M × M, DataOver E H G A p.1 p.2.1 p.2.2 ∧ Paired E w p.1 p.2.2) ∧
      (∀ H r b t, DataOver E H G A r b t → ∃! w, IsMap E H D w ∧ Paired E w r t) ∧
      ∀ H w r b t K s, IsMap E H D w → DataOver E H G A r b t → Paired E w r t →
        IsMap E K H s → ∃ w' r' b' t', IsReindex E K H s w w' ∧ IsReindex E K H s r r' ∧
          IsReindex E K H s b b' ∧ IsReindex E K H s t t' ∧
          IsMap E K D w' ∧ DataOver E K G A r' b' t' ∧ Paired E w' r' t'
def projections : Prop :=
  (∀ {G : ZFSet.{u}} (A : Family G),
    let p := splitMap A (id : extend A → extend A)
    DataOver V (extend A) G (graph G A) (mapGraph p.1)
      (graph (extend A) (reindex A p.1)) (termGraph (A := reindex A p.1) p.2) ∧
    Paired V (mapGraph (G := extend A) id) (mapGraph p.1)
      (termGraph (A := reindex A p.1) p.2)) ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ G A D, IsExtension E G A D → ∃ r b t, DataOver E D G A r b t ∧
      ∀ z g a, E z D → kuratowski E g a z → graphValue E r z g ∧ graphValue E t z a
end Expected
end
end PC2D1.FND04.SetOperations
