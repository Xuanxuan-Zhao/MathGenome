import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Antichains
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Forcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Forcing Core.Names
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open PC2D1.FND06.ForceAtomic
universe u
namespace PC2D1.FND06.SmallForcing

variable {A : Type (u+1)} (E : A → A → Prop)

def Small (k a : A) := ∃ m, isCardOf E a m ∧ E m k

/-- Semantic strong inaccessibility. Power sets, cardinals and cofinality
are all computed with the model's own sets and graphs. -/
def Inaccessible (k : A) :=
  regularUncountable E k ∧
    ∀ a, E a k → ∀ s, (∀ t, E t s ↔ setIncl E t a) → Small E k s

/-- The entire space of condition tables, including all nice names
coded by their positive antichains, has size below k. -/
def Tables (k P a d s : A) :=
  isProduct E a P d ∧ (∀ t, E t s ↔ setIncl E t d) ∧ Small E k s

namespace Expected

def values : Prop :=
  ∃ C N, Programs.{u} C ∧
  ∀ (W : Set ZFSet.{u}) [Nonempty W], ForceData.ground W →
    let e := rel W
    laws e N ∧ rule e C N mapping valueAt ∧ Antichains.picking e C N mapping valueAt ∧
    ∀ P R o p f a k ca ck : W, isForcing e P R o → e p P → isName e P f →
      Inaccessible e k → Small e k P → Small e k a →
      check e N o a ca → check e N o k ck → forced e C mapping P R f ca ck p →
      ∃ b, e b k ∧ ∀ x y q, e x a → e y k →
        possible e C N valueAt P R o p f x y q → e y b

/-- Uniform in the poset, in particular with P the carrier of any
bounded initial product and G its projected generic. -/
def preservation : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R o k : W) (G : ZFSet.{u}),
    ForceData.forcing W P.val R.val o.val → ForceData.generic W P.val R.val G →
    Inaccessible (rel W) k → Small (rel W) k P →
    let U := ForceData.extension W P.val G
    ∃ h : W ⊆ U, Inaccessible (rel U) ⟨k.val,h k.property⟩ ∧
      ∀ a : W, rel W a k → ∃ d s, Tables (rel W) k P a d s ∧
        ∀ z : U, setIncl (rel U) z ⟨a.val,h a.property⟩ →
          ∃ t : W, rel W t s ∧ ∀ x : W, rel W x a →
            (x.val ∈ z.val ↔ ∃ q : W, q.val ∈ G ∧ graphValue (rel W) t x q)

/-- A family of ordinary names supported on pairs (check x, q)
injects into the table space even without assuming antichain sections. -/
def niceNameInjection : Prop :=
  ∀ {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} {k a P d s : A} {N : Names.Codes},
    modelsZF E → Core.satisfies E Core.choiceAx default →
    Tables E k P a d s → laws E N → ∀ o X : A,
    (∀ n, E n X → ∀ z, E z n →
      ∃ x, E x a ∧ ∃ c, check E N o x c ∧ ∃ q, E q P ∧ kuratowski E c q z) →
    injectsInto E X s

end Expected
end PC2D1.FND06.SmallForcing
