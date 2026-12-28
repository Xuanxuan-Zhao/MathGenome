import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe w
namespace JointFoundations.FND02.Core.Prefix
open Inf
variable {M : Type w} [Nonempty M] (E : M → M → Prop)

def tree (z a r t v o l n b e : M) :=
  satisfies E (codeTree (0 : Fin 10) 1 2 3 4 5 6 7 8 9) ![a,r,t,v,o,l,n,b,e,z]

def model (f p d c i j : M) :=
  satisfies E (structureOn (0 : Fin 6) 1 2 3 4 5) ![f,p,d,c,i,j]

def holds (z d c i j : M) :=
  satisfies E (trueIn (0 : Fin 5) 1 2 3 4) ![z,d,c,i,j]

/-- Every model can be interpreted on the same carrier for the other list,
preserving the entire truth pattern at corresponding indices. -/
def transports (f p T F P U : M) :=
  ∀ d c i j, model E f p d c i j →
    ∃ I J, model E F P d c I J ∧
      ∀ x z Z, graphValue E T x z → graphValue E U x Z →
        (holds E z d c i j ↔ holds E Z d c I J)

def image (T a h : M) := ∀ z, E z h ↔ ∃ x, E x a ∧ graphValue E T x z

def checked (K z d c i j : M) :=
  ∃ a r t v o l n b e B W G u, tree E z a r t v o l n b e ∧
    E B K ∧ E W K ∧ E G K ∧ E u B ∧
    satisfies E (assignments (0 : Fin 3) 1 2) ![v,d,B] ∧
    satisfies E (rectangle (0 : Fin 3) 1 2) ![B,d,W] ∧
    satisfies E (table (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11) ![a,r,o,l,n,d,c,i,j,B,W,G] ∧
    satisfies E (holdsAt (0 : Fin 3) 1 2) ![G,t,u]

def bounded (μ f p h : M) :=
  injectsInto E h μ ∧ injectsInto E f μ ∧ injectsInto E p μ ∧
  (∀ s m, graphValue E f s m ∨ graphValue E p s m → injectsInto E m μ) ∧
  ∀ z, E z h → ∀ a r t v o l n b e, tree E z a r t v o l n b e →
    injectsInto E a μ ∧ injectsInto E v μ

/-- The prefix language may contain spare symbols. Both arity graphs are
subgraphs of the global arity graphs, and all sentences typecheck locally. -/
def smallModel (k K F P T α : M) :=
  ∃ h f p d c i j μ θ, image E T α h ∧ E h K ∧ E f K ∧ E p K ∧
    setIncl E f F ∧ setIncl E p P ∧
    satisfies E (theory (0 : Fin 4) 1 2 3) ![k,f,p,h] ∧
    E μ k ∧ satisfies E (infiniteCardinal (0 : Fin 1)) ![μ] ∧ bounded E μ f p h ∧
    E θ k ∧ satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ] ∧
    isOrdSet E d ∧ setIncl E d θ ∧ E d K ∧ E c K ∧ E i K ∧ E j K ∧
    model E f p d c i j ∧ ∀ z, E z h → holds E z d c i j ∧ checked E K z d c i j

end JointFoundations.FND02.Core.Prefix

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def smallPrefixes_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (s : α → M) (k f p h : α),
  satisfies E (stronglyInaccessible k) s →
  satisfies E (Inf.theory k f p h) s → satisfies E (equipotent h k) s →
  satisfies E (Inf.localModels k f p h) s →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u (s k) K →
  ∃ T F P U H,
    graphOn E T (s k) ∧ isRange E T (s h) ∧
    (∀ x y z, graphValue E T x z → graphValue E T y z → x = y) ∧
    graphOn E U (s k) ∧ isRange E U H ∧ setIncl E H K ∧
    (∀ x m, graphValue E F x m ∨ graphValue E P x m → E x (s k)) ∧
    satisfies E (Inf.theory (0 : Fin 4) 1 2 3) ![s k,F,P,H] ∧
    Prefix.transports E (s f) (s p) T F P U ∧ Prefix.transports E F P U (s f) (s p) T ∧
    (satisfies E (Inf.satisfiable f p h) s ↔
      satisfies E (Inf.satisfiable (0 : Fin 3) 1 2) ![F,P,H]) ∧
    ∀ β, E β (s k) → Prefix.smallModel E (s k) K F P U β

end Specs.JointFoundations.FND02
