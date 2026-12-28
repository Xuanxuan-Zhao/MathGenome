import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CodedLos
import Mathlib.Data.Fin.VecNotation

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Los
open JointFoundations.FND02.Core.Inf
namespace Specs.JointFoundations.FND02
noncomputable section
variable {M : Type w} [Nonempty M] (E : M → M → Prop)

def modelAt (f p d c h r : M) :=
  satisfies E (structureOn 0 1 2 3 4 5) ![f,p,d,c,h,r]

def evalAt (a r o l n v d c h j T : M) :=
  satisfies E (evaluation 0 1 2 3 4 5 6 7 8 9 10) ![a,r,o,l,n,v,d,c,h,j,T]

def infOp (h c s u y : M) :=
  satisfies E (operation 0 1 2 3 4) ![h,c,s,u,y]

def infRel (j s u : M) :=
  satisfies E (predicate 0 1 2) ![j,s,u]

def infHolds (T x u : M) :=
  satisfies E (holdsAt 0 1 2) ![T,x,u]

-- finiteSeq is a function graph with specified domain and bounded range.
-- Neither the arity m nor the alphabet v is required to be finite.
def infinitaryLos_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ k I U, satisfies E (uncountableRegular ()) (fun _ => k) →
  ¬ voidSet E I → powerUltrafilter E I U → kappaComplete E k I U →
  ∀ f p, satisfies E (signature 0 1 2) ![k,f,p] →
  ∀ D C H J, graphOn E D I → graphOn E C I → graphOn E H I → graphOn E J I →
  (∀ i, E i I → modelAt E f p (atG E D i) (atG E C i) (atG E H i) (atG E J i)) →
  ∃ S Q π h j, QuotientData E I U D S Q π ∧ E C S ∧
    modelAt E f p Q (atG E π C) h j ∧
    (∀ v t, finiteSeq E Q v t → ∃ u, finiteSeq E S v u ∧ project E π v u = t) ∧
    (∀ s m, graphValue E f s m → ∀ u, finiteSeq E S m u →
      ∃ y, E y S ∧
        (∀ i, E i I → infOp E (atG E H i) (atG E C i) s (row E m u i) (atG E y i)) ∧
        infOp E h (atG E π C) s (project E π m u) (atG E π y)) ∧
    (∀ s m, graphValue E p s m → ∀ u, finiteSeq E S m u →
      (infRel E j s (project E π m u) ↔
        Large E I U fun i => infRel E (atG E J i) s (row E m u i))) ∧
    ∀ a r t v o l n b e, satisfies E (expression 0 1 2 3 4 5 6 7 8 9 10 11)
      ![k,f,p,a,r,t,v,o,l,n,b,e] →
    ∃ T W, evalAt E a r o l n v Q (atG E π C) h j T ∧ graphOn E W I ∧
      (∀ i, E i I → evalAt E a r o l n v (atG E D i) (atG E C i)
        (atG E H i) (atG E J i) (atG E W i)) ∧
      ∀ x, E x a → ∀ u, finiteSeq E S v u →
        (E x b → ∃ y, E y S ∧
          (∀ i, E i I → graphValue E (atG E (atG E W i) x) (row E v u i) (atG E y i)) ∧
          graphValue E (atG E T x) (project E π v u) (atG E π y)) ∧
        (¬ E x b → (infHolds E T x (project E π v u) ↔
          Large E I U fun i => infHolds E (atG E W i) x (row E v u i)))
end
end Specs.JointFoundations.FND02
