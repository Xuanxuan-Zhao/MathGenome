import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallPrefixes

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Inf
namespace Specs.JointFoundations.FND02.PrefixNames

variable {M : Type w} [Nonempty M] (E : M → M → Prop)

def labels (a o n w m V C U : M) : Prop :=
  graphOn E U a ∧
  (∀ x S, graphValue E U x S → E S V ∨ setIncl E S V ∨ E S C) ∧
  ∀ x, E x a →
    (satisfies E (op0 (0 : Fin 2) 1) ![o,x] →
      satisfies E (varMatch (0 : Fin 4) 1 2 3) ![w,n,U,x]) ∧
    ((satisfies E (op7 (0 : Fin 2) 1) ![o,x] ∨ satisfies E (op8 (0 : Fin 2) 1) ![o,x]) →
      satisfies E (blockMatch (0 : Fin 4) 1 2 3) ![w,n,U,x] ∧
      ∀ S, graphValue E U x S → setIncl E S V) ∧
    ((satisfies E (op1 (0 : Fin 2) 1) ![o,x] ∨ satisfies E (op2 (0 : Fin 2) 1) ![o,x]) →
      ∀ s S, graphValue E n x s → graphValue E U x S → graphValue E m s S)

def same (d h H : M) : Prop :=
  ∀ x X, graphValue E d x X → ∀ u, graphValue E h x u ↔ graphValue E H X u

def recode_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ k f p a r t v o l n b e d A w V m D C,
  satisfies E (expression (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11) ![k,f,p,a,r,t,v,o,l,n,b,e] →
  satisfies E (isoMap (0 : Fin 3) 1 2) ![d,a,A] →
  satisfies E (isoMap (0 : Fin 3) 1 2) ![w,v,V] →
  satisfies E (isoMap (0 : Fin 3) 1 2) ![m,D,C] →
  (∀ x s, graphValue E n x s → E s D) →
  (∃ U, labels E a o n w m V C U) ∧
  ∀ U, labels E a o n w m V C U →
  ∀ R O N Yctx,
  satisfies E (relationOn (0 : Fin 2) 1) ![A,R] →
  (∀ y Y x X, graphValue E d y Y → graphValue E d x X →
    (graphValue E r y x ↔ graphValue E R Y X)) →
  graphOn E O A → graphOn E N A → graphOn E Yctx A →
  same E d o O → same E d U N →
  (∀ x X u W, graphValue E d x X → graphValue E e x u → graphValue E Yctx X W →
    Prefix.image E w u W) →
  (∀ X W, E X A → graphValue E Yctx X W → setIncl E W V ∧
    satisfies E (scopeAt (0 : Fin 6) 1 2 3 4 5) ![R,O,N,X,W,Yctx]) ∧
  ∀ T u W, graphValue E d t T → graphValue E e t u → (∀ z, ¬ E z u) →
    graphValue E Yctx T W → ∀ z, ¬ E z W

end Specs.JointFoundations.FND02.PrefixNames
