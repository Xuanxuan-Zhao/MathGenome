import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingConventions

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.Reduction
namespace Specs.JointFoundations.FND02.MAProjection

def atomicProjection : Prop :=
  ∀ {A : Type w} [Nonempty A] {E : A → A → Prop} {P R U V f r : A}
    {C : Atomic.Codes} {c : ClassRec.Rel 1},
    modelsZF E → isPreorder E P R → isPreorder E U V →
    Iterations.Projection E P R U V f r →
    clauses E C P R → clauses E C U V →
    translates E P U (graphValue E f) (trName E c f) →
    ∀ x y u v, isName E P x → isName E P y → trName E c f x u → trName E c f y v →
    ∀ a p, graphValue E r a p →
      (test E C.equal P R x y p ↔ test E C.equal U V u v a) ∧
      (test E C.member P R x y p ↔ test E C.member U V u v a) ∧
      (test E C.inclusion P R x y p ↔ test E C.inclusion U V u v a)

def checkProjection : Prop :=
  ∀ {A : Type w} [Nonempty A] {E : A → A → Prop} {P R U V f r : A}
    {N : Names.Codes} {c : ClassRec.Rel 1},
    modelsZF E → isPreorder E P R → isPreorder E U V →
    Iterations.Projection E P R U V f r →
    translates E P U (graphValue E f) (trName E c f) → laws E N →
    ∀ t s, greatest E P R t → greatest E U V s → graphValue E f t s →
    ∀ z x, check E N t z x → ∀ u, trName E c f x u ↔ check E N s z u

end Specs.JointFoundations.FND02.MAProjection
