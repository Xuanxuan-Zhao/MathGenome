import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.InfinitaryLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CompleteFilters

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Inf
namespace Specs.JointFoundations.FND02

/-- FND02-D02-05, (1) iff (3). The local models are in the given
signature. No cardinality bound is imposed on the signature or theory. -/
def strongCompactness_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ k, satisfies E (uncountableRegular ()) (fun _ => k) →
  ((∀ X F, properPowerFilter E X F → kappaComplete E k X F →
    ∃ U, powerUltrafilter E X U ∧ kappaComplete E k X U ∧ boolSubset E F U) ↔
   (∀ f p T, satisfies E (theory 0 1 2 3) ![k,f,p,T] →
      satisfies E (localModels 0 1 2 3) ![k,f,p,T] →
      satisfies E (satisfiable 0 1 2) ![f,p,T]))

end Specs.JointFoundations.FND02
