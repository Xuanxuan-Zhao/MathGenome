import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn

namespace YeChenII

@[inherit_doc HiActiveDefsSpec.orbitOmegaLimit]
def orbitOmegaLimit : DynSpec.orbit_type := fun f x =>
  ⋂ l : ℕ, closure ((fun j => ratIterate f j x) '' Set.Ici l)

@[inherit_doc HiActiveDefsSpec.activeCriticalSet]
noncomputable def activeCriticalSet : DynSpec.orbit_type := fun f x =>
  orbitOmegaLimit f x ∩ criticalSet Set.univ f.val

@[inherit_doc HiActiveDefsSpec.inactiveCriticalSet]
noncomputable def inactiveCriticalSet : DynSpec.orbit_type := fun f x =>
  criticalSet Set.univ f.val \ activeCriticalSet f x

end YeChenII
