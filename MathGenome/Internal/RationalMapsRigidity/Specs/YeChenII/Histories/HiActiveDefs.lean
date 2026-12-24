import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.HiActiveDefsSpec

open YeChenII.DynSpec (orbit_type)
open YeChenII.RatdefsSpec (ratIterate)
open YeChenII.DegreeDefsSpec (criticalSet)

/-- The intersection of the closures of all forward orbit tails of the marked point.
In the application this set can equal the entire Julia set. -/
def orbitOmegaLimit : orbit_type := fun f x =>
  ⋂ l : ℕ, closure ((fun j => ratIterate f j x) '' Set.Ici l)

/-- The critical points of the sphere map in the marked point's omega-limit set. -/
noncomputable def activeCriticalSet : orbit_type := fun f x =>
  orbitOmegaLimit f x ∩ criticalSet Set.univ f.val

/-- The critical points of the sphere map outside the active set. -/
noncomputable def inactiveCriticalSet : orbit_type := fun f x =>
  criticalSet Set.univ f.val \ activeCriticalSet f x

end YeChenII.HiActiveDefsSpec
