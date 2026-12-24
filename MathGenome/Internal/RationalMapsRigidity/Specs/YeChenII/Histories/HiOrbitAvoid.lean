import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveDefs

namespace YeChenII.HiOrbitAvoidSpec

open DiskSpec (S sphericalDist)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet forwardOrbit)
open DegreeDefsSpec (criticalSet)
open HiActiveDefsSpec (orbitOmegaLimit activeCriticalSet inactiveCriticalSet)

/-- The marked omega-limit set is compact and forward invariant in the Julia set.
One positive spherical distance bound applies to the marked orbit and to every
orbit starting at an active critical point. -/
def orbitAvoid_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (f : Rat d) (x : S),
    x ∈ juliaSet f → Disjoint (forwardOrbit f x) (criticalSet Set.univ f.val) →
    IsCompact (orbitOmegaLimit f x) ∧
    Set.MapsTo f.val (orbitOmegaLimit f x) (orbitOmegaLimit f x) ∧
    orbitOmegaLimit f x ⊆ juliaSet f ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ n c, c ∈ inactiveCriticalSet f x → δ ≤ sphericalDist (ratIterate f n x) c) ∧
      (∀ p ∈ activeCriticalSet f x, ∀ n c, c ∈ inactiveCriticalSet f x →
        δ ≤ sphericalDist (ratIterate f n p) c)

end YeChenII.HiOrbitAvoidSpec
