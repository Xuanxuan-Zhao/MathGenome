import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

namespace YeChenII.BaseRepellingSpec

open DiskSpec RatdefsSpec DynSpec CyclesSpec

/-- Every open set meeting the Julia set meets infinitely many distinct repelling
cycles that are disjoint from the forward orbit of each prescribed point. -/
def repellingCycles_infinite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {U : Set S},
    IsOpen U → (U ∩ juliaSet f).Nonempty → ∀ P : Finset S,
    Set.Infinite {C : Cycle f | IsRepellingCycle C ∧ (U ∩ C.val).Nonempty ∧
      ∀ x ∈ P, Disjoint C.val (forwardOrbit f x)}

end YeChenII.BaseRepellingSpec
