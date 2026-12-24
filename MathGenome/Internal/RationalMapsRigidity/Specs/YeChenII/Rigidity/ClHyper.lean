import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

namespace YeChenII.ClHyperSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (criticalSet localDegree)
open CyclesSpec (Cycle IsAttractingCycle TendsToCycle)

abbrev mapPredicate_type := {d : ℕ} → Rat d → Prop

/-- In degree at least two, every critical point tends to an attracting cycle.
Attracting cycles include those with multiplier zero. -/
def Hyperbolic : mapPredicate_type := fun f =>
  ∀ c ∈ criticalSet Set.univ f.val,
    ∃ C : Cycle f, IsAttractingCycle C ∧ TendsToCycle c C

/-- The orbit points indexed by critical point and nonnegative time are pairwise distinct. -/
def NoCriticalOrbitRelations : mapPredicate_type := fun f =>
  Function.Injective
    (fun p : (↥(criticalSet (Set.univ : Set S) f.val)) × ℕ =>
      ratIterate f p.2 p.1.val)

/-- Each critical point has local degree two, and their iterates have no relations. -/
def Generic : mapPredicate_type := fun f =>
  (∀ c ∈ criticalSet Set.univ f.val, localDegree f.val c = 2) ∧
    NoCriticalOrbitRelations f

end YeChenII.ClHyperSpec
