import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

namespace YeChenII.BasePeriodicSpec

open DiskSpec RatdefsSpec CyclesSpec

/-- The set of attracting and parabolic cycles of a rational map is finite. -/
def attractingOrParabolicCycles_finite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    {C : Cycle f | IsAttractingCycle C ∨ IsParabolicCycle C}.Finite

/-- Each parabolic cycle attracts every point of some nonempty open set. -/
def parabolicCycle_attracts_open_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (C : Cycle f), 2 ≤ d → IsParabolicCycle C →
    ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧ U ⊆ cycleBasin C

end YeChenII.BasePeriodicSpec
