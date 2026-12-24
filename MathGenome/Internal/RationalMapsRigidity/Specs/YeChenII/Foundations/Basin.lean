import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents

open Set

namespace YeChenII.BasinSpec

open RatdefsSpec (Rat)
open DynSpec (fatouComponent)
open CyclesSpec (Cycle IsAttractingCycle cycleBasin immediateBasinComponents)
open DegreeDefsSpec (criticalSet)

/-- The Fatou component through a point of an attracting cycle is the
component of the basin through that point. -/
def immediateBasinComponent_eq_fatouComponent_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {C : Cycle f}, IsAttractingCycle C →
    ∀ a ∈ C.val, connectedComponentIn (cycleBasin C) a = fatouComponent f a

/-- Some immediate component of each attracting cycle contains a critical
point of the original map. The attracting condition permits zero multiplier. -/
def attractingCycle_has_criticalPoint_type : Prop :=
  ∀ {d : ℕ} {f : Rat d}, 2 ≤ d → ∀ {C : Cycle f}, IsAttractingCycle C →
    ∃ U ∈ immediateBasinComponents C, ∃ c ∈ U, c ∈ criticalSet univ f.val

/-- A rational map of degree at least two has finitely many attracting cycles. -/
def attractingCycles_finite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → {C : Cycle f | IsAttractingCycle C}.Finite

end YeChenII.BasinSpec
