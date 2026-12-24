import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs

noncomputable section

namespace YeChenII

@[inherit_doc CyclesSpec.Cycle]
abbrev Cycle {d : ℕ} (f : Rat d) : Type :=
  {C : Set S // ∃ a : S, ∃ p : ℕ, HasExactPeriod f a p ∧ C = forwardOrbit f a}

@[inherit_doc CyclesSpec.cycleOf]
def cycleOf {d : ℕ} (f : Rat d) (a : S) (ha : IsPeriodic f a) : Cycle f :=
  ⟨forwardOrbit f a, ⟨a, ha.choose, ha.choose_spec, rfl⟩⟩

@[inherit_doc CyclesSpec.returnMultiplierIn]
def returnMultiplierIn {d : ℕ} (chart : PartialEquiv S ℂ) (f : Rat d) (a : S)
    (p : ℕ) : ℂ :=
  deriv (fun z => chart (ratIterate f p (chart.symm z))) (chart a)

@[inherit_doc CyclesSpec.returnMultiplier]
def returnMultiplier {d : ℕ} (f : Rat d) (a : S) (p : ℕ) : ℂ :=
  returnMultiplierIn (D12Complex.sphereCoordinate (degreeCoordinate a)) f a p

@[inherit_doc CyclesSpec.cycleMultiplier]
def cycleMultiplier {d : ℕ} {f : Rat d} (C : Cycle f) : ℂ :=
  returnMultiplier f C.property.choose C.property.choose_spec.choose

@[inherit_doc CyclesSpec.IsAttractingCycle]
def IsAttractingCycle {d : ℕ} {f : Rat d} (C : Cycle f) : Prop := ‖cycleMultiplier C‖ < 1

def IsSuperattractingCycle {d : ℕ} {f : Rat d} (C : Cycle f) : Prop := cycleMultiplier C = 0

def IsRepellingCycle {d : ℕ} {f : Rat d} (C : Cycle f) : Prop := 1 < ‖cycleMultiplier C‖

@[inherit_doc CyclesSpec.IsParabolicCycle]
def IsParabolicCycle {d : ℕ} {f : Rat d} (C : Cycle f) : Prop :=
  ∃ k : ℕ, 0 < k ∧ cycleMultiplier C ^ k = 1

@[inherit_doc CyclesSpec.TendsToCycle]
def TendsToCycle {d : ℕ} {f : Rat d} (z : S) (C : Cycle f) : Prop :=
  Filter.Tendsto (fun n : ℕ => sphericalDistToSet (ratIterate f n z) C.val)
    Filter.atTop (nhds 0)

def cycleBasin {d : ℕ} {f : Rat d} (C : Cycle f) : Set S :=
  {z | TendsToCycle z C}

@[inherit_doc CyclesSpec.immediateBasinComponents]
def immediateBasinComponents {d : ℕ} {f : Rat d} (C : Cycle f) : Set (Set S) :=
  {U | IsAttractingCycle C ∧
    ∃ a ∈ C.val, a ∈ cycleBasin C ∧ U = connectedComponentIn (cycleBasin C) a}

end YeChenII
