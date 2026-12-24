import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section

namespace YeChenII.CyclesSpec

open DiskSpec (S sphericalDistToSet)
open DynSpec (HasExactPeriod IsPeriodic forwardOrbit)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (degreeCoordinate)

abbrev Cycle_type := {d : ℕ} → Rat d → Type

/-- A periodic orbit as a set of points, with no distinguished starting point. -/
abbrev Cycle : Cycle_type := fun f =>
  {C : Set S // ∃ a : S, ∃ p : ℕ, HasExactPeriod f a p ∧ C = forwardOrbit f a}

abbrev cycleOf_type := ∀ {d : ℕ} (f : Rat d) (a : S), IsPeriodic f a → Cycle f

/-- The cycle through a periodic point. -/
def cycleOf : cycleOf_type := fun f a ha =>
  ⟨forwardOrbit f a, ⟨a, ha.choose, ha.choose_spec, rfl⟩⟩

abbrev returnMultiplierIn_type :=
  {d : ℕ} → PartialEquiv S ℂ → Rat d → S → ℕ → ℂ

/-- The complex derivative of the return in the same chart at source and target.
Use this at a point fixed by the stated iterate and in the chart's source. -/
def returnMultiplierIn : returnMultiplierIn_type := fun chart f a p =>
  deriv (fun z => chart (ratIterate f p (chart.symm z))) (chart a)

abbrev returnMultiplier_type := {d : ℕ} → Rat d → S → ℕ → ℂ

/-- The return derivative in the finite chart or the reciprocal chart at infinity. -/
def returnMultiplier : returnMultiplier_type := fun f a p =>
  returnMultiplierIn (D12Complex.sphereCoordinate (degreeCoordinate a)) f a p

abbrev cycleMultiplier_type := {d : ℕ} → {f : Rat d} → Cycle f → ℂ

/-- Differentiate the first return at a chosen representative of the orbit. -/
def cycleMultiplier : cycleMultiplier_type := fun {_d} {f} C =>
  returnMultiplier f C.property.choose C.property.choose_spec.choose

abbrev cyclePredicate_type := {d : ℕ} → {f : Rat d} → Cycle f → Prop

/-- This includes cycles whose multiplier vanishes. -/
def IsAttractingCycle : cyclePredicate_type := fun C => ‖cycleMultiplier C‖ < 1

def IsSuperattractingCycle : cyclePredicate_type := fun C => cycleMultiplier C = 0

def IsRepellingCycle : cyclePredicate_type := fun C => 1 < ‖cycleMultiplier C‖

/-- The multiplier is a root of unity of some positive order. -/
def IsParabolicCycle : cyclePredicate_type := fun C =>
  ∃ k : ℕ, 0 < k ∧ cycleMultiplier C ^ k = 1

abbrev TendsToCycle_type := {d : ℕ} → {f : Rat d} → S → Cycle f → Prop

/-- The spherical distance from the forward orbit to the cycle tends to zero. -/
def TendsToCycle : TendsToCycle_type := fun {_d} {f} z C =>
  Filter.Tendsto (fun n : ℕ => sphericalDistToSet (ratIterate f n z) C.val)
    Filter.atTop (nhds 0)

abbrev cycleBasin_type := {d : ℕ} → {f : Rat d} → Cycle f → Set S

def cycleBasin : cycleBasin_type := fun C => {z | TendsToCycle z C}

abbrev immediateBasinComponents_type := {d : ℕ} → {f : Rat d} → Cycle f → Set (Set S)

/-- The components of an attracting basin that contain points of its cycle. -/
def immediateBasinComponents : immediateBasinComponents_type := fun C =>
  {U | IsAttractingCycle C ∧
    ∃ a ∈ C.val, a ∈ cycleBasin C ∧ U = connectedComponentIn (cycleBasin C) a}

end YeChenII.CyclesSpec
