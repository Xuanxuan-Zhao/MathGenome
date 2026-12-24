import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.NormalDefs
import Mathlib.Topology.Connected.Basic

namespace YeChenII.DynSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)

abbrev iterateFamily_type := {d : ℕ} → Rat d → Set (S → S)

def iterateFamily : iterateFamily_type := fun f => Set.range (ratIterate f)

abbrev dynamicalSet_type := {d : ℕ} → Rat d → Set S

/-- The union of the open sets on which the family of iterates is normal. -/
def fatouSet : dynamicalSet_type := fun f =>
  ⋃₀ {U : Set S | NormalSpec.NormalOn U (iterateFamily f)}

def juliaSet : dynamicalSet_type := fun f => (fatouSet f)ᶜ

abbrev orbit_type := {d : ℕ} → Rat d → S → Set S

/-- The connected component of the Fatou set through a Fatou point.
For a point outside the Fatou set this gives the empty set. -/
noncomputable def fatouComponent : orbit_type := fun f x =>
  connectedComponentIn (fatouSet f) x

/-- All nonnegative iterates of the starting point. -/
def forwardOrbit : orbit_type := fun f x => Set.range (fun n => ratIterate f n x)

/-- All points mapping to the start point under some nonnegative iterate. -/
def backwardOrbit : orbit_type := fun f x => {y | ∃ n : ℕ, ratIterate f n y = x}

abbrev exactPeriod_type := {d : ℕ} → Rat d → S → ℕ → Prop

/-- The period is the least strictly positive return time. -/
def HasExactPeriod : exactPeriod_type := fun f x n =>
  0 < n ∧ ratIterate f n x = x ∧
    ∀ m : ℕ, 0 < m → m < n → ratIterate f m x ≠ x

abbrev pointPredicate_type := {d : ℕ} → Rat d → S → Prop

def IsPeriodic : pointPredicate_type := fun f x => ∃ n : ℕ, HasExactPeriod f x n

/-- The forward orbit reaches a periodic point, possibly at time zero. -/
def IsPreperiodic : pointPredicate_type := fun f x => ∃ n : ℕ, IsPeriodic f (ratIterate f n x)

end YeChenII.DynSpec
