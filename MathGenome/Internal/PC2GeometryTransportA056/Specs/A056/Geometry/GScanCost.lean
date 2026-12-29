import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanAlgorithm
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card

namespace A056.GScanCostSpec
open GScan

def recurrence : Prop :=
  ∀ xs : List (E 2), 2 ≤ xs.length →
    let k := (xs.length + 1) / 2
    sortCost xs ≤ sortCost (xs.take k) + sortCost (xs.drop k) + 3 * xs.length

def sorting : Prop :=
  ∀ xs : List (E 2), sortCost xs ≤ 3 * xs.length * Nat.clog 2 xs.length

def deduplication : Prop :=
  ∀ xs : List (E 2), uniqueCost xs ≤ 2 * xs.length ∧ (unique xs).length ≤ xs.length

/-- Each pop consumes a stack entry. Each push supplies one new entry
and can incur at most one final unsuccessful turn test. -/
def scanning : Prop :=
  ∀ s xs : List (E 2), scanCost s xs + 8 * (xs.foldl push s).length ≤
    8 * s.length + 16 * xs.length

def listBound : Prop :=
  ∀ xs : List (E 2), cost xs ≤ 37 * xs.length * Nat.clog 2 (xs.length + 1)

def setBound : Prop :=
  ∀ (P : Set (E 2)) (n : ℕ), P.Finite → P.ncard = n →
    ∀ xs : List (E 2), xs.Nodup → {x | x ∈ xs} = P →
      cost xs ≤ 37 * n * Nat.clog 2 (n + 1)

end A056.GScanCostSpec
