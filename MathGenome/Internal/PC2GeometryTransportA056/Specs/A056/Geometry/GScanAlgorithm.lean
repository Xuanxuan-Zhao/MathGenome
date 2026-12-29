import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.List.Chain

noncomputable section
namespace A056.GScan

/-- Compare abscissas first, breaking ties by ordinates. -/
def lexLE (a b : E 2) : Bool :=
  if a 0 < b 0 then true else if a 0 = b 0 then decide (a 1 ≤ b 1) else false

def sort (xs : List (E 2)) := xs.mergeSort lexLE

def samePoint (a b : E 2) : Bool :=
  if a 0 = b 0 then decide (a 1 = b 1) else false

/-- Keep the last occurrence in each run. -/
def unique : List (E 2) → List (E 2)
  | a :: b :: xs =>
    if samePoint a b then unique (b :: xs) else a :: unique (b :: xs)
  | xs => xs

def turn (a b c : E 2) : ℝ :=
  (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0)

/-- Stack top is at the head. -/
def trim (c : E 2) : List (E 2) → List (E 2)
  | b :: a :: s =>
    if turn a b c ≤ 0 then trim c (a :: s) else b :: a :: s
  | s => s

def push (s : List (E 2)) (c : E 2) := c :: trim c s

def scan (xs : List (E 2)) := (xs.foldl push []).reverse

/-- Each chain supplies the initial endpoint of its traversal. -/
def joinChains (xs : List (E 2)) : List (E 2) :=
  match xs with
  | [] => []
  | [a] => [a]
  | _ :: _ :: _ => (scan xs).dropLast ++ (scan xs.reverse).dropLast

def hull (xs : List (E 2)) := joinChains (unique (sort xs))

/-- Unit charges for exact real comparisons and arithmetic only.
List manipulation and bookkeeping on natural numbers are outside this model. -/
def lexCost (a b : E 2) : ℕ :=
  if a 0 < b 0 then 1 else if a 0 = b 0 then 3 else 2

def mergeCost : List (E 2) → List (E 2) → ℕ
  | a :: xs, b :: ys => lexCost a b +
    (if lexLE a b then mergeCost xs (b :: ys) else mergeCost (a :: xs) ys)
  | _, _ => 0
termination_by xs ys => xs.length + ys.length

/-- Mirror List.mergeSort's contiguous ceiling/floor split.
The sorted sublists here describe the operands of the merge, not extra runs. -/
def sortCost (xs : List (E 2)) : ℕ :=
  if _h : 2 ≤ xs.length then
    let k := (xs.length + 1) / 2
    sortCost (xs.take k) + sortCost (xs.drop k) +
      mergeCost (sort (xs.take k)) (sort (xs.drop k))
  else 0
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

def uniqueCost : List (E 2) → ℕ
  | a :: b :: xs => (if a 0 = b 0 then 2 else 1) + uniqueCost (b :: xs)
  | _ => 0

/-- Four coordinate differences, two products, one subtraction, one comparison. -/
def trimCost (c : E 2) : List (E 2) → ℕ
  | b :: a :: s => 8 + (if turn a b c ≤ 0 then trimCost c (a :: s) else 0)
  | _ => 0

def scanCost (s : List (E 2)) : List (E 2) → ℕ
  | [] => 0
  | c :: xs => trimCost c s + scanCost (push s c) xs

def cost (xs : List (E 2)) : ℕ :=
  let ys := sort xs
  let zs := unique ys
  sortCost xs + uniqueCost ys + scanCost [] zs + scanCost [] zs.reverse

/-- K lies to the left and its contact with the line is exactly the edge. -/
def exposedEdge (K : Set (E 2)) (a b : E 2) : Prop :=
  a ≠ b ∧ (∀ x ∈ K, 0 ≤ turn a b x) ∧
    {x ∈ K | turn a b x = 0} = segment ℝ a b

/-- The nondegenerate traversal closes back to its first vertex. -/
def cyclicHull (P : Set (E 2)) (vs : List (E 2)) : Prop :=
  let K := convexHull ℝ P
  vs.Nodup ∧ {x | x ∈ vs} = K.extremePoints ℝ ∧
    match vs with
    | [] => P = ∅
    | [a] => P = {a}
    | [a,b] => a ≠ b ∧ K = segment ℝ a b
    | a :: b :: c :: rest =>
      (a :: b :: c :: (rest ++ [a])).IsChain (exposedEdge K)

end A056.GScan

namespace A056.GScanSpec

def lexLEType := E 2 → E 2 → Bool
def lexLEValue : lexLEType := GScan.lexLE
def sortType := List (E 2) → List (E 2)
def sortValue : sortType := GScan.sort
def samePointType := E 2 → E 2 → Bool
def samePointValue : samePointType := GScan.samePoint
def uniqueType := List (E 2) → List (E 2)
def uniqueValue : uniqueType := GScan.unique
def turnType := E 2 → E 2 → E 2 → ℝ
def turnValue : turnType := GScan.turn
def trimType := E 2 → List (E 2) → List (E 2)
def trimValue : trimType := GScan.trim
def pushType := List (E 2) → E 2 → List (E 2)
def pushValue : pushType := GScan.push
def scanType := List (E 2) → List (E 2)
def scanValue : scanType := GScan.scan
def joinChainsType := List (E 2) → List (E 2)
def joinChainsValue : joinChainsType := GScan.joinChains
def hullType := List (E 2) → List (E 2)
def hullValue : hullType := GScan.hull
def lexCostType := E 2 → E 2 → ℕ
def lexCostValue : lexCostType := GScan.lexCost
def mergeCostType := List (E 2) → List (E 2) → ℕ
def mergeCostValue : mergeCostType := GScan.mergeCost
def sortCostType := List (E 2) → ℕ
def sortCostValue : sortCostType := GScan.sortCost
def uniqueCostType := List (E 2) → ℕ
def uniqueCostValue : uniqueCostType := GScan.uniqueCost
def trimCostType := E 2 → List (E 2) → ℕ
def trimCostValue : trimCostType := GScan.trimCost
def scanCostType := List (E 2) → List (E 2) → ℕ
def scanCostValue : scanCostType := GScan.scanCost
def costType := List (E 2) → ℕ
def costValue : costType := GScan.cost
def exposedEdgeType := Set (E 2) → E 2 → E 2 → Prop
def exposedEdgeValue : exposedEdgeType := GScan.exposedEdge
def cyclicHullType := Set (E 2) → List (E 2) → Prop
def cyclicHullValue : cyclicHullType := GScan.cyclicHull

end A056.GScanSpec
