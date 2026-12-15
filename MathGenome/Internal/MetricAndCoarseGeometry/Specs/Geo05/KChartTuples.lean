import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGridUpdate
import Mathlib.Topology.MetricSpace.Contracting

/-! Weighted midpoint iteration for fixed endpoint chart tuples. -/

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Geo05.ChartTupleSpec

universe u
variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

open ChartGridSpec (Grid)
open GridUpdateSpec (Fixed IsUpdate)

/-- The weight vanishes at the two fixed endpoints. -/
def weight (j : Fin (n + 1)) : ℝ≥0 :=
  (j.val : ℝ≥0) * ((n - j.val : ℕ) : ℝ≥0)

/-- Division by the zero endpoint weights contributes zero to the maximum. -/
noncomputable def weightedDistance (p q : Fin (n + 1) → X) : ℝ≥0 :=
  Finset.univ.sup fun j => nndist (p j) (q j) / weight j

/-- The greatest of the interior factors (1-1/w_i). -/
noncomputable def factor (n : ℕ) : ℝ≥0 :=
  (Finset.univ.filter fun j : Fin (n + 1) => 0 < j.val ∧ j.val < n).sup
    fun j => 1 - 1 / weight j

abbrev Tuple (G : Grid o δ n) (y : X) := { p : Fin (n + 1) → X // Fixed G y p }

def weightType := ∀ {n : ℕ}, Fin (n + 1) → ℝ≥0
def weightedDistanceType := ∀ {X : Type u} [MetricSpace X] {n : ℕ},
  (Fin (n + 1) → X) → (Fin (n + 1) → X) → ℝ≥0
def factorType := ℕ → ℝ≥0

def completeWeightedMetric : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) (y : X),
    ∃ m : MetricSpace (Tuple G y),
      (∀ p q : Tuple G y, m.toDist.dist p q = (weightedDistance p.val q.val : ℝ)) ∧
      @CompleteSpace (Tuple G y) m.toUniformSpace

def contraction : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y : X},
    factor n < 1 ∧
    ∀ {p p' q q' : Fin (n + 1) → X}, Fixed G y p → Fixed G y p' →
      IsUpdate p q → IsUpdate p' q' →
      weightedDistance q q' ≤ factor n * weightedDistance p p'

def existsUniqueSolution : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) (y : X), dist y (G.vertices (Fin.last n)) ≤ δ →
    ∃! p : Fin (n + 1) → X, G.MidpointEquations y p

/-- Every simultaneous iteration from an allowed tuple converges to the solution. -/
def iterationConverges : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y : X} {p : Fin (n + 1) → X} {a : ℕ → Fin (n + 1) → X},
    G.MidpointEquations y p → Fixed G y (a 0) →
    (∀ k, IsUpdate (a k) (a (k + 1))) →
    Tendsto (fun k => (weightedDistance (a k) p : ℝ)) atTop (𝓝 0) ∧
    Tendsto a atTop (𝓝 p)

def solutionDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y y' : X} {p p' : Fin (n + 1) → X},
    G.MidpointEquations y p → G.MidpointEquations y' p' →
    ∀ j : Fin (n + 1), dist (p j) (p' j) ≤ (j.val : ℝ) / n * dist y y'

end Geo05.ChartTupleSpec
