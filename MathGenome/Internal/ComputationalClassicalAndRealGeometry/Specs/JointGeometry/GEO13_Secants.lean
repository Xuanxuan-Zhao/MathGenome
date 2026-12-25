import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_06
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.JointGeometry.GEO13_Secants

open JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_C01_06 (leftCoords rightCoords)
open Filter
open scoped Topology

noncomputable section

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- The Euclidean norm on coordinate tuples. -/
def euclideanNorm {n : ℕ} (x : Coordinates n) : ℝ := ‖WithLp.toLp 2 x‖

/-- The normalized secant graph, with the input coordinates followed by the output coordinates. -/
def secantGraph {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n) :
    Set (Coordinates (n + n)) :=
  {z | leftCoords z ∈ S ∧ leftCoords z ≠ a ∧
    rightCoords z = (euclideanNorm (leftCoords z - a))⁻¹ • (leftCoords z - a)}

def directions {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n) : Set (Coordinates n) :=
  {u | euclideanNorm u = 1 ∧ Fin.append a u ∈ closure (secantGraph S a)}

def tangentCone {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n) : Set (Coordinates n) :=
  {v | v = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ u ∈ directions S a, v = r • u}

def EuclideanNormType := ∀ {n : ℕ}, Coordinates n → ℝ
def SecantGraphType := ∀ {n : ℕ}, Set (Coordinates n) → Coordinates n → Set (Coordinates (n + n))
def DirectionSetType := ∀ {n : ℕ}, Set (Coordinates n) → Coordinates n → Set (Coordinates n)

def SecantGraphSemialgebraic : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n),
    IsSemialgebraic S → IsSemialgebraic (secantGraph S a)

def DirectionsClosed : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n), IsClosed (directions S a)

def DirectionsSemialgebraic : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n),
    IsSemialgebraic S → IsSemialgebraic (directions S a)

def ConeClosedSemialgebraic : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n),
    IsSemialgebraic S → a ∈ closure S →
    IsClosed (tangentCone S a) ∧ IsSemialgebraic (tangentCone S a)

def ConeSequence : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a v : Coordinates n),
    IsSemialgebraic S → a ∈ closure S → v ≠ 0 →
    (v ∈ tangentCone S a ↔
      ∃ (x : ℕ → Coordinates n) (s : ℕ → ℝ),
        (∀ i, x i ∈ S) ∧ Tendsto x atTop (𝓝 a) ∧
        (∀ i, 0 < s i) ∧ Tendsto s atTop (𝓝 0) ∧
        Tendsto (fun i => (s i)⁻¹ • (x i - a)) atTop (𝓝 v))

def DirectionsIsolated : Prop :=
  ∀ {n : ℕ} (S : Set (Coordinates n)) (a : Coordinates n),
    a ∉ closure (S \ {a}) → directions S a = ∅

end

end Specs.JointGeometry.GEO13_Secants
