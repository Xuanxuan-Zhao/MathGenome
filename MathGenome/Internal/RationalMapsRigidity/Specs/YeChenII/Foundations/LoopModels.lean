import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Path

open scoped unitInterval

namespace YeChenII.LoopModelsSpec

/-- The directed area of the parallelogram spanned by two plane vectors. -/
def determinant (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- A polygonal traversal with equally spaced knots. The path in the subtype
ensures all of its edges lie in the original domain. -/
def Polygonal {U : Set ℂ} {u : U} (q : Path u u) {n : ℕ}
    (v : Fin (n + 1) → ℂ) : Prop :=
  0 < n ∧ v 0 = (u : ℂ) ∧ v (Fin.last n) = (u : ℂ) ∧
    ∀ (i : Fin n) (t : I), (i : ℝ) ≤ (n : ℝ) * (t : ℝ) →
      (n : ℝ) * (t : ℝ) ≤ (i : ℝ) + 1 →
        (q t : ℂ) = AffineMap.lineMap (v i.castSucc) (v i.succ)
          ((n : ℝ) * (t : ℝ) - (i : ℝ))

def edge {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) : Set ℂ :=
  segment ℝ (v i.castSucc) (v i.succ)

def edgeInterior {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) : Set ℂ :=
  openSegment ℝ (v i.castSucc) (v i.succ)

/-- Distinct vertices modulo closure, isolated edge intersections, no vertex
in the interior of an edge, and only transverse double crossings away from vertices. -/
def GeneralPosition {n : ℕ} (v : Fin (n + 1) → ℂ) : Prop :=
  Function.Injective (fun i : Fin n => v i.castSucc) ∧
  (∀ i j : Fin n, i ≠ j → (edge v i ∩ edge v j).Subsingleton) ∧
  (∀ (i : Fin n) (j : Fin (n + 1)), v j ∉ edgeInterior v i) ∧
  (∀ (i j : Fin n) (z : ℂ), i ≠ j → z ∈ edgeInterior v i →
    z ∈ edgeInterior v j → determinant (v i.succ - v i.castSucc)
      (v j.succ - v j.castSucc) ≠ 0) ∧
  (∀ (i j k : Fin n) (z : ℂ), i ≠ j → i ≠ k → j ≠ k →
    z ∈ edgeInterior v i → z ∈ edgeInterior v j → z ∉ edgeInterior v k)

def polygonalRepresentative_type : Prop :=
  ∀ (U : Set ℂ), DiskSpec.IsDomain U → ∀ (u : U) (p : Path u u),
    ∃ (q : Path u u) (n : ℕ) (v : Fin (n + 1) → ℂ),
      p.Homotopic q ∧ Polygonal q v ∧ GeneralPosition v ∧
      (∀ i : Fin (n + 1), 0 < i.val → i.val < n →
        ∃ a b : ℚ, (v i).re = (a : ℝ) ∧ (v i).im = (b : ℝ)) ∧
      {st : I × I | st.1 < st.2 ∧ q st.1 = q st.2}.Finite

def countableBasedLoops_type : Prop :=
  ∀ (U : Set ℂ), DiskSpec.IsDomain U → ∀ u : U, Countable (Path.Homotopic.Quotient u u)

end YeChenII.LoopModelsSpec
