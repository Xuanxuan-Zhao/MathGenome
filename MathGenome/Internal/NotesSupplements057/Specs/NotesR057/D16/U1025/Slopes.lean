import Mathlib.Analysis.Convex.Deriv

/-! R057-D16-1025. One-sided supports and comparison on the logarithmic scale. -/
namespace NotesR057.D16.U1025.Spec
open Set

def RightSupports : Prop :=
  ∀ F : ℝ → ℝ, Monotone F → ConvexOn ℝ univ F →
    let d := fun x => derivWithin F (Ioi x) x
    (∀ x, 0 ≤ d x) ∧ Monotone d ∧ ∀ x y, F x + d x * (y - x) ≤ F y

def ConvexSumOfPrefixSums : Prop :=
  ∀ (n : ℕ) (a b : ℕ → ℝ), AntitoneOn a (Set.Iio n) →
    (∀ k ≤ n, ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range k, b i) →
    ∀ F : ℝ → ℝ, Monotone F → ConvexOn ℝ univ F →
    ∑ i ∈ Finset.range n, F (a i) ≤ ∑ i ∈ Finset.range n, F (b i)

def PositivePartExample : Prop :=
  let F := fun t : ℝ => max 0 t
  Monotone F ∧ ConvexOn ℝ univ F ∧ ¬ DifferentiableAt ℝ F 0

end NotesR057.D16.U1025.Spec
