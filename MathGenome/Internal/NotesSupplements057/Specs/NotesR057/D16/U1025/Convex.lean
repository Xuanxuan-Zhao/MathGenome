import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace NotesR057.D16.U1025.Spec

/-- D16, chapter 35, item 1025. Finite comparison including zero tails. -/
def LogMajorizationBridge : Prop :=
  ∀ (n : ℕ) (x y : ℕ → ℝ),
    (∀ i < n, 0 ≤ x i) → (∀ i < n, 0 ≤ y i) →
    AntitoneOn x (Set.Iio n) →
    (∀ k ≤ n, (∏ i ∈ Finset.range k, x i) ≤ ∏ i ∈ Finset.range k, y i) →
    ∀ g : ℝ → ℝ, g 0 = 0 → (∀ t, 0 ≤ t → 0 ≤ g t) →
    Monotone (fun t => g (Real.exp t)) →
    ConvexOn ℝ Set.univ (fun t => g (Real.exp t)) →
    (∑ i ∈ Finset.range n, g (x i)) ≤ ∑ i ∈ Finset.range n, g (y i)

end NotesR057.D16.U1025.Spec
