import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData

noncomputable section
namespace JointExpansions.AN13

/-- Zero-based indexing, with insertion at position j+1. -/
def insertionWeight (t : List ℝ) (r j : ℕ) (y : ℝ) (i : ℕ) : ℝ :=
  if i+r ≤ j then 1 else if i ≤ j then
    (y - knot t i) / (knot t (i+r) - knot t i) else 0

def refinedCoeff (t : List ℝ) (r j : ℕ) (y : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - insertionWeight t r j y i) * c (i-1) + insertionWeight t r j y i * c i

/-- Only the index bounds implied by clamping are needed. The arbitrary extension
of c beyond the old coefficient range is multiplied by zero. -/
def splineRefineType : Prop :=
  ∀ (t : List ℝ) (r j : ℕ) (y : ℝ), t.Pairwise (· ≤ ·) →
    r ≤ j → j < t.length - (r+1) → knot t j ≤ y → y < knot t (j+1) →
    ∀ (c : ℕ → ℝ) (x : ℝ),
    (∑ i ∈ Finset.range (t.length - (r+1)), c i * bspline t r i x) =
    ∑ i ∈ Finset.range (t.length - (r+1) + 1),
      refinedCoeff t r j y c i * bspline (t.insertIdx (j+1) y) r i x

end JointExpansions.AN13
