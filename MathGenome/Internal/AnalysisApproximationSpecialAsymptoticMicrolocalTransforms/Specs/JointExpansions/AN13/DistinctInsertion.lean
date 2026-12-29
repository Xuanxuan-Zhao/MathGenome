import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData

namespace JointExpansions.AN13

/-- Zero-based j is the last index before the inserted knot. -/
def distinctInsertionType : Prop :=
  ∀ (t : List ℝ) (r i j : ℕ) (y x : ℝ),
    validIndex t r i →
    (∀ a b : ℕ, i ≤ a → a < b → b ≤ i+r+1 → knot t a < knot t b) →
    i ≤ j → j ≤ i+r → knot t j < y → y < knot t (j+1) →
    x ∉ t → x ≠ y →
    let s := t.insertIdx (j+1) y
    bspline t r i x =
      (y - knot t i) / (max y (knot t (i+r)) - knot t i) * bspline s r i x +
      (knot t (i+r+1) - y) / (knot t (i+r+1) - min y (knot t (i+1))) *
        bspline s r (i+1) x

end JointExpansions.AN13
