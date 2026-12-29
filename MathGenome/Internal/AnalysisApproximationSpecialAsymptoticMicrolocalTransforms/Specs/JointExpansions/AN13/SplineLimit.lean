import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
namespace JointExpansions.AN13.SplineLimit
open Filter Topology Polynomial Set

/-- Polynomial on the open span with left index j. -/
def piece (t : List ℝ) (j : ℕ) : ℕ → ℕ → ℝ[X]
  | 0, i => if i = j then 1 else 0
  | r+1, i =>
    (X - C (knot t i)) * C (knot t (i+r+1) - knot t i)⁻¹ * piece t j r i +
    (C (knot t (i+r+2)) - X) * C (knot t (i+r+2) - knot t (i+1))⁻¹ *
      piece t j r (i+1)

def Approaches (T : ℕ → List ℝ) (t : List ℝ) : Prop :=
  (∀ n, (T n).length = t.length ∧ (T n).Pairwise (· < ·)) ∧
  ∀ i, i < t.length → Tendsto (fun n => knot (T n) i) atTop (𝓝 (knot t i))

def represents : Prop :=
  ∀ (t : List ℝ) (j r i : ℕ), t.Pairwise (· ≤ ·) → j+1 < t.length →
    validIndex t r i → (piece t j r i).natDegree ≤ r ∧
    ∀ x ∈ Ioo (knot t j) (knot t (j+1)), (piece t j r i).eval x = bspline t r i x

def convergence : Prop :=
  ∀ (t : List ℝ) (T : ℕ → List ℝ) (j r i : ℕ) (a b : ℝ),
    t.Pairwise (· ≤ ·) → Approaches T t → j+1 < t.length → validIndex t r i →
    knot t j < a → a ≤ b → b < knot t (j+1) →
    (∀ᶠ n in atTop, Icc a b ⊆ Ioo (knot (T n) j) (knot (T n) (j+1)) ∧
      ∀ x ∈ Icc a b, (piece (T n) j r i).eval x = bspline (T n) r i x) ∧
    (knot t i = knot t (i+r+1) → ∀ᶠ n in atTop,
      Disjoint (Icc a b) (Icc (knot (T n) i) (knot (T n) (i+r+1))) ∧
      piece (T n) j r i = 0) ∧
    ∀ q : ℕ, (∀ k, Tendsto (fun n => (derivative^[q] (piece (T n) j r i)).coeff k)
      atTop (𝓝 ((derivative^[q] (piece t j r i)).coeff k))) ∧
      TendstoUniformlyOn (fun n x => (derivative^[q] (piece (T n) j r i)).eval x)
        (fun x => (derivative^[q] (piece t j r i)).eval x) atTop (Icc a b)

/-- k counts the old knots preceding the insertion, including any ties assigned left. -/
def perturbation : Prop :=
  ∀ (t : List ℝ) (k : ℕ) (y : ℝ), t.Pairwise (· ≤ ·) → k ≤ t.length →
    (∀ i, i < k → knot t i ≤ y) → (∀ i, k ≤ i → i < t.length → y ≤ knot t i) →
    ∃ T, Approaches T t ∧ ∀ n, (∀ i, i < k → knot (T n) i < y) ∧
      (∀ i, k ≤ i → i < t.length → y < knot (T n) i)

end JointExpansions.AN13.SplineLimit
