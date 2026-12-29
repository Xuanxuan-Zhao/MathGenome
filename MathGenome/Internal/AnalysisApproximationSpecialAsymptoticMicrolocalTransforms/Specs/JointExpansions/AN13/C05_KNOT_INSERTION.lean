import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineRefine
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineSupport
import Mathlib.Order.Lattice.Nat

noncomputable section
namespace JointExpansions.AN13

/-- A choice of k+1 nonzero entries in order, with successive signs opposite. -/
def alternatingEntries (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, (∀ i ≤ k, u i < n ∧ c (u i) ≠ 0) ∧
    ∀ i < k, u i < u (i+1) ∧ c (u i) * c (u (i+1)) < 0

/-- Number of sign changes in the first n entries, ignoring zeros.
An alternating subsequence can take at most one entry per successive
constant-sign run after erasure, and taking one per run attains the maximum.
The empty supremum in ℕ is zero. -/
def signChanges (n : ℕ) (c : ℕ → ℝ) : ℕ := sSup {k | alternatingEntries n c k}

def splineValue (t : List ℝ) (r : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (t.length - (r+1)), c i * bspline t r i x

def knotInsertionType : Prop :=
  ∀ {t : List ℝ} {r : ℕ} {a b : ℝ}, Clamped t r a b →
    ∀ (c : ℕ → ℝ) (y : ℝ), a < y → y < b → ∀ j : ℕ, j+1 < t.length →
    knot t j ≤ y → y < knot t (j+1) →
    (∀ x, splineValue t r c x =
      splineValue (t.insertIdx (j+1) y) r (refinedCoeff t r j y c) x) ∧
    signChanges (t.length - (r+1) + 1) (refinedCoeff t r j y c) ≤
      signChanges (t.length - (r+1)) c

/-- Includes points at interior knots with the specified right-hand convention. -/
def splineSamplingType : Prop :=
  ∀ {t : List ℝ} {r : ℕ} {a b : ℝ}, Clamped t r a b →
    ∀ (c : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ),
    (∀ i < n, a < x i ∧ x i < b) → (∀ i j, i < j → j < n → x i ≤ x j) →
    signChanges n (fun i => splineValue t r c (x i)) ≤ signChanges (t.length - (r+1)) c
end JointExpansions.AN13
