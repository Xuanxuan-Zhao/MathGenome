import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Probability.Independence.Basic

namespace ArithmeticShiftLaws.BasisProbability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A family giving a basis whose symmetric convex hull contains the indicated closed ball. -/
def BasisGood {ι : Type*} {d : ℕ} (s : ℝ) (x : ι → Space d) : Prop :=
  LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤ ∧
    Metric.closedBall 0 s ⊆ convexHull ℝ (Set.range x ∪ Set.range (fun i ↦ -x i))

/-- Small-ball hypothesis for each edge and each fixed unit direction. -/
def Spread {Ω ι : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : ι → Ω → Space d) (η : ℝ) (δ : ℝ≥0) : Prop :=
  ∀ i v, ‖v‖ = 1 → μ {ω | |⟪v, X i ω⟫_ℝ| ≤ η} < (δ : ℝ≥0∞)

/-- The basis failure event over all size-`d` subsets of the coordinates. -/
def BasisFailure {Ω ι : Type*} {d : ℕ} (X : ι → Ω → Space d) (s : ℝ) : Set Ω :=
  {ω | ∃ S : Finset ι, S.card = d ∧ ¬ BasisGood s (fun i : S ↦ X i ω)}

/-- Failure of the directional bound on at least one edge. -/
def ProjectionFailure {Ω ι : Type*} {d : ℕ}
    (X : ι → Ω → Space d) (η : ℝ) (direction : Space d) : Set Ω :=
  {ω | ∃ i, |⟪direction, X i ω⟫_ℝ| < η * ‖direction‖}

def NormalSelectionSpec : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d) {ι : Type} [Fintype ι], Fintype.card ι = d →
    ∃ normal : (i : ι) → ({j : ι // j ≠ i} → Space d) → Space d,
      (∀ i y, ‖normal i y‖ = 1 ∧ ∀ j, ⟪normal i y, y j⟫_ℝ = 0) ∧
      ∀ (η : ℝ), 0 < η → ∀ (x : ι → Space d),
        ¬ BasisGood (η / (2 * d)) x →
        ∃ i, |⟪normal i (fun j ↦ x j), x i⟫_ℝ| ≤ η

def BasisFailureBoundSpec : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d D : ℕ}, 0 < d → 0 < D →
    ∀ (X : Fin (d * (D + 1)) → Ω → Space d) (η : ℝ) (δ : ℝ≥0),
      0 < η → (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∃ S : Set (Space d), S.Countable ∧ ∀ᵐ ω ∂μ, X i ω ∈ S) →
      Spread μ X η δ →
      μ (BasisFailure X (η / (2 * d))) ≤
        (d : ℝ≥0∞) * (Nat.choose (d * (D + 1)) d : ℝ≥0∞) * (δ : ℝ≥0∞)

def ProjectionFailureBoundSpec : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d D : ℕ}, 0 < d → 0 < D →
    ∀ (X : Fin (d * (D + 1)) → Ω → Space d) (η : ℝ) (δ : ℝ≥0),
      0 < η → Spread μ X η δ → ∀ direction : Space d, direction ≠ 0 →
      μ (ProjectionFailure X η direction) ≤ (↑(d * (D + 1) : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞)

end ArithmeticShiftLaws.BasisProbability
