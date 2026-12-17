import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits.ApproximateSelectorSpec

noncomputable section

/-- The pointwise infimum of the cost over the whole parameter space. -/
def minimumCost {X K : Type*} (cost : X → K → ℝ) (x : X) : ℝ :=
  ⨅ a, cost x a

abbrev minimumCostType := type_of% @minimumCost

def measurableMinimumStatement : Prop :=
  ∀ {X K : Type} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] (cost : X → K → ℝ) (d : ℕ → K), DenseRange d →
    (∀ x a, 0 ≤ cost x a) →
    (∀ a, Measurable fun x => cost x a) →
    (∀ x, Continuous (cost x)) →
    Measurable (minimumCost cost) ∧
      ∀ x, (∃ a, cost x a = minimumCost cost x) ∧
        minimumCost cost x = ⨅ n, cost x (d n)

def approximateMinimizerStatement : Prop :=
  ∀ {X K : Type} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    (cost : X → K → ℝ) (d : ℕ → K), DenseRange d →
    (∀ x a, 0 ≤ cost x a) →
    (∀ a, Measurable fun x => cost x a) →
    (∀ x, Continuous (cost x)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ index : X → ℕ, Measurable index ∧ Measurable (d ∘ index) ∧
      ∀ x, cost x (d (index x)) < minimumCost cost x + ε ∧
        ∀ n < index x, minimumCost cost x + ε ≤ cost x (d n)

def integratedMinimaStatement : Prop :=
  ∀ {X K : Type} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] (μ : Measure X) (cost : ℕ → X → K → ℝ)
    (d : ℕ → K), DenseRange d →
    (∀ n x a, 0 ≤ cost n x a) →
    (∀ n a, Measurable fun x => cost n x a) →
    (∀ n x, Continuous (cost n x)) →
    (∀ x a, Monotone fun n => cost n x a) →
    ((∀ n, ∫⁻ x, ENNReal.ofReal (minimumCost (cost n) x) ∂μ = 0) ↔
      ∀ᵐ x ∂μ, ∃ a, ∀ n, cost n x a = 0)

/-- One lower coefficient for each index strictly below the prescribed degree. -/
abbrev LowerCoefficients {ι : Type*} (k : ι → ℕ) := ∀ i, Fin (k i) → Circle

/-- Insert the prescribed tops and evaluate the binomial phase paths. -/
def fixedTopPaths {ι : Type*} {k : ι → ℕ} (t : ι → Circle)
    (a : LowerCoefficients k) (i : ι) : ShiftSpec.Path Circle :=
  TopCoordinatesSpec.binomialPhase (Fin.lastCases (t i) (a i))

abbrev fixedTopPathsType := type_of% @fixedTopPaths

def fixedTopPathsRangeStatement : Prop :=
  ∀ {ι : Type} (k : ι → ℕ) (t : ι → Circle)
    (P : ι → ShiftSpec.Path Circle),
    (∃ a : LowerCoefficients k, fixedTopPaths t a = P) ↔
      ∀ i, P i ∈ TopCoordinatesSpec.phasePolynomialFiber (k i) (t i)

def continuousFixedTopPathsStatement : Prop :=
  ∀ {ι : Type} (k : ι → ℕ) (t : ι → Circle), Continuous (fixedTopPaths (k := k) t)

def fixedTopFiniteCostsStatement : Prop :=
  ∀ {X ι J : Type} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (k : ι → ℕ) (t : ι → Circle)
    (disc : J → X → (ι → ShiftSpec.Path Circle) → ℝ)
    (window : ℕ → Finset J), Monotone window →
    (∀ j x P, 0 ≤ disc j x P) →
    (∀ j (a : LowerCoefficients k), Measurable fun x => disc j x (fixedTopPaths t a)) →
    (∀ j x, Continuous fun a : LowerCoefficients k => disc j x (fixedTopPaths t a)) →
    let cost := fun n x (a : LowerCoefficients k) =>
      ∑ j ∈ window n, disc j x (fixedTopPaths t a)
    ∃ d : ℕ → LowerCoefficients k, DenseRange d ∧
      (∀ n, Measurable (minimumCost (cost n)) ∧
        ∀ x, (∃ a, cost n x a = minimumCost (cost n) x) ∧
          minimumCost (cost n) x = ⨅ r, cost n x (d r)) ∧
      (∀ n (ε : ℝ), 0 < ε →
        ∃ index : X → ℕ, Measurable index ∧ Measurable (d ∘ index) ∧
          Measurable (fixedTopPaths t ∘ d ∘ index) ∧
          ∀ x, cost n x (d (index x)) < minimumCost (cost n) x + ε ∧
            ∀ r < index x, minimumCost (cost n) x + ε ≤ cost n x (d r)) ∧
      ((∀ n, ∫⁻ x, ENNReal.ofReal (minimumCost (cost n) x) ∂μ = 0) ↔
        ∀ᵐ x ∂μ, ∃ P : ι → ShiftSpec.Path Circle,
          (∀ i, P i ∈ TopCoordinatesSpec.phasePolynomialFiber (k i) (t i)) ∧
          ∀ n j, j ∈ window n → disc j x P = 0)

end
end ComplexShiftLimits.ApproximateSelectorSpec
