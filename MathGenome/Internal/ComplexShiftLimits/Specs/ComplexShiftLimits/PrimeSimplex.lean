import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.BinIntensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction

namespace ComplexShiftLimits.PrimeSimplexSpec

open ShiftLimits.BinIntensitySpec

noncomputable section

/-- Reciprocal-prime measure retaining the lower endpoint as well. -/
def closedPrimePieceMeasure (δ : ℝ) (N : ℕ) : Measure ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ δ ≤ piece N p),
    ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p)

/-- The endpoint-inclusive version of the strip density. -/
def closedPieceDensity (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Icc δ 1)).withDensity (fun x => ENNReal.ofReal x⁻¹)

def closedPrimePieceMeasureLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    WeakLimit (closedPrimePieceMeasure δ) (closedPieceDensity δ)

def primePieceMeasureLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → WeakLimit (primePieceMeasure δ) (pieceDensity δ)

def primeProduct (δ : ℝ) (N k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => primePieceMeasure δ N)

def pieceProduct (δ : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => pieceDensity δ)

def boundaryStrip (k : ℕ) (α : ℝ) : Set (Fin k → ℝ) :=
  {x | 1 - α < ∑ i, x i} ∩ {x | ∑ i, x i ≤ 1}

def primeDiagonalLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ,
    Tendsto (fun N => primeProduct δ N k {x | ¬ Function.Injective x}) atTop (𝓝 0)

def primeBoundaryCostStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (k : ℕ) (ε : ℝ≥0∞), 0 < ε →
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α ≤ a →
      ∀ᶠ N : ℕ in atTop, primeProduct δ N k (boundaryStrip k α) < ε

/-- In the interior range the relative loss from the floor is at most N^(-α). -/
def floorInteriorEstimateStatement : Prop :=
  ∀ (N Q : ℕ) (α : ℝ), 1 < N → 0 < Q → 0 < α →
    (Q : ℝ) ≤ (N : ℝ) ^ (1 - α) →
    0 ≤ (Q : ℝ)⁻¹ - ((N / Q : ℕ) : ℝ) / N ∧
    (Q : ℝ)⁻¹ - ((N / Q : ℕ) : ℝ) / N ≤ (N : ℝ) ^ (-α) * (Q : ℝ)⁻¹

def floorSimplexLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ,
    WeakLimit (fun N => divisorTupleWeights δ N k) (simplexIntensity δ k)

section Marks

variable {X : Type*} [MeasurableSpace X]

def markedPrimeMeasure (δ : ℝ) (N : ℕ) (mark : ℕ → X) : Measure (ℝ × X) :=
  ∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p, mark p)

/-- Ordered distinct marked prime selections weighted by their divisibility probabilities. -/
def markedDivisorWeights (δ : ℝ) (N k : ℕ) (mark : ℕ → X) :
    Measure (Fin k → ℝ × X) := by
  classical
  exact ∑ q : Fin k → ↥(largePrimes δ N),
    if Function.Injective q then
      (((N / ∏ i, (q i : ℕ) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) •
        Measure.dirac (fun i => (piece N (q i), mark (q i))) else 0

def sizes {k : ℕ} (z : Fin k → ℝ × X) : Fin k → ℝ := fun i => (z i).1

def markedSimplex (k : ℕ) : Set (Fin k → ℝ × X) :=
  {z | ∑ i, (z i).1 < 1}

def markedProduct (μ : Measure (ℝ × X)) (k : ℕ) : Measure (Fin k → ℝ × X) :=
  Measure.pi (fun _ : Fin k => μ)

/-- Test the marked limit on any measurable continuity set by bounded continuous functions. -/
def markedFloorLimitStatement : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [MetricSpace X]
    [SecondCountableTopology X] [BorelSpace X] [Nonempty X],
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (k : ℕ) (N : ℕ → ℕ) (mark : ℕ → ℕ → X)
    (μ : Measure (ℝ × X)) [IsFiniteMeasure μ],
    Tendsto N atTop atTop →
    WeakLimit (fun j => markedPrimeMeasure δ (N j) (mark j)) μ →
    μ.map Prod.fst = pieceDensity δ →
    ∀ E : Set (Fin k → ℝ × X), MeasurableSet E →
      ((markedProduct μ k).restrict (markedSimplex k)) (frontier E) = 0 →
      WeakLimit (fun j => (markedDivisorWeights δ (N j) k (mark j)).restrict E)
        (((markedProduct μ k).restrict (markedSimplex k)).restrict E)

/-- The corresponding simplex restriction for marked measures given by step kernels. -/
def markedProductLimitStatement : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [MetricSpace X]
    [SecondCountableTopology X] [BorelSpace X] [Nonempty X],
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (k : ℕ) (μj : ℕ → Measure (ℝ × X))
    (μ : Measure (ℝ × X)) [∀ j, IsFiniteMeasure (μj j)] [IsFiniteMeasure μ],
    WeakLimit μj μ → μ.map Prod.fst = pieceDensity δ →
    ∀ E : Set (Fin k → ℝ × X), MeasurableSet E →
      ((markedProduct μ k).restrict (markedSimplex k)) (frontier E) = 0 →
      WeakLimit (fun j => ((markedProduct (μj j) k).restrict (markedSimplex k)).restrict E)
        (((markedProduct μ k).restrict (markedSimplex k)).restrict E)

/-- The boundary error includes the absolute values of uniformly bounded marked terms. -/
def markedPrimeBoundaryCostStatement : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
    [BorelSpace X] [Nonempty X],
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (k : ℕ) (N : ℕ → ℕ) (mark : ℕ → ℕ → X),
    Tendsto N atTop atTop →
    ∀ (C : ℝ≥0) (F : ℕ → (Fin k → ℝ × X) → ℝ≥0∞), (∀ j z, F j z ≤ C) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α ≤ a →
      ∀ᶠ j : ℕ in atTop,
        (∫⁻ z in sizes ⁻¹' boundaryStrip k α, F j z ∂markedDivisorWeights δ (N j) k (mark j)) < ε

/-- For density-based marked rows the bound is uniform over all kernels on the strip. -/
def markedDensityBoundaryCostStatement : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
    [BorelSpace X] [Nonempty X],
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (k : ℕ) (C : ℝ≥0) (ε : ℝ≥0∞), 0 < ε →
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α ≤ a →
      ∀ (μ : Measure (ℝ × X)) [IsFiniteMeasure μ], μ.map Prod.fst = pieceDensity δ →
      ∀ F : (Fin k → ℝ × X) → ℝ≥0∞, (∀ z, F z ≤ C) →
        (∫⁻ z in sizes ⁻¹' boundaryStrip k α, F z ∂markedProduct μ k) < ε

end Marks

end

end ComplexShiftLimits.PrimeSimplexSpec
