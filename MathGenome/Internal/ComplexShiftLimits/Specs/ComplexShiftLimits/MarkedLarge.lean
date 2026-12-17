import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeSimplex

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.MarkedLargeSpec

open NoiseDataSpec
open PrimeSimplexSpec (markedPrimeMeasure markedDivisorWeights markedProduct markedSimplex)
open ShiftLimits.BinIntensitySpec (WeakLimit piece pieceDensity)
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

def ambientStrip (δ : ℝ) (μ : Measure MarkedPart) : Measure (ℝ × Angle) :=
  (μ.restrict (markStrip δ)).map (fun u => ((u.1 : ℝ), u.2))

def character (b : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))

def selectionTest (b : ℤ) {k : ℕ} (z : Fin k → ℝ × Angle) : ℂ :=
  ∏ i, (character b (z i).2 - 1)

def simplexTerm (b : ℤ) (k : ℕ) (ν : Measure (ℝ × Angle)) : ℂ :=
  (∫ z in markedSimplex k, selectionTest b z ∂markedProduct ν k) / (k.factorial : ℂ)

def primeLargeAngleSum (δ : ℝ) (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with δ < piece N p, (principalAngle (g p) : ℝ)

def stepLargeAngleSum (δ : ℝ) (K : NoiseSpec.PartSize → Circle) (a : LengthSequence) : ℝ :=
  ∑ᶠ i : ℕ, if δ < a i then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) else 0

def primeOrderLimitStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (ν : Measure (ℝ × Angle)) [IsFiniteMeasure ν],
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    WeakLimit (fun j => markedPrimeMeasure δ (N j) (fun p => principalAngle (g j p))) ν →
    ν.map Prod.fst = pieceDensity δ →
    ∀ (b : ℤ) (k : ℕ),
    Tendsto (fun j => (∫ z, selectionTest b z
      ∂markedDivisorWeights δ (N j) k (fun p => principalAngle (g j p))) /
        (k.factorial : ℂ)) atTop (𝓝 (simplexTerm b k ν))

def stepOrderLimitStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
  ∀ (K : ℕ → NoiseSpec.PartSize → Circle) (ν : Measure (ℝ × Angle))
    [IsFiniteMeasure ν],
    (∀ j, NoiseSpec.IsIntervalStepMark (K j)) →
    WeakLimit (fun j => ambientStrip δ (stepMarkMeasure (K j))) ν →
    ν.map Prod.fst = pieceDensity δ →
    ∀ (b : ℤ) (k : ℕ),
    Tendsto (fun j => simplexTerm b k (ambientStrip δ (stepMarkMeasure (K j))))
      atTop (𝓝 (simplexTerm b k ν))

/-- At positive cutoff the factorial expansion of the uncentered marked
Poisson–Dirichlet expectation is a finite sum. -/
def partitionExpansionStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
  ∀ (μ : Measure MarkedPart) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ],
    μ.map Prod.fst = sizeIntensity → μ = sizeIntensity ⊗ₘ κ →
    ∀ b : ℤ,
    (∫ a, character b (truncatedAngleSum 1 δ a)
      ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) =
    ∑ k ∈ Finset.range (⌊δ⁻¹⌋₊ + 1), simplexTerm b k (ambientStrip δ μ)

def primeLimitStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (μ : Measure MarkedPart) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ],
    μ.map Prod.fst = sizeIntensity → μ = sizeIntensity ⊗ₘ κ →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    WeakLimit (fun j => markedPrimeMeasure δ (N j) (fun p => principalAngle (g j p)))
      (ambientStrip δ μ) →
    ∀ b : ℤ,
    Tendsto (fun j => ∫ n, character b (primeLargeAngleSum δ (N j) (g j) n -
        angleCentre ((primeMarkMeasure (N j) (g j)).restrict (markStrip δ)))
      ∂(ShiftSpec.uniformPrefix (N j) : Measure ℕ)) atTop
      (𝓝 (∫ a, character b (centredAngleSum μ 1 δ a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)))

def stepLimitStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
  ∀ (K : ℕ → NoiseSpec.PartSize → Circle)
    (μ : Measure MarkedPart) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ],
    (∀ j, NoiseSpec.IsIntervalStepMark (K j)) →
    μ.map Prod.fst = sizeIntensity → μ = sizeIntensity ⊗ₘ κ →
    WeakLimit (fun j => ambientStrip δ (stepMarkMeasure (K j))) (ambientStrip δ μ) →
    ∀ b : ℤ,
    Tendsto (fun j => ∫ a, character b (stepLargeAngleSum δ (K j) a -
        angleCentre ((stepMarkMeasure (K j)).restrict (markStrip δ)))
      ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence)) atTop
      (𝓝 (∫ a, character b (centredAngleSum μ 1 δ a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)))

/-- The discarded top strip has arbitrarily small absolute cost uniformly for
all sufficiently thin strips, for each fixed order and large-part cutoff. -/
def boundaryCostStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (b : ℤ) (k : ℕ)
    (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ η : ℝ≥0∞, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α ≤ a →
      (∀ᶠ j in atTop,
        (∫⁻ z in PrimeSimplexSpec.sizes ⁻¹' PrimeSimplexSpec.boundaryStrip k α,
          ENNReal.ofReal ‖selectionTest b z‖
          ∂markedDivisorWeights δ (N j) k (fun p => principalAngle (g j p))) < η) ∧
      (∀ (ν : Measure (ℝ × Angle)) [IsFiniteMeasure ν], ν.map Prod.fst = pieceDensity δ →
        (∫⁻ z in PrimeSimplexSpec.sizes ⁻¹' PrimeSimplexSpec.boundaryStrip k α,
          ENNReal.ofReal ‖selectionTest b z‖ ∂markedProduct ν k) < η)

end
end ComplexShiftLimits.MarkedLargeSpec
