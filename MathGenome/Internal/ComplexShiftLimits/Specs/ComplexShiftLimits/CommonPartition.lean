import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ComplexShiftLimits.CommonPartitionSpec

open NoiseSpec

noncomputable section
open scoped Classical

def primesThrough (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

def cellTop (N p : ℕ) : ℝ :=
  Real.exp (-∑ q ∈ (primesThrough N).filter (fun q => p < q), (q : ℝ)⁻¹)

def primeCell (N p : ℕ) : Set ℝ :=
  Ioc (cellTop N p * Real.exp (-(p : ℝ)⁻¹)) (cellTop N p)

/-- The same prime interval supplies the entire vector of marks. -/
def commonMark {l : ℕ} (N : ShiftSpec.Positive) (g : Fin l → ShiftSpec.Phase)
    (x : PartSize) : Torus l :=
  ∏ p ∈ primesThrough N, if (x : ℝ) ∈ primeCell N p then (fun i => g i p) else 1

def singleSiteLaw {l : ℕ} (N : ShiftSpec.Positive) (g : Fin l → ShiftSpec.Phase) :
    ProbabilityMeasure (Torus l) :=
  (ShiftSpec.uniformPrefix N).map (fun n i => g i n)

def ResidualRows {l : ℕ} (N : ℕ → ShiftSpec.Positive)
    (g : ℕ → Fin l → ShiftSpec.Phase) : Prop :=
  ∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => g j i) ∧
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => N j) (fun j => g j i)

def commonPartitionStatement : Prop :=
  ∀ (l : ℕ) (N : ℕ → ShiftSpec.Positive) (g : ℕ → Fin l → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → ResidualRows N g →
    ∀ ρ : ProbabilityMeasure (Torus l),
      Tendsto (fun j => singleSiteLaw (N j) (g j)) atTop (𝓝 ρ) →
      ρ ∈ torusNoise l

def commonPartitionApproximationStatement : Prop :=
  ∀ (l : ℕ) (N : ℕ → ShiftSpec.Positive) (g : ℕ → Fin l → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → ResidualRows N g →
    (∀ j, IsIntervalStepMark (commonMark (N j) (g j))) ∧
    ∀ v : Fin l → ℤ,
      Tendsto (fun j => torusFourierMoment (singleSiteLaw (N j) (g j)) v -
        torusFourierMoment (stepNoiseLaw (commonMark (N j) (g j))) v) atTop (𝓝 0)

end
end ComplexShiftLimits.CommonPartitionSpec
