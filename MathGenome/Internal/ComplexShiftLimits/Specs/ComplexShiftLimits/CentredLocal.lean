import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WindowConvergence

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.CentredLocalSpec

open ResidueSpec ShiftSpec

noncomputable section

/-- The additive prime-factor statistic at an integer, centred at the sampling cutoff. -/
def integerCentred (a : Nat.Primes → ℝ) (N : ℕ) : Path ℝ :=
  extend fun m =>
    (∑ p ∈ primesThrough m.val, a p * (m.val.factorization p.val : ℝ)) -
      ∑ p ∈ primesThrough N, a p * valuationMean p

/-- A fixed truncation retains only the primes up to B in both sums. -/
def integerTruncation (a : Nat.Primes → ℝ) (B : ℕ) : Path ℝ :=
  extend fun m =>
    ∑ p ∈ primesThrough B, a p * ((m.val.factorization p.val : ℝ) - valuationMean p)

def integerLocalFactor (χ : ModelCharacter) (w : Phase) (N : ℕ) : Path Circle :=
  extend fun m => characterStar χ m.val * w m.val / centreRotation w N

def centredSeriesPath (a : Nat.Primes → ℝ) (z : ProfiniteInt) : Path ℝ :=
  fun h => centredSeries a (translate h z)

def truncationStatement : Prop :=
  ∀ (a : Nat.Primes → ℝ), SquareSummablePrimeWeights a →
    ∀ (H : Finset ℤ) (ε : ℝ), 0 < ε →
      Tendsto (fun B => limsup (fun N : ℕ =>
        (uniformPrefix (⟨N + 1, Nat.succ_pos _⟩ : Positive) : Measure ℕ).real
          {n | ∃ h ∈ H, ε < |integerCentred a (N + 1) ((n : ℤ) + h) -
            integerTruncation a B ((n : ℤ) + h)|}) atTop) atTop (𝓝 0)

/-- The retained coordinate can contain any other jointly convergent observations.
Taking it constant gives convergence jointly with the residues alone. -/
def adjoinCentredStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (a : Nat.Primes → ℝ), SquareSummablePrimeWeights a →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (x j n, (n : ProfiniteInt)))) atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((x j n, (n : ProfiniteInt)),
        fun h : ℤ => integerCentred a (N j : ℕ) ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun y => (y, centredSeriesPath a y.2)))

def adjoinLocalFactorStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (x j n, (n : ProfiniteInt)))) atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((x j n, (n : ProfiniteInt)),
        fun h : ℤ => integerLocalFactor χ w (N j : ℕ) ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun y => (y, localFactorPath χ w y.2)))

def convergenceStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    Tendsto (fun N : ℕ => (uniformPrefix (⟨N + 1, Nat.succ_pos _⟩ : Positive)).map
      (fun n : ℕ => ((n : ProfiniteInt),
        fun h : ℤ => integerLocalFactor χ w (N + 1) ((n : ℤ) + h))))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
        fun z => (z, localFactorPath χ w z)))

end
end ComplexShiftLimits.CentredLocalSpec
