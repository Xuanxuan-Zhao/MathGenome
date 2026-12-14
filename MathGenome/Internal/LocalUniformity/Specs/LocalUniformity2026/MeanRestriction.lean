import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalWeights
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RestrictionVariance

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.MeanRestrictionSpec

noncomputable section

open QuantSpec WeightMomSpec

/-- Local controlled families share a degree and a temperature exponent. -/
def ControlledFamily.{u} {ι : Type u} (l : Filter ι) (t : ι → ℝ)
    (T : ι → Set IntegerSequence) : Prop :=
  ∃ (d : ℕ) (D : ℝ), 0 < D ∧
    ∀ᶠ i in l, ∀ C ∈ T i, ControlledSpec.IsTestAt.{0,0} d (t i) D C

def restrictionError (T : Set IntegerSequence) (I : ShortInterval)
    (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ))) : ℝ :=
  sSup (insert 0 ((fun C : IntegerSequence =>
    ∑ p ∈ primes, ν p *
      ‖(I.divide (p : ℝ)).average
            (fun n => (previousWeight previous n.toNat : ℂ) * C ((p : ℤ) * n)) -
        I.average (fun n => (previousWeight previous n.toNat : ℂ) * C n)‖) '' T))

def shortWeightError (T : Set IntegerSequence) (I : ShortInterval)
    (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ))) : ℝ :=
  ∑ q ∈ primes, ν q * LocalWeightsSpec.testSup T (I.divide (q : ℝ))
    (fun n => (previousWeight previous n.toNat : ℂ) *
      ((currentWeight primes ν n.toNat : ℂ) - 1))

/-- The restriction comparison uses the full windows on the prescribed range.
The estimate holds uniformly on measurable subsets, including the entire range. -/
def restrictionInMeanStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ) (T : ι → Set IntegerSequence),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V → ControlledFamily l t T →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ locationRange (Z i) a b →
        (∫ z in E, restrictionError (T i) ⟨z, V i j z⟩
          (primes i) (ν i) (oldLaw useOld old μ i) ∂locationMeasure) ≤
          K * Real.exp (-(t i ^ A))

/-- The rescaling occurs in the test average, while the location integral is
still in the original coordinate. The supremum is taken separately for each label. -/
def shortWeightInMeanStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ) (T : ι → Set IntegerSequence),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V → ControlledFamily l t T →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ locationRange (Z i) a b →
        (∫ z in E, shortWeightError (T i) ⟨z, V i j z⟩
          (primes i) (ν i) (oldLaw useOld old μ i) ∂locationMeasure) ≤
          K * Real.exp (-(t i ^ A))

end
end LocalUniformity.MeanRestrictionSpec
