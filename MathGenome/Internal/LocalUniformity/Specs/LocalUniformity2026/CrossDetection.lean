import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalWeights

open Filter MeasureTheory

namespace LocalUniformity.CrossDetectionSpec

open QuantSpec PairingSpec WeightMomSpec

/-- The array entries on each divided interval come from controlled tests,
with a common fixed scalar bound. Values outside the divided interval are free. -/
def IsGridArrayAt (I : ShortInterval) (primes : Finset ℕ)
    (k factors : ℕ) (t C K : ℝ) (a : GridArray) : Prop :=
  ∀ p ∈ primes, ∃ A : IntegerSequence,
    (ControlledSpec.IsTestAt.{0,0} k t C A ∨
      ∃ f : Fin factors → IntegerSequence,
        (∀ i, ControlledSpec.IsTestAt.{0,0} k t C (f i)) ∧ ∀ n, A n = ∏ i, f i n) ∧
    ∀ m ∈ (I.divide p).integers, a p m = (K : ℂ) * A m

/-- Cross pairing detection with respect to the actual (including repeated
label) two-grid form. The exceptional location set is uniform over all arrays
and levels. The detecting family is the class with the common output degree
and exponent, and a single test can be used in both first pairings. -/
def crossDetectionStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ),
      IntervalRegime l h P X Z a b J V →
      ∀ (da db fa fb : ℕ) (Ca Cb K A : ℝ),
        0 < Ca → 0 < Cb → 0 < K → 0 < A →
        ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ E : ℝ, 0 < E → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
            ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
              locationMeasure bad ≤ ENNReal.ofReal (c * Real.exp (-(t i ^ E))) ∧
              ∀ j : ℕ, 1 ≤ j → j ≤ J →
                ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
                  let I : ShortInterval := ⟨z, V i j z⟩
                  let W := previousGridWeight (oldLaw useOld old μ i)
                  ∀ x y : GridArray,
                    IsGridArrayAt I (primes i) da fa (t i) Ca K x →
                    IsGridArrayAt I (primes i) db fb (t i) Cb K y →
                    Real.exp (-(t i ^ A)) ≤ ‖twoGrid I (primes i) (ν i) W x y‖ →
                    ∃ G : IntegerSequence,
                      ControlledSpec.IsTestAt.{0,0} d (t i) C G ∧
                      Real.exp (-(t i ^ C)) ≤ ‖oneGrid I (primes i) (ν i) W x G‖ ∧
                      Real.exp (-(t i ^ C)) ≤ ‖oneGrid I (primes i) (ν i) (fun _ => 1) x G‖

end LocalUniformity.CrossDetectionSpec
