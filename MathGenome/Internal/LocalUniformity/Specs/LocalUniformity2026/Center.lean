import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetection
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MeanRestriction
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CenterSpec

noncomputable section

open QuantSpec WeightMomSpec PairingSpec MeanRestrictionSpec

/-- The closed convex hull in the finite space of evaluations on the grid. -/
def SampleHull (T : Set IntegerSequence) (I : ShortInterval) : Set (IntervalSample I) :=
  closure (convexHull ℝ (sampleOn I '' T))

def InHull (T : Set IntegerSequence) (I : ShortInterval) (C : IntegerSequence) : Prop :=
  sampleOn I C ∈ SampleHull T I

def InGridHull (T : Set IntegerSequence) (I : ShortInterval) (s : Finset ℕ)
    (b : GridArray) : Prop :=
  ∀ p ∈ s, InHull T (I.divide p) (b p)

def InGridDifference (T : Set IntegerSequence) (I : ShortInterval) (s : Finset ℕ)
    (b : GridArray) : Prop :=
  ∀ p ∈ s, ∃ x ∈ SampleHull T (I.divide p), ∃ y ∈ SampleHull T (I.divide p),
    sampleOn (I.divide p) (b p) = x - y

def liftSequence (C : IntegerSequence) : GridArray :=
  fun p m => C ((p : ℤ) * m)

def labelMultiple (c : ℕ → ℂ) (C : IntegerSequence) : GridArray :=
  fun p m => c p * liftSequence C p m

def LabelCentered (s : Finset ℕ) (ν : ℕ → ℝ) (c : ℕ → ℂ) : Prop :=
  (∀ p ∈ s, ‖c p‖ ≤ 1) ∧ weightedAverage s ν c = 0

def firstMass (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) : ℝ :=
  (I.average (fun n => (currentWeight s ν n.natAbs : ℂ) ^ 2) W).re

def diagonalMass (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) : ℝ :=
  ∑ p ∈ s, (ν p) ^ 2 * ((I.divide ((p : ℝ) ^ 2)).average (fun _ => 1) W).re

def GridUnit (I : ShortInterval) (s : Finset ℕ) (b : GridArray) : Prop :=
  ∀ p ∈ s, ∀ m ∈ (I.divide p).integers, ‖b p m‖ ≤ 1

/-- Pointwise bound using the actual repeated-label term. -/
def pairingMassStatement : Prop :=
  ∀ (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ),
    0 < I.length → (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 0 ≤ ν p) →
    (∀ n, 0 ≤ W n) → (∀ p ∈ s, ∀ m : ℤ, W ((p : ℤ) * m) = W m) →
    ∀ x y, GridUnit I s x → GridUnit I s y →
      ‖twoGrid I s ν W x y‖ ≤ firstMass I s ν W + diagonalMass I s ν W

/-- Location moment bounds, uniform in the level and measurable subsets. -/
def massMomentsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ locationRange (Z i) a b →
        let W := previousGridWeight (oldLaw useOld old μ i)
        (∫ z in E, (firstMass ⟨z, V i j z⟩ (primes i) (ν i) W) ^ 2 ∂locationMeasure)
          ≤ Real.exp (t i ^ C) ∧
        (∫ z in E, diagonalMass ⟨z, V i j z⟩ (primes i) (ν i) W ∂locationMeasure)
          ≤ K * Real.exp (-(t i ^ A))

/-- Detection for differences of closed convex hulls on the first grids.
The second array only requires sampled atoms from the given family. -/
def hullDetectionStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    (S T : ι → Set IntegerSequence),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ControlledFamily l t S → ControlledFamily l t T →
    ∀ A : ℝ, 0 < A → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ E : ℝ, 0 < E → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
        ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
          locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(t i ^ E))) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
          ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
            let I : ShortInterval := ⟨z, V i j z⟩
            let W := previousGridWeight (oldLaw useOld old μ i)
            ∀ x y : GridArray, InGridDifference (S i) I (primes i) x →
              (∀ p ∈ primes i, ∃ B ∈ T i, sampleOn (I.divide p) (y p) =
                sampleOn (I.divide p) B) →
              Real.exp (-(t i ^ A)) ≤ ‖twoGrid I (primes i) (ν i) W x y‖ →
              ∃ G : IntegerSequence, ControlledSpec.IsTestAt.{0,0} d (t i) C G ∧
                Real.exp (-(t i ^ C)) ≤ ‖oneGrid I (primes i) (ν i) W x G‖ ∧
                Real.exp (-(t i ^ C)) ≤ ‖oneGrid I (primes i) (ν i) (fun _ => 1) x G‖

/-- A common measurable majorant at each required precision. In particular the
inputs, hull representatives and label scalars can vary with location. -/
def centeredEstimationsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    (S T U : ι → Set IntegerSequence),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ControlledFamily l t S → ControlledFamily l t T → ControlledFamily l t U →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        let E := locationRange (Z i) a b
        ∃ e : ℝ → ℝ, (∀ z, 0 ≤ e z) ∧ IntegrableOn e E locationMeasure ∧
          (∫ z in E, e z ∂locationMeasure) ≤ K * Real.exp (-(t i ^ A)) ∧
          ∀ z ∈ E,
            let I : ShortInterval := ⟨z, V i j z⟩
            let W := previousGridWeight (oldLaw useOld old μ i)
            let s := primes i
            let ω := ν i
            ∀ C, InHull (S i) I C →
              (∀ G, InHull (U i) I G →
                ‖oneGrid I s ω W (liftSequence C) G -
                  I.average (fun n => C n * conjugate (G n)) W‖ ≤ e z ∧
                ∀ c, LabelCentered s ω c → ‖oneGrid I s ω W (labelMultiple c C) G‖ ≤ e z) ∧
              (∀ y, InGridHull (T i) I s y →
                ‖twoGrid I s ω W (liftSequence C) y -
                  conjugate (oneGrid I s ω W y C)‖ ≤ e z ∧
                ∀ c, LabelCentered s ω c → ‖twoGrid I s ω W (labelMultiple c C) y‖ ≤ e z)

end
end LocalUniformity.CenterSpec
