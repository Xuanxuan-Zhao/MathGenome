import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

open Filter MeasureTheory

namespace LocalUniformity.CrossDetectionWeightRemovalSpec

open QuantSpec PairingSpec WeightMomSpec

/-- Subtracting the first pairings amounts to subtracting their weights. -/
def oneGridWeightSubStatement : Prop :=
  ∀ (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (x : GridArray) (G : IntegerSequence) (W U : ℤ → ℝ),
    oneGrid I primes ν W x G - oneGrid I primes ν U x G =
      oneGrid I primes ν (fun n => W n - U n) x G

/-- The first pairing changes by a negligible amount on a common good set.
Only the row values on the divided windows need to come from the controlled
class, which also permits products of a fixed number of factors. -/
def weightRemovalStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ),
      IntervalRegime l h P X Z a b J V →
      ∀ (d e factors : ℕ) (C D B E : ℝ),
        0 < C → 0 < D → 0 < B → 0 < E →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
              locationMeasure bad ≤ ENNReal.ofReal (c * Real.exp (-(t i ^ E))) ∧
              ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
                let I : ShortInterval := ⟨z, V i j z⟩
                let W := previousGridWeight (oldLaw useOld old μ i)
                ∀ (x : GridArray) (G : IntegerSequence),
                  (∀ p ∈ primes i, ∃ A : IntegerSequence,
                    (ControlledSpec.IsTestAt.{0,0} d (t i) C A ∨
                      ∃ f : Fin factors → IntegerSequence,
                        (∀ k, ControlledSpec.IsTestAt.{0,0} d (t i) C (f k)) ∧
                          ∀ n, A n = ∏ k, f k n) ∧
                    ∀ n ∈ (I.divide p).integers, x p n = A n) →
                  ControlledSpec.IsTestAt.{0,0} e (t i) D G →
                  ‖oneGrid I (primes i) (ν i) W x G -
                    oneGrid I (primes i) (ν i) (fun _ => 1) x G‖ ≤
                      Real.exp (-(t i ^ B))

end LocalUniformity.CrossDetectionWeightRemovalSpec
