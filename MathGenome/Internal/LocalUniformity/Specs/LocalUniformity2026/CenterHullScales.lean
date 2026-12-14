import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bern
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom

open Filter MeasureTheory

namespace LocalUniformity.CenterHullScalesSpec

open QuantSpec PairingSpec WeightMomSpec

noncomputable section

/-- The mass of the one-grid pairing at constant unit inputs. -/
def oneGridMass (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) : ℝ :=
  (oneGrid I s ν W (fun _ _ => 1) (fun _ => 1)).re

abbrev oneGridMassType := ShortInterval → Finset ℕ → (ℕ → ℝ) → (ℤ → ℝ) → ℝ

/-- Scale and mass bounds for simultaneous rounding in the two weights.
The input precision, output degree and output precision are fixed before
the exceptional-set exponent. The exceptional set is shared by all levels. -/
def roundingScalesStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (s old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ),
    LocalScale l t h P X s ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ∀ (A C : ℝ) (d : ℕ), 0 < A → 0 < C →
    ∀ E : ℝ, 0 < E →
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ i in l,
      let W := previousGridWeight (oldLaw useOld old μ i)
      let r := Real.exp (-(t i ^ A))
      let σ := Real.exp (-(t i ^ C))
      let u := Real.exp (-(t i ^ (C + 1)))
      let ζ := Real.exp (-(t i ^ H))
      let M : ℝ := (s i).card
      (∀ n, 0 ≤ W n) ∧ (∀ p ∈ s i, ∀ n : ℤ, W ((p : ℤ) * n) = W n) ∧
      ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
        locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(t i ^ E))) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ z ∈ locationRange (Z i) a b \ bad,
          let I : ShortInterval := ⟨z, V i j z⟩
          ∃ (q : ℕ) (g : Fin q → IntegerSequence) (D B : ℝ),
            0 ≤ D ∧ 0 ≤ B ∧
            (∀ k, ControlledSpec.IsTestAt.{0,0} d (t i) C (g k) ∧ OneBoundedOnIntegers (g k)) ∧
            (∀ F, ControlledSpec.IsTestAt.{0,0} d (t i) C F →
              ∃ k, ∀ n ∈ I.integers, ‖F n - g k n‖ ≤ ζ) ∧
            (∀ W' : ℤ → ℝ, W' = W ∨ W' = (fun _ => 1) →
              (∀ p ∈ s i, ∀ k (f : IntegerSequence),
                (∀ n ∈ (I.divide (p : ℝ)).integers, ‖f n‖ ≤ 1) →
                ‖(ν i p : ℂ) * (I.divide (p : ℝ)).average
                  (fun n => f n * conjugate (g k ((p : ℤ) * n))) W'‖ ≤ D) ∧
              2 * u + 2 * ζ * oneGridMass I (s i) (ν i) W' ≤ σ / 2) ∧
            (∀ x y : GridArray,
              (∀ p ∈ s i, ∀ n ∈ (I.divide (p : ℝ)).integers, ‖x p n‖ ≤ 1) →
              (∀ p ∈ s i, ∀ n ∈ (I.divide (p : ℝ)).integers, ‖y p n‖ ≤ 1) →
              ‖twoGrid I (s i) (ν i) W x y‖ ≤ B) ∧
            B * (2 * (q : ℝ) * BernSpec.tailBound 4 (1 / 32) (2 * D)
              (M * (2 * D)^2) u) < r / 8

end
end LocalUniformity.CenterHullScalesSpec
