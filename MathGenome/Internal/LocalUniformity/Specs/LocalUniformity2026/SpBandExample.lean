import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory
open scoped Asymptotics Topology

namespace LocalUniformity.SpBandExampleSpec

open SpecdefSpec SpScaleSpec

noncomputable section

def exampleLength (B X : ℝ) : ℝ := L X ^ (10 * B + 2)

def secondLower (B : ℝ) : ℝ := 10 * B + 4

def secondUpper (B : ℝ) : ℝ := secondLower B + 1

def uniformLaw (P : ℝ) : ℕ → ℝ := fun _ => ((dyadicPrimeBand P).card : ℝ)⁻¹

def exampleWeight (b B : ℝ) (s : ℕ) (X P : ℝ) (p₀ : ℕ) (n : ℕ) : ℝ :=
  initialWeight P (uniformLaw P) s n * bandWeight {p₀} n * logPrimeBandWeight X b B n

def windowMass (W : ℕ → ℝ) (I : ShortInterval) : ℝ :=
  ∑ n ∈ I.integers, intervalWeight W n

def constantCorrelation (W : ℕ → ℝ) (I : ShortInterval) : ℝ :=
  ‖I.average (fun n => zeroExtend (fun _ => 1) n * conjugate 1) (intervalWeight W)‖

def terminalIntegral (W : ℕ → ℝ) (X h : ℝ) : ℝ :=
  ∫ y in Set.Icc X (2 * X), constantCorrelation W ⟨y, h⟩ / y

def PositivelyCorrelated (W : ℕ → ℝ) (I : ShortInterval) (A : IntegerSequence) : Prop :=
  0 < ‖I.average (fun n => zeroExtend (fun _ => 1) n * conjugate (A n))
    (intervalWeight W)‖

/-- The singleton modifies only the second band. The full dyadic law meets the
individual mass condition of the spectral reduction. -/
def availabilityStatement : Prop :=
  ∀ a b B : ℝ, 0 < a → a < 1 / 10 → 1 < b → b < B →
    (∀ᶠ X : ℝ in atTop, (logPrimeBand X b B).Nonempty ∧
      (logPrimeBand X (secondLower B) (secondUpper B)).Nonempty ∧
      ∀ P : ℝ, L X ^ a ≤ P → P ≤ L X ^ (1 / 10 : ℝ) →
        IsProbabilityWeight (dyadicPrimeBand P) (uniformLaw P)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ P : ℝ, L X ^ a ≤ P → P ≤ L X ^ (1 / 10 : ℝ) →
        ∀ p ∈ dyadicPrimeBand P, (p : ℝ) * uniformLaw P p ≤ C * L X ^ ε

/-- The main term is the interval length, uniformly in all allowed choices. -/
def meanStatement : Prop :=
  ∀ (a b B : ℝ) (s : ℕ), 0 < a → a < 1 / 10 → 1 < b → b < B → 1 ≤ s →
    ∀ (P : ℝ → ℝ) (p₀ : ℝ → ℕ),
      (∀ᶠ X in atTop, L X ^ a ≤ P X ∧ P X ≤ L X ^ (1 / 10 : ℝ) ∧
        p₀ X ∈ logPrimeBand X (secondLower B) (secondUpper B)) →
      let W := fun X => exampleWeight b B s X (P X) (p₀ X)
      Tendsto (fun X => windowMass (W X) ⟨X, X⟩ / X) atTop (𝓝 1) ∧
      Tendsto (fun X => windowMass (W X) ⟨X + exampleLength B X, X - exampleLength B X⟩ /
        (2 * X)) atTop (𝓝 (1 / 2)) ∧
      ∀ᶠ X in atTop,
        windowMass (W X) ⟨X + exampleLength B X, X - exampleLength B X⟩ / (2 * X) ≤
          terminalIntegral (W X) X (exampleLength B X)

/-- Uniform upper bound at arbitrary fixed location and length multiples of X and h.
The tests here are completely unrestricted. -/
def scarcityStatement : Prop :=
  ∀ (b B K C : ℝ) (s : ℕ), 1 < b → b < B → 0 < K → 0 < C →
    ∀ (P : ℝ → ℝ) (p₀ : ℝ → ℕ),
      (∀ᶠ X in atTop, p₀ X ∈ logPrimeBand X (secondLower B) (secondUpper B)) →
      (∀ᶠ X in atTop, ∀ (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
        Pairwise (fun i j => Disjoint (I i).points (I j).points) →
        (∀ i, 0 ≤ (I i).v ∧ (I i).v ≤ K * X ∧ (I i).length ≤ K * exampleLength B X ∧
          PositivelyCorrelated (exampleWeight b B s X (P X) (p₀ X)) (I i) (A i)) →
        (m : ℝ) ≤ (2 * K) * (X / (p₀ X : ℝ))) ∧
      (fun X => X / (p₀ X : ℝ)) =o[atTop]
        (fun X => X / (exampleLength B X * spectralEnvelope C X))

/-- The constant observable and coefficients realize the largest possible correlation
on each fixed window, even among all one-bounded tests. -/
def constantTestStatement : Prop :=
  ∀ (b B X P : ℝ) (s p₀ : ℕ) (I : ShortInterval), 0 ≤ I.v → 0 < I.length →
    OneBounded (fun _ => 1) ∧
    (∀ p ∈ logPrimeBand X b B, ∀ n : ℕ, 0 < n →
      (fun _ : ℕ => (1 : ℂ)) (p * n) = 1 * (fun _ : ℕ => (1 : ℂ)) n) ∧
    IsTerminalAtom.{0, 0} 1 1 0 1 I (fun _ => 1) ∧
    ∀ A : IntegerSequence, OneBoundedOnIntegers A →
      ‖I.average (fun n => zeroExtend (fun _ => 1) n * conjugate (A n))
        (intervalWeight (exampleWeight b B s X P p₀))‖ ≤
        constantCorrelation (exampleWeight b B s X P p₀) I

end

end LocalUniformity.SpBandExampleSpec
