import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterLattice
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.LinearAlgebra.Finsupp.Pi

open Filter Module Matrix
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.ComponentFrequencySpec

open CharacterDataSpec CharacterPhaseSpec BackgroundSpec CharacterLatticeSpec
open ComplexShiftLimits.LatticeSpec (ExponentVector)

noncomputable section

def removeComponentFrequencies {s : ℕ} (v : Fin s → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (j : ℕ) (i : Fin s) : CoreSpec.CompletePhase :=
  v i / twist (t j i)

/-- Bounded distance from a single character of fixed positive modulus with
the indicated Archimedean frequency. -/
def FixedCharacterDistance (N : ℕ → ℕ+) (f : ℕ → CoreSpec.CompletePhase)
    (t : ℕ → ℝ) : Prop :=
  ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (B : ℝ),
    ∀ᶠ j in atTop,
      primeDistance (N j) (fun n => f j n) (fun n => (characterStar χ * twist (t j)) n) ≤ B

def primeMassAtMultipleStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (q : ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => ∑ p ∈ LocalUniformity.primesUpTo ((q : ℝ) * (N j : ℝ)) \
      LocalUniformity.primesUpTo (N j : ℝ), 1 / (p : ℝ)) atTop (𝓝 0)

/-- The modulus, character, frequency, and prime limit of a comparison can
all be kept at a fixed positive integer multiple of the cutoff. -/
def componentComparisonCutoffStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (q : ℕ+) (f : ℕ → CoreSpec.CompletePhase) (d : CharacterComparison),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (IsCharacterComparisonAlong N f d ↔ IsCharacterComparisonAlong (fun j => q * N j) f d)

/-- A fixed comparison keeps the same character and frequencies at each multiple. -/
def fixedCharacterDistanceAtMultipleStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (q : ℕ+) (f : ℕ → CoreSpec.CompletePhase) (t : ℕ → ℝ)
    (k : ℕ+) (χ : DirichletCharacter ℂ (k : ℕ)) (B : ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ᶠ j in atTop,
      primeDistance (N j) (fun n => f j n) (fun n => (characterStar χ * twist (t j)) n) ≤ B) →
    ∀ᶠ j in atTop,
      primeDistance (q * N j : ℕ+) (fun n => f j n)
        (fun n => (characterStar χ * twist (t j)) n) ≤ B + 4

def componentFrequenciesStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ → ℕ+) (v : Fin s → CoreSpec.CompletePhase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (φ : ℕ → ℕ) (Γ : Submodule ℤ (ExponentVector s)) (m : ℕ)
      (b : Basis (Fin m) ℤ Γ) (d : Fin m → CharacterComparison)
      (S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (t : ℕ → Fin s → ℝ),
      StrictMono φ ∧ StabilizedComparisonTests (N ∘ φ) (fun _ => v) ∧
      (realBasisMatrix b).mulVecLin.comp S = LinearMap.id ∧
      (∀ j, t j = S (fun i => (d i).frequency j)) ∧ (m = 0 → t = 0) ∧
      ∀ q : ℕ+,
        let M := fun j => q * N (φ j)
        let w := removeComponentFrequencies v t
        let e := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
        HasPolynomialFrequencyGrowth M t ∧
        admissibleExponents M (fun _ => v) = {a | e a ∈ Γ} ∧
        IsCharacterComparisonFamily M (fun _ => v) (fun i => e.symm (b i : ExponentVector s)) d ∧
        (∀ a : CharacterExponent (Fin s), e a ∈ Γ →
          FixedCharacterDistance M (fun j => characterMonomial (w j) a) (fun _ => 0)) ∧
        (∀ a : CharacterExponent (Fin s), e a ∉ Γ → ∀ C : ℕ,
          ∀ᶠ j in atTop, ¬ ComparisonSucceeds (M j) (characterMonomial (w j) a) C)

def givenComponentFrequenciesStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ → ℕ+) (v : Fin s → CoreSpec.CompletePhase) (t : ℕ → Fin s → ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    HasPolynomialFrequencyGrowth N t →
    (∀ i, FixedCharacterDistance N (fun _ => v i) (fun j => t j i)) →
    ∀ q : ℕ+,
      let M := fun j => q * N j
      HasPolynomialFrequencyGrowth M t ∧ admissibleExponents M (fun _ => v) = Set.univ ∧
      ∀ a : CharacterExponent (Fin s),
        FixedCharacterDistance M (fun j => characterMonomial (removeComponentFrequencies v t j) a)
          (fun _ => 0)

abbrev removeComponentFrequenciesType := type_of% @removeComponentFrequencies
abbrev FixedCharacterDistanceType := type_of% @FixedCharacterDistance

end
end ArithmeticShiftLaws.ComponentFrequencySpec
