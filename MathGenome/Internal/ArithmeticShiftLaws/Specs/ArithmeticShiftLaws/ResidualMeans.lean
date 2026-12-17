import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterMeans
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EulerMeans

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.ResidualMeansSpec

noncomputable section

open CoreSpec CharacterDataSpec
open ShiftLimits.FiniteFourierSpec (moment)

/-- The signed product of a finite row, with negative powers taken in the phase group. -/
def signedPhaseProduct {m : ℕ} (g : Fin m → CompletePhase) (u : Fin m → ℤ) :
    CompletePhase :=
  ∏ i, g i ^ u i

/-- All the selected comparisons use the same row index and sampling integer. -/
def residualRows {I : Type*} {m : ℕ} (f : ℕ → I → CompletePhase)
    (a : Fin m → CharacterExponent I) (d : Fin m → CharacterComparison)
    (j : ℕ) (i : Fin m) : CompletePhase :=
  residualPhase (d i) (fun k => characterMonomial (f k) (a i)) j

abbrev signedPhaseProductType := type_of% @signedPhaseProduct
abbrev residualRowsType := type_of% @residualRows

def signedPhaseProduct_evalStatement : Prop :=
  ∀ {m : ℕ} (g : Fin m → CompletePhase) (u : Fin m → ℤ) (n : ℕ),
    (signedPhaseProduct g u n : ℂ) = CharacterMeansSpec.characterValue (fun i n => g i n) u n

/-- This form of the Euler product only evaluates the signed row at primes. -/
def eulerProduct_eq_primeValuesStatement : Prop :=
  ∀ (N : ℕ) (v : CompletePhase) (s : ℂ),
    EulerMeansSpec.eulerProduct N (fun n => v n) s =
      ∏ p ∈ LocalUniformity.primesUpTo (N : ℝ),
        (1 + ∑ k ∈ Finset.Icc 1 (Nat.log p N),
          (v p : ℂ) ^ k * EulerMeansSpec.positivePower p (-(k : ℂ) * s))

/-- Extract the centre rotations and the joint residual law on a single subsequence.
Each coordinate mean is the corresponding Fourier coefficient of that law. -/
def exists_commonResidualExtractionStatement : Prop :=
  ∀ {I : Type*} {m : ℕ} (N : ℕ → ℕ+) (f : ℕ → I → CompletePhase)
    (a : Fin m → CharacterExponent I) (d : Fin m → CharacterComparison),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    IsCharacterComparisonFamily N f a d →
    let g := residualRows f a d
    ∃ (σ : ℕ → ℕ) (c : Fin m → Circle) (ν : ProbabilityMeasure (Fin m → Circle)),
      StrictMono σ ∧
      (∀ i, HasCharacterCentreLimit (N ∘ σ) (d i) (c i)) ∧
      ShiftLimits.ProcessSpec.WeakConverges atTop
        (fun j => CharacterMeansSpec.oneSiteLaw (fun i n => g (σ j) i n)
          (N (σ j)) (N (σ j)).property) ν ∧
      (∀ i, HasResidualMeanLimit (N ∘ σ) { d i with frequency := (d i).frequency ∘ σ }
        (fun j => characterMonomial (f (σ j)) (a i)) (moment ν (Pi.single i 1))) ∧
      (∀ u : Fin m → ℤ, Tendsto
        (fun j => CharacterMeansSpec.divisorMean (fun i n => g (σ j) i n) u (N (σ j)))
        atTop (𝓝 (moment ν u)))

/-- At any common weak limit, choose a smoothing window independently of the signed
exponent. For each exponent the Euler integral is eventually within the requested
accuracy of its limiting moment, including the individual means. -/
def residualEulerAccuracyStatement : Prop :=
  ∀ {m : ℕ} (N : ℕ → ℕ) (g : ℕ → Fin m → CompletePhase) (hN : IsCutoffSequence N)
    (ν : ProbabilityMeasure (Fin m → Circle)),
    ShiftLimits.ProcessSpec.WeakConverges atTop
      (fun j => CharacterMeansSpec.oneSiteLaw (fun i n => g j i n) (N j) (hN.1 j)) ν →
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (w : ℝ → ℝ), 0 < δ ∧ δ < 1 / 4 ∧ EulerMeansSpec.IsWindow δ w ∧
        ∀ u : Fin m → ℤ, ∀ᶠ j in atTop,
          ‖EulerMeansSpec.truncatedMean (N j) (fun n => signedPhaseProduct (g j) u n) w -
            moment ν u‖ < ε

end

end ArithmeticShiftLaws.ResidualMeansSpec
