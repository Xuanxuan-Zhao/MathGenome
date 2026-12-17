import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Set.OrdConnected

open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.ResidueMomentsSpec

open CountModelSpec

noncomputable section

/-- A finite family of tests, with repetitions allowed, on the prime coordinates. -/
def integerCylinder (L : List (Σ p : Nat.Primes, ZMod p.val)) : Set ℕ :=
  {n | ∀ a ∈ L, (n : ZMod a.1.val) = a.2}

def modelCylinder (L : List (Σ p : Nat.Primes, ZMod p.val)) : Set PrimeResidues :=
  {R | ∀ a ∈ L, R a.1 = a.2}

/-- Uniform discrepancy for residue tests in any fixed positive-length position cell. -/
def residueCylinderComparisonStatement : Prop :=
  ∀ (q : ℕ+) (a : ZMod q.val) (I : Set ℝ),
    Set.OrdConnected I → I ⊆ Set.Ioo 0 1 →
    (∃ u ∈ I, ∃ v ∈ I, u < v) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (countSampleSet N q a I).Nonempty ∧
      ∀ (L : List (Σ p : Nat.Primes, ZMod p.val)),
        (∀ x ∈ L, ¬ x.1.val ∣ q.val) →
        |(countSampleLaw N q a I).toMeasure.real (integerCylinder L) -
          independentPrimeResidues.toMeasure.real (modelCylinder L)| ≤ C / N

/-- A Gaussian factor can use any fixed real linear combination of positions.
A band factor is the unscaled count at its indicated position. -/
def integerFactor (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (n : ℕ) : ℝ :=
  match f with
  | .inl v => truncatedCountSum N q S (if omitBand then some θ else none) v n
  | .inr s => CoreSpec.signedExtension (0 : ℝ)
      (fun k => (CountRowsSpec.poissonPrimeCount θ N k : ℝ))
      (ScaleReadingsSpec.primitiveArgument s n)

def modelFactor (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (R : PrimeResidues) : ℝ :=
  match f with
  | .inl v => modelTruncatedCountSum N q S (if omitBand then some θ else none) v R
  | .inr s => modelPoissonPrimeCount θ N s R

/-- One factor for each entry of the list, so the total order is its length.
Repeated entries give powers. The two expectations use the same forms, truncation,
and moving band. -/
def residueMixedMomentsStatement : Prop :=
  ∀ (q : ℕ+) (a : ZMod q.val) (I : Set ℝ),
    Set.OrdConnected I → I ⊆ Set.Ioo 0 1 →
    (∃ u ∈ I, ∃ v ∈ I, u < v) →
    ∀ (S : Finset ℚ) (θ : ℝ), 0 < θ →
    ∀ (omitBand : Bool) (F : List ((ℚ → ℝ) ⊕ ℚ)),
    (∀ s, Sum.inr s ∈ F → s ∈ S) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      |(∫ n, (F.map (fun f => integerFactor N q S θ omitBand f n)).prod
          ∂(countSampleLaw N q a I).toMeasure) -
        (∫ R, (F.map (fun f => modelFactor N q S θ omitBand f R)).prod
          ∂independentPrimeResidues.toMeasure)| ≤ C * countTruncationLevel N ^ F.length / N

end

end ArithmeticShiftLaws.ResidueMomentsSpec
