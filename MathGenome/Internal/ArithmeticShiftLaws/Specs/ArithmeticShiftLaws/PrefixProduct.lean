import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped ENNReal

namespace ArithmeticShiftLaws.PrefixProductSpecs

universe u v w

abbrev Prefix (E : ℕ → Type u) (n : ℕ) := (i : Fin n) → E i

def restrictLetter {E : ℕ → Type u} (n : ℕ) (x : (i : ℕ) → E i) : Prefix E n :=
  fun i => x i

def truncateLetter {E : ℕ → Type u} {n m : ℕ} (h : n ≤ m)
    (x : Prefix E m) : Prefix E n :=
  fun i => x (Fin.castLE h i)

def prefixPath {E : ℕ → Type u} (n : ℕ) (x : Path ((i : ℕ) → E i)) : Path (Prefix E n) :=
  fun j => restrictLetter n (x j)

/-- The intrinsic kernels of all finite prefixes, pulled back to the full observation. -/
def prefixKernels {E : ℕ → Type u} [∀ i, MeasurableSpace (E i)]
    (k : (n : ℕ) → Path (Prefix E n) → Path (ProbabilityMeasure (Prefix E n)))
    (x : Path ((i : ℕ) → E i)) : Path ((n : ℕ) → ProbabilityMeasure (Prefix E n)) :=
  fun j n => k n (prefixPath n x) j

/-- Finite-prefix conditional products extend to the whole countable alphabet.
The same full kernel retains product identities for finite families of maps of
one prefix letter, including the grouped rational-position marginals. -/
def PrefixProduct : Prop :=
  ∀ {E : ℕ → Type u} [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    (ν : ProcessLaw ((i : ℕ) → E i)), Stationary ν →
    (∀ n, ConditionalLawSpec.hasConditionalProductValue.{u,v} (ν.map (prefixPath n))) →
    ∃ (k : (n : ℕ) → Path (Prefix E n) → Path (ProbabilityMeasure (Prefix E n)))
      (K : Path ((i : ℕ) → E i) → Path (ProbabilityMeasure ((i : ℕ) → E i))),
      let P : Measure (Path ((i : ℕ) → E i)) := ν
      let B := prefixKernels k
      (∀ n, KernelFieldsSpecs.ObservedKernel (ν.map (prefixPath n)) (k n)) ∧
      Measurable B ∧
      (∀ (n m : ℕ) (h : n ≤ m),
        ∀ᵐ x ∂P, ∀ j, B x j n = (B x j m).map (truncateLetter h)) ∧
      Stationary (ν.map (fun x => pairPaths (B x) x)) ∧
      processEntropy (ν.map B) = 0 ∧
      (∀ n (J : Finset ℤ),
        @IsConditionalLaw _ _ MeasurableSpace.pi _ P (observedField P B univ) (fun x (j : J) => prefixPath n x j)
          (finiteKernelProduct (fun x j => B x j n) J)) ∧
      RecoveryBridgeSpecs.RealizationProduct P B id K ∧
      (∀ n, ∀ᵐ x ∂P, ∀ j, (K x j).map (restrictLetter n) = B x j n) ∧
      (∀ (n : ℕ) (j : ℤ) {ι : Type w} [Fintype ι] {F : ι → Type w}
        [∀ i, MeasurableSpace (F i)] (g : (i : ι) → Prefix E n → F i),
        (∀ i, Measurable (g i)) →
        (∀ᵐ x ∂P, ((B x j n).map (fun a i => g i a) : Measure ((i : ι) → F i)) =
          Measure.pi (fun i => ((B x j n).map (g i) : Measure (F i)))) →
        ∀ᵐ x ∂P, ((K x j).map (fun a i => g i (restrictLetter n a)) :
            Measure ((i : ι) → F i)) =
          Measure.pi (fun i => ((K x j).map (g i ∘ restrictLetter n) : Measure (F i)))) ∧
      ConditionalLawSpec.hasConditionalProductValue.{u,u} ν

end ArithmeticShiftLaws.PrefixProductSpecs
