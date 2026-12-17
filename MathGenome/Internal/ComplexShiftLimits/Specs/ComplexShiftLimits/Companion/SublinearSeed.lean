import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingZeroEntropy

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.SublinearSeedSpec

open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable word)
open CodingSeedSpec (Seed HasSeeds weightedError)
open CodingZeroEntropy.Specs (unitCutoff wordEntropy)

universe u

/-- The full-word message gives an exact seed at the unit prefix, with the
divisor law concentrated at one and no primes used by the cutoff. -/
def fullWordSeeds : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
    Tendsto (fun n : ℕ => wordEntropy O n / (n : ℝ)) atTop (𝓝 0) →
    ∃ (η : ℕ → ℝ) (s : ∀ j, Seed O (η j)),
      Antitone η ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ j, (s j).primes = ∅ ∧ (s j).T₀ = unitCutoff ∧
        (s j).π₀.mass = Finsupp.single 1 1 ∧ (s j).M₀ = 1 ∧
        (∀ z, (s j).wIn.toFun z = 1 ∧ (s j).rho z = 1) ∧
        (s j).Y = word O (s j).n ∧
        (∃ decode : Fin (s j).alphabetSize → Fin (s j).n → ℝ,
          ∀ x, decode ((s j).message x) = word O (s j).n x) ∧
        weightedError O (s j).T₀ (s j).rho (s j).Y = 0 ∧
        (s j).K₀ ≤ wordEntropy O (s j).n

/-- Sublinear word entropy suffices for the initial approximation hypothesis. -/
def hasSeedsOfSublinearEntropy : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
    Tendsto (fun n : ℕ => wordEntropy O n / (n : ℝ)) atTop (𝓝 0) → HasSeeds O

end ComplexShiftLimits.Companion.SublinearSeedSpec
