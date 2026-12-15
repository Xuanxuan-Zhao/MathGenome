import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.CodingZeroEntropy.Specs

open CodingModelSpec CodingObservableSpec CodingSeedSpec

/-- The prefix cutoff used for the full-word message. -/
def unitCutoff : Cutoff := ⟨1, zero_lt_one⟩

/-- The entropy of the whole word under the original unit prefix law. -/
noncomputable def wordEntropy {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (n : ℕ) : ℝ :=
  ApEntropyDefsSpec.letterEntropyReal (P.M unitCutoff) (word O n)

def FullWordSeeds : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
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

def HasSeedsOfSublinearEntropy : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
    Tendsto (fun n : ℕ => wordEntropy O n / (n : ℝ)) atTop (𝓝 0) → HasSeeds O

end OrdinaryV89.CodingZeroEntropy.Specs
