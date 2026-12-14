import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Laws
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Info
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GoodScales

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.DecrementSpec

open LawsSpec
open InfoSpec
noncomputable section

/-- Offset indices start at zero, so a length L word records Z₁ through Z_L. -/
def wordOffsets (C t : ℕ) : Finset ℕ :=
  Finset.range (primeWordLength C (2 ^ t))

/-- The prime subtype version of the full dyadic prime band. -/
def band (t : ℕ) : Finset Prime :=
  ((primeBand (2 ^ t)).attach).map
    ⟨fun (p : primeBand (2 ^ t)) => ⟨p.val, (Finset.mem_filter.mp p.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : Prime => p.val) h)⟩

def earlier (t : ℕ) : Finset Prime :=
  (Finset.Ico 1 t).biUnion band

def wordEntropy (μ : Family) (S : Finset ℕ) (P : Finset Prime) : ℝ :=
  conditionalEntropy (μ S P)

def normalizedEntropy (μ : Family) (C t : ℕ) : ℝ :=
  wordEntropy μ (wordOffsets C t) (earlier t) / (primeWordLength C (2 ^ t) : ℝ)

def informationCost (μ : Family) (C t : ℕ) : ℝ :=
  wordEntropy μ (wordOffsets C t) (earlier t) -
    wordEntropy μ (wordOffsets C t) (earlier (t + 1))

/-- A tuple indexed by the singleton prime set represents the single residue. -/
def primeInformation (μ : Family) (C t : ℕ) (p : Prime) : ℝ :=
  mutualInformation (μ (wordOffsets C t) {p})

/-- The complete entropy bound and scale selection for the consistent limiting laws. -/
def decrementStatement : Prop :=
  ∀ (A C : ℕ) (μ : Family), 0 < A → 0 < C → A ∣ C →
    probability μ → normalized μ → consistent μ → shiftInvariant A μ → uniformResidues μ →
    (∀ t : ℕ, 1 ≤ t →
      0 ≤ normalizedEntropy μ C (t + 1) ∧
      normalizedEntropy μ C (t + 1) ≤ normalizedEntropy μ C t -
        informationCost μ C t / (primeWordLength C (2 ^ t) : ℝ) ∧
      (∑ p ∈ band t, primeInformation μ C t p) ≤ informationCost μ C t) ∧
    Summable (fun t : ℕ => informationCost μ C (t + 1) / (2 : ℝ) ^ (t + 1)) ∧
    (∑' t : ℕ, informationCost μ C (t + 1) / (2 : ℝ) ^ (t + 1)) ≤ C * Real.log 2 ∧
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 1 ≤ s n ∧ PrimeBandAdmissible (2 ^ s n)) ∧
      Tendsto (fun n => informationCost μ C (s n) / (primeBandCount (2 ^ s n) : ℝ))
        atTop (𝓝 0)

end
end LocalUniformity.DecrementSpec
