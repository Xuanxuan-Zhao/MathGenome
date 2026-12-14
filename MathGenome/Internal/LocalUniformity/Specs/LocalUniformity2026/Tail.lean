import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData

open Filter
open scoped BigOperators

namespace LocalUniformity.TailSpec

noncomputable section
open scoped Classical

/-- The smooth tail, with `n.primeFactors.card` counting distinct primes. -/
def smoothTailTerm (X : ℝ) (n : ℕ) : ℝ :=
  if n ∈ smoothNumbers (modelCutoff X) ∧ modelDivisorCutoff X < (n : ℝ) then
    (2 : ℝ) ^ n.primeFactors.card / (n : ℝ)
  else 0

/-- Inclusive count of positive rough integers at the real cutoff. -/
def roughCount (R Z : ℝ) : ℕ :=
  ((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ roughNumbers R)).card

def smoothTailTermType := ℝ → ℕ → ℝ

def roughCountType := ℝ → ℝ → ℕ

def densityScaleStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      c / Real.log (modelCutoff X) ≤ roughDensity (modelCutoff X) ∧
      roughDensity (modelCutoff X) ≤ C / Real.log (modelCutoff X)

def smoothTailStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      Summable (smoothTailTerm X) ∧
      (∑' n : ℕ, smoothTailTerm X n) ≤ C * (modelLog X) ^ (-J)

def roughCountAsymptoticStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, modelLower X ≤ Z → Z ≤ modelUpper X →
      |(roughCount (modelCutoff X) Z : ℝ) - roughDensity (modelCutoff X) * Z| ≤
        C * Z * (modelLog X) ^ (-J)

end
end LocalUniformity.TailSpec
