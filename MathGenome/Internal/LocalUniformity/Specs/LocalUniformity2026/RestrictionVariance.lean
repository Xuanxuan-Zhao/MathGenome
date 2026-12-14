import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteFourier

open scoped BigOperators

namespace LocalUniformity.RestrictionVarianceSpec

noncomputable section

/-- The unweighted interval sum normalized by the real length. -/
def intervalMean (N : ℕ) (V : ℝ) (C : ℕ → ℂ) : ℂ :=
  (∑ i ∈ initialSegment N, C i) / (V : ℂ)

/-- The restriction statistic at a residue of `i`, with the normalization
associated to the length of the dilated interval. -/
def restrictedMean (p N : ℕ) (V : ℝ) (C : ℕ → ℂ) (r : ZMod p) : ℂ :=
  ((p : ℂ) / (V : ℂ)) * ∑ i ∈ initialSegment N, if (i : ZMod p) = r then C i else 0

/-- The expectation of the squared complex modulus of the centered statistic.
For independent uniform residues across the current primes, each marginal
expectation uses exactly this uniform average on `ZMod p`. -/
def restrictionVariance (p : ℕ) [NeZero p] (N : ℕ) (V : ℝ) (C : ℕ → ℂ) : ℝ :=
  finiteAverage Finset.univ fun r : ZMod p =>
    ‖restrictedMean p N V C r - intervalMean N V C‖ ^ 2

def restrictionMeanStatement : Prop :=
  ∀ (p : ℕ) [NeZero p] (N : ℕ) (V : ℝ) (C : ℕ → ℂ),
    finiteAverage Finset.univ (restrictedMean p N V C) = intervalMean N V C

def restrictionVarianceStatement : Prop :=
  ∀ (p : ℕ) [NeZero p] (N : ℕ) (V : ℝ) (C : ℕ → ℂ),
    restrictionVariance p N V C =
      (∑ b ∈ initialSegment (p - 1),
        ‖∑ i ∈ initialSegment N, C i * additivePhase ((b : ℝ) * (i : ℝ) / p)‖ ^ 2) / V ^ 2

/-- A finite-scale estimate. In the paper `|N - V| ≤ 1` and
`V ≍ h P^j`, so the length inequalities used here hold at large scale. -/
def averageVarianceStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ),
    1 ≤ P → ∀ law : QuantSpec.PrimeBandLaw P primes ν,
    ∀ (N : ℕ) (V : ℝ) (C : ℕ → ℂ), 1 ≤ V → (N : ℝ) ≤ V + 1 →
    (∀ i ∈ initialSegment N, ‖C i‖ ≤ 1) →
      (∑ p ∈ primes.attach, ν p.val * @restrictionVariance p.val
        ⟨(law.2 p.val p.property).1.ne_zero⟩ N V C) ≤
        K * (V + P ^ 2) / ((primes.card : ℝ) * V)

def deviationStatement : Prop :=
  ∀ (p : ℕ) [NeZero p] (N : ℕ) (V : ℝ) (C : ℕ → ℂ),
    0 < V → (∀ i ∈ initialSegment N, ‖C i‖ ≤ 1) →
    ∀ r : ZMod p, ‖restrictedMean p N V C r - intervalMean N V C‖ ≤
      (2 * (N : ℝ) + (p : ℝ)) / V

end

end LocalUniformity.RestrictionVarianceSpec
