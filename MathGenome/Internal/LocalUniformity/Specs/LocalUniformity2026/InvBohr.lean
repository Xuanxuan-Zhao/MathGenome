import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteFourier
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPeriods
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Analysis.Normed.Group.AddCircle

open scoped BigOperators Pointwise ComplexConjugate

namespace LocalUniformity.InvBohrSpec

noncomputable section

variable {M : ℕ} [NeZero M]

/-- Fourier coefficient of the uniform probability density on a nonempty set.
With normalized counting measure the normalization is by the size of the set. -/
def uniformCoefficient (T : Finset (ZMod M)) (ℓ : ZMod M) : ℂ :=
  finiteAverage T fun t => conj (FiniteFourierSpec.cyclicCharacters M ℓ t)

/-- The circle norm gives the distance of the phase to the nearest integer. -/
def bohr (S : Finset (ZMod M)) (ρ : ℝ) : Set (ZMod M) :=
  {x | ∀ ℓ ∈ S, ‖ZMod.toAddCircle (ℓ * x)‖ ≤ ρ}

def radius (α : ℝ) (S : Finset (ZMod M)) : ℝ :=
  Real.sqrt α / (1000 * (1 + (S.card : ℝ)))

def largeSpectrumStatement : Prop :=
  ∀ (M : ℕ) [NeZero M] (T : Finset (ZMod M)), T.Nonempty →
    ∃ S : Finset (ZMod M), (S.card : ℝ) ≤ 16 * Real.log (2 / InvPeriodsSpec.density T) ∧
      ∀ ℓ : ZMod M, 1 / 2 ≤ ‖uniformCoefficient T ℓ‖ → ℓ ∈ S.addSpan

def bohrNeighborhoodStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)), A.Nonempty →
    let α := InvPeriodsSpec.density A
    ∃ S : Finset (ZMod M), (1 : ZMod M) ∈ S ∧
      (S.card : ℝ) ≤ C * (2 + Real.log (1 / α)) ^ 4 ∧
      bohr S (radius α S) ⊆ ((A + A - (A + A) : Finset (ZMod M)) : Set (ZMod M))

end

end LocalUniformity.InvBohrSpec
