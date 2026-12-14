import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ScalarLeading
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace LocalUniformity.InvHitsSpec

open scoped BigOperators

/-- Monomial exponents in a polynomial of coordinatewise degree at most `d`.
A total degree bound of `d` is represented by setting the unused coefficients to zero. -/
abbrev Exponent (r d : ℕ) := Fin r → Fin (d + 1)

def weight {r d : ℕ} (β : Exponent r d) : ℕ := ∑ i, (β i).val

noncomputable def evaluate {r d : ℕ} (c : Exponent r d → ℝ) (h : Fin r → ℤ) : ℝ :=
  ∑ β, c β * ∏ i, (h i : ℝ) ^ (β i).val

/-- The box consists of integer vectors with all coordinates in the closed interval. -/
def InBox {r : ℕ} (N : ℕ) (h : Fin r → ℤ) : Prop :=
  ∀ i, -(N : ℤ) ≤ h i ∧ h i ≤ (N : ℤ)

/-- The small-values assertion of Lemma N.1, including the constant coefficient.
The output and length exponents are uniform in the positive order of approximation. -/
def recurrenceStatement : Prop :=
  ∀ (r d inputExponent : ℕ), ∃ outputExponent lengthExponent : ℕ,
    ∀ (A : ℝ) (N j : ℕ), 2 ≤ A → InvSizeSpec.LongEnough A lengthExponent N → 0 < j →
    ∀ (c : Exponent r d → ℝ) (S : Finset (Fin r → ℤ)),
      (∀ h ∈ S, InBox N h) →
      (N : ℝ) ^ r / InvSizeSpec.Q A inputExponent ≤ (S.card : ℝ) →
      (∀ h ∈ S, ScalarLeadingSpec.integerDistance (evaluate c h) ≤
        InvSizeSpec.Q A inputExponent / (N : ℝ) ^ j) →
      ∀ β, InvSizeSpec.Rj A outputExponent N (j + weight β) (fun _ : Fin 1 => c β)

end LocalUniformity.InvHitsSpec
