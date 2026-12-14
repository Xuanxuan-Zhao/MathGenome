import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHits

namespace LocalUniformity.DenseRecurrenceSpec

open InvHitsSpec

/-- A product of integer intervals `(aᵢ, aᵢ + Lᵢ]`. -/
def box {r : ℕ} (a : Fin r → ℤ) (L : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (a i + 1) (a i + (L i : ℤ)))

/-- The small-values part of Lemma N.1, with the constant coefficient included. -/
def recurrenceStatement : Prop := InvHitsSpec.recurrenceStatement

/-- The exponential-sum part of Lemma N.1, on the original box and its
comparable translated boxes. The degree and dimension are fixed before the
loss and length exponents are chosen. -/
def exponentialSumStatement : Prop :=
  ∀ (r d radius inputExponent : ℕ), ∃ outputExponent lengthExponent : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → InvSizeSpec.LongEnough A lengthExponent N →
    ∀ (a : Fin r → ℤ) (L : Fin r → ℕ) (c : Exponent r d → ℝ),
      (∀ i, -((radius * N : ℕ) : ℤ) ≤ a i ∧ a i + (L i : ℤ) ≤ (radius * N : ℕ)) →
      (∀ i, (N : ℝ) / InvSizeSpec.Q A inputExponent ≤ (L i : ℝ)) →
      InvSizeSpec.precision A inputExponent ≤
        ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖ →
      ∀ β, 0 < weight β →
        InvSizeSpec.Rj A outputExponent N (weight β) (fun _ : Fin 1 => c β)

end LocalUniformity.DenseRecurrenceSpec
