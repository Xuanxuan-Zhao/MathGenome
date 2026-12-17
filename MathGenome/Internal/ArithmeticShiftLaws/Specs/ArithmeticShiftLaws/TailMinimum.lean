import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntrinsicTail

namespace ArithmeticShiftLaws.TailMinimumSpec

open CoreSpec GermsSpec RegularExtensionSpec

/-- The minimum equals the tail dimension precisely when every prime is regular. -/
def minimumDimension_eq_tailRank_iffStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    (minimumDimension F = tailRank F ↔ exceptionalPrimes F = ∅)

/-- In the absence of exceptional primes, a minimal representation is isomorphic
to the intrinsic one, preserving all positive values and the observation form. -/
def minimalRepresentation_equiv_intrinsicStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    exceptionalPrimes F = ∅ →
    ∀ (I : IntrinsicData F), ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      [FiniteDimensional ℂ A] (V : ℕ → A) (L : A →ₗ[ℂ] ℂ),
      IsRepresentation F V L → (Module.finrank ℂ A : ℕ∞) = minimumDimension F →
      letI := I.toGermAlgebra.toCommRing
      letI := I.toGermAlgebra.toAlgebra
      ∃ e : A ≃ₐ[ℂ] RowDual F,
        (∀ n : ℕ, 0 < n → e (V n) = regularTailMap F I ∅ n) ∧
        ∀ x : A, e x (row F 1) = L x

end ArithmeticShiftLaws.TailMinimumSpec
