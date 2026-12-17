import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RegularExtension

namespace ArithmeticShiftLaws.TailDimensionSpec

open CoreSpec GermsSpec StableSpanSpec TailQuotientSpec

/-- With columns avoiding the exceptional primes, every admissible matrix
has rank at most the dimension of the intrinsic dual. -/
def restrictedRank_le_intrinsicDimensionStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q},
    TailIdentification (L := L) F hW →
    IsStablePrimeSet V Q → IsRepresentation F V L →
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    ∀ (_I : IntrinsicData F) (Q₀ : Finset ℕ),
      (Q₀ : Set ℕ) = exceptionalPrimes F →
      restrictedCoprimeRank F Q₀ ≤ (Module.finrank ℂ (RowDual F) : ℕ∞)

/-- Every finite set of primes can be avoided by the columns of a nonsingular
admissible rectangle of the intrinsic dimension. -/
def exists_intrinsicDimension_rectangleStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q},
    TailIdentification (L := L) F hW →
    IsStablePrimeSet V Q → IsRepresentation F V L →
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    ∀ (_I : IntrinsicData F) (Q₀ S : Finset ℕ),
      (Q₀ : Set ℕ) = exceptionalPrimes F → IsPrimeSet S →
      ∃ (a b : Fin (Module.finrank ℂ (RowDual F)) → ℕ+),
        Admissible a b ∧ (∀ j, Avoids (b j : ℕ) S) ∧
        (rectangleMatrix F a b).det ≠ 0

/-- The dimension of the intrinsic dual equals the tail rank. -/
def tailRank_eq_intrinsicDimensionStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q},
    TailIdentification (L := L) F hW →
    IsStablePrimeSet V Q → IsRepresentation F V L →
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    ∀ (_I : IntrinsicData F) (Q₀ : Finset ℕ),
      (Q₀ : Set ℕ) = exceptionalPrimes F →
      tailRank F = (Module.finrank ℂ (RowDual F) : ℕ∞)

end ArithmeticShiftLaws.TailDimensionSpec
