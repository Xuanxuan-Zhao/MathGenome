import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FitSystem
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RegularExtension
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailTable

namespace ArithmeticShiftLaws.FitEquivalenceSpec

open CoreSpec GermsSpec FitSystemSpec PrimeSpacesSpec
  StableSpanSpec StableIdealSpec TailQuotientSpec RegularExtensionSpec TailTableSpec

/-- A representation yields feasible data on its own algebra, with the stable
subalgebra and quotient and with the original labels on selected local bases. -/
def fitSystem_of_representationStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ)
    (T : FitTable F Q₀), (Q₀ : Set ℕ) = exceptionalPrimes F → IsTailTable F Q₀ T →
    ∀ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ), IsRepresentation F V L →
      ∃ (S : FitSystem F I Q₀ T A) (Q : Finset ℕ),
        IsStablePrimeSet V Q ∧ Q₀ ⊆ Q ∧ S.L = L ∧
        ∃ (hW : S.subalgebra.toSubmodule = primeAvoidingSpan V Q)
          (U : TailIdentification (L := L) F hW),
          (∀ x : S.subalgebra, S.π x =
            U.dualEquiv (Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q S.subalgebra) x)) ∧
          ∀ p : Q₀, ∃ (s : Set ℕ) (b : Module.Basis s ℂ (PrimeSpace F p.val)),
            0 ∈ s ∧ ∀ k : s, b k = primeSpaceLabel F p.val k.val ∧
              S.j p (b k) = V (p.val ^ k.val)

/-- Feasible data yield a representation on the same algebra and with the same
linear form. Its prime-power labels are exceptional images or lifts from the
stable subalgebra, respectively. -/
def representation_of_fitSystemStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ)
    (T : FitTable F Q₀), (Q₀ : Set ℕ) = exceptionalPrimes F → IsTailTable F Q₀ T →
    ∀ S : FitSystem F I Q₀ T A,
      ∃ V : ℕ → A, IsRepresentation F V S.L ∧
        (∀ (p : Q₀) (ν : ℕ), V (p.val ^ ν) = S.j p (primeSpaceLabel F p.val ν)) ∧
        ∀ (p : ℕ) (hp : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν),
          ∃ x : S.subalgebra, (x : A) = V (p ^ ν) ∧ S.π x = regularLabel F p hp ν hν

end ArithmeticShiftLaws.FitEquivalenceSpec
