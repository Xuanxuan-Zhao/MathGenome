import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailMinimum
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteMinimum

open scoped BigOperators

namespace ArithmeticShiftLaws.RankCriterionSpec

open CoreSpec GermsSpec RegularExtensionSpec PrimeSpacesSpec TailTableSpec
open FitSystemSpec FitEquationsSpec

/-- The coprime rank criterion for functions nonzero on the positive integers. -/
def coprimeRankCriterionStatement : Prop :=
  ∀ F : ℕ → ℂ, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    (coprimeRank F < ⊤ ↔ minimumDimension F < ⊤) ∧
    (coprimeRank F < ⊤ →
      1 ≤ tailRank F ∧ tailRank F ≤ coprimeRank F ∧ coprimeRank F ≤ minimumDimension F ∧
      ∃ Q : Finset ℕ, (Q : Set ℕ) = exceptionalPrimes F ∧
        FiniteDimensional ℂ (RowDual F) ∧ tailRank F = (Module.finrank ℂ (RowDual F) : ℕ∞) ∧
        (∀ p : Q, FiniteDimensional ℂ (PrimeSpace F p.val)) ∧
        ∃ I : IntrinsicData F, (∀ J : IntrinsicData F, J = I) ∧
          letI := I.toGermAlgebra.toCommRing
          letI := I.toGermAlgebra.toAlgebra
          let G := regularTailMap F I Q
          IsMultiplicative G ∧
          (∀ p (hp : IsRegularPrime F p) ν (hν : 0 < ν),
            G (p ^ ν) = regularLabel F p hp ν hν) ∧
          (∀ S : Finset ℕ, IsPrimeSet S → Q ⊆ S →
            Submodule.span ℂ {w | ∃ v : ℕ, 0 < v ∧ Avoids v S ∧ G v = w} = ⊤) ∧
          (∀ (s v : ℕ) (hs : 0 < s), SupportedOnPrimes s Q → 0 < v → Avoids v Q →
            F (s * v) = G v (row F ⟨s, hs⟩)) ∧
          (minimumDimension F = tailRank F ↔ Q = ∅) ∧
          (Q = ∅ →
            IsRepresentation F G (LinearMap.applyₗ (R := ℂ) (row F 1)) ∧
            ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
              (V : ℕ → A) (L : A →ₗ[ℂ] ℂ), IsRepresentation F V L →
              (Module.finrank ℂ A : ℕ∞) = minimumDimension F →
              ∃ e : A ≃ₐ[ℂ] RowDual F,
                (∀ n : ℕ, 0 < n → e (V n) = G n) ∧ ∀ x : A, e x (row F 1) = L x) ∧
          ∃ T : TailTable F Q, IsTailTable F Q T ∧
            (∀ U : TailTable F Q, IsTailTable F Q U → U = T) ∧
            ∃ k : ℕ, (k : ℕ∞) = minimumDimension F ∧ coprimeRank F ≤ (k : ℕ∞) ∧
              (k : ℕ∞) ≤ tailRank F * (↑(∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p)) : ℕ∞) ∧
              IsLeast {m : ℕ | ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
                (_ : FiniteDimensional ℂ A),
                Nonempty (FitSystem F I Q T A) ∧ Module.finrank ℂ A = m} k ∧
              ∀ (β : Module.Basis (Fin (Module.finrank ℂ (RowDual F))) ℂ (RowDual F))
                (ε : ∀ p : Q, Module.Basis (Fin (Module.finrank ℂ (PrimeSpace F p.val))) ℂ
                  (PrimeSpace F p.val)),
                IsLeast {m : ℕ | ∃ d ∈ Finset.range
                    (Module.finrank ℂ (RowDual F) * ∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p)),
                  m = d + 1 ∧ coprimeRank F ≤ (m : ℕ∞) ∧
                  ∃ s ∈ Finset.range (d + 1), ∃ h : s ≤ d,
                    ∃ z : FitVariable d s (Module.finrank ℂ (RowDual F)) Q
                        (fun p => Module.finrank ℂ (PrimeSpace F p.val)) → ℂ,
                      ∀ r, MvPolynomial.aeval z (fitEquation I T h β ε r) = 0} k) ∧
    (coprimeRank F = 1 →
      ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ p ∣ n → F n = 0) ∧
        minimumDimension F = 1 + (S.card : ℕ∞))

end ArithmeticShiftLaws.RankCriterionSpec
