import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core

open scoped BigOperators

namespace ArithmeticShiftLaws.RankBoundSpec

open CoreSpec

/-- Factors are functions of the entries of the lists, so repeated entries use the same factors. -/
def rectangleRankIsLeast : Prop :=
  ∀ (F : ℕ → ℂ) {m n : ℕ} (a : Fin m → ℕ+) (b : Fin n → ℕ+),
    IsLeast {k : ℕ | ∃ g h : Fin k → ℕ+ → ℂ, ∀ i j,
      F ((a i : ℕ) * (b j : ℕ)) = ∑ t, g t (a i) * h t (b j)}
      (rectangleMatrix F a b).rank

def pairingRankBound : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {I J : Type*} [Fintype I] [Fintype J] (L : A →ₗ[ℂ] ℂ) (x : I → A) (y : J → A),
    (Matrix.of fun i j => L (x i * y j)).rank ≤ Module.finrank ℂ A

def representationRankBound : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}, IsRepresentation F V L →
    coprimeRank F ≤ (Module.finrank ℂ A : ℕ∞)

def coprimeRankLeMinimumDimension : Prop :=
  ∀ F : ℕ → ℂ, coprimeRank F ≤ minimumDimension F

def tailRankLeCoprimeRank : Prop :=
  ∀ F : ℕ → ℂ, tailRank F ≤ coprimeRank F

def oneLeRestrictedCoprimeRank : Prop :=
  ∀ {F : ℕ → ℂ}, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    ∀ {Q : Finset ℕ}, IsPrimeSet Q → 1 ≤ restrictedCoprimeRank F Q

def oneLeTailRank : Prop :=
  ∀ {F : ℕ → ℂ}, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → 1 ≤ tailRank F

def coprimeRankOfZero : Prop :=
  ∀ {F : ℕ → ℂ}, EqOnPositive F 0 → coprimeRank F = 0

def minimumDimensionOfZero : Prop :=
  ∀ {F : ℕ → ℂ}, EqOnPositive F 0 → minimumDimension F = 1

def restrictedCoprimeRankAttained : Prop :=
  ∀ (F : ℕ → ℂ) (Q : Finset ℕ), restrictedCoprimeRank F Q < ⊤ →
    ∃ (m n : ℕ) (a : Fin m → ℕ+) (b : Fin n → ℕ+),
      Admissible a b ∧ (∀ j, Avoids (b j : ℕ) Q) ∧
      ((rectangleMatrix F a b).rank : ℕ∞) = restrictedCoprimeRank F Q

def restrictedCoprimeRankMinor : Prop :=
  ∀ (F : ℕ → ℂ) (Q : Finset ℕ) (k : ℕ), restrictedCoprimeRank F Q = (k : ℕ∞) →
    ∃ (a b : Fin k → ℕ+), Admissible a b ∧ (∀ j, Avoids (b j : ℕ) Q) ∧
      (rectangleMatrix F a b).det ≠ 0

def tailRankAttained : Prop :=
  ∀ F : ℕ → ℂ, ∃ Q : Finset ℕ, IsPrimeSet Q ∧ restrictedCoprimeRank F Q = tailRank F

def minimumDimensionAttained : Prop :=
  ∀ F : ℕ → ℂ, minimumDimension F < ⊤ →
    ∃ k : ℕ, 0 < k ∧ HasRepresentationOfDimension F k ∧ (k : ℕ∞) = minimumDimension F

end ArithmeticShiftLaws.RankBoundSpec
