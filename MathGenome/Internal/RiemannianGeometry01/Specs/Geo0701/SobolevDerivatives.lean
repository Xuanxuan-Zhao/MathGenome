import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2

/-! Distributional derivative representatives for the Sobolev bootstrap in C05.04. -/
namespace Geo0701.SobolevDerivatives.Spec

open MeasureTheory P201Specs P201Specs.InteriorH2
open P102.U4.DifferenceQuotient
open scoped ENNReal

/-- The distribution identity for a derivative. Local integrability or local square
integrability is specified separately where the identity is used. -/
abbrev RepresentsDerivative {n : ℕ} (Ω : Domain n) (α : MultiIndex n)
    (u v : Space n → ℝ) : Prop :=
  distributionDerivative α (regularDistribution Ω u) = regularDistribution Ω v

def derivative : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n} {m : ℕ} {u : Space n → ℝ},
    LocallyH Ω m u → ∀ α : MultiIndex n, α.card ≤ m →
      ∃ v : Space n → ℝ, LocallyH Ω (m - α.card) v ∧ RepresentsDerivative Ω α u v

def reconstruct : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n} {m : ℕ} {u : Space n → ℝ},
    LocallyMemLp Ω 2 u →
    (∀ α : MultiIndex n, α.card ≤ m →
      ∃ v : Space n → ℝ, LocallyMemLp Ω 2 v ∧ RepresentsDerivative Ω α u v) →
    LocallyH Ω m u

def restrictDerivative : Prop :=
  ∀ {n : ℕ} {V Ω : Domain n}, V ≤ Ω → ∀ {α : MultiIndex n} {u v : Space n → ℝ},
    LocallyIntegrableOn u Ω volume → LocallyIntegrableOn v Ω volume →
    RepresentsDerivative Ω α u v → RepresentsDerivative V α u v

def congrDerivative : Prop :=
  ∀ {n : ℕ} {Ω : Domain n} {α : MultiIndex n} {u u' v v' : Space n → ℝ},
    LocallyIntegrableOn u Ω volume → LocallyIntegrableOn u' Ω volume →
    LocallyIntegrableOn v Ω volume → LocallyIntegrableOn v' Ω volume →
    u =ᵐ[domainMeasure Ω] u' → v =ᵐ[domainMeasure Ω] v' →
    (RepresentsDerivative Ω α u v ↔ RepresentsDerivative Ω α u' v')

def uniqueDerivative : Prop :=
  ∀ {n : ℕ} {Ω : Domain n} {α : MultiIndex n} {u v w : Space n → ℝ},
    LocallyIntegrableOn v Ω volume → LocallyIntegrableOn w Ω volume →
    RepresentsDerivative Ω α u v → RepresentsDerivative Ω α u w →
    v =ᵐ[domainMeasure Ω] w

def composeDerivatives : Prop :=
  ∀ {n : ℕ} {Ω : Domain n} {α β : MultiIndex n} {u v w : Space n → ℝ},
    RepresentsDerivative Ω α u v → RepresentsDerivative Ω β v w →
    RepresentsDerivative Ω (α + β) u w

def raiseOrder : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n} {m : ℕ} {u : Space n → ℝ},
    1 ≤ m → LocallyH Ω m u →
    (∀ α : MultiIndex n, α.card = m - 1 →
      ∃ v : Space n → ℝ, LocallyH Ω 2 v ∧ RepresentsDerivative Ω α u v) →
    LocallyH Ω (m + 1) u

end Geo0701.SobolevDerivatives.Spec
