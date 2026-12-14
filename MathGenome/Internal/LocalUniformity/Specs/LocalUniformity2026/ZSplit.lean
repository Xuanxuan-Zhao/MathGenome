import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZZeta
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace LocalUniformity.Eisenstein.ZSplit

open ZZetaSpec
open scoped BigOperators

noncomputable section

instance lcmThreeNeZero (q : ℕ) [NeZero q] : NeZero (q.lcm 3) :=
  ⟨by simp [NeZero.ne q]⟩

/-- The quadratic character modulo three, with values cast to the complex numbers. -/
def psi : DirichletCharacter ℂ 3 :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

def Above (p : ℕ) (P : PrimeIdeal) : Prop :=
  (p : Integer) ∈ P.val.val

def Deletes (D : Finset ℕ) (S : Finset PrimeIdeal) : Prop :=
  ∀ P : PrimeIdeal, P ∈ S ↔ ∃ p ∈ D, Above p P

def Admissible (q : ℕ) (D : Finset ℕ) : Prop :=
  (∀ p ∈ D, Nat.Prime p) ∧ 2 ∈ D ∧ 3 ∈ D ∧ q.primeFactors ⊆ D

def normWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset PrimeIdeal) (I : NonzeroIdeal) : ℂ :=
  excludedWeight S I * characterSequence χ (idealNorm I)

def rationalFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ) (s : ℂ) : ℂ :=
  1 - characterSequence χ p * (p : ℂ) ^ (-s)

def multiplier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ D, rationalFactor χ p s * rationalFactor (χ.mul psi) p s

def pairedTerm (j : ℕ) : ℝ :=
  ((3 * j + 1 : ℕ) : ℝ)⁻¹ - ((3 * j + 2 : ℕ) : ℝ)⁻¹

namespace Spec

def psiValues : Prop :=
  psi ≠ 1 ∧ ∀ n : ℕ,
    characterSequence psi n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

def localFactors : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ),
    p.Prime → p ≠ 3 → ¬p ∣ q → ∀ s : ℂ, 0 < s.re →
    characterSequence (χ.mul psi) p = characterSequence χ p * characterSequence psi p ∧
    (∏' P : {P : PrimeIdeal // Above p P},
      (1 - characterSequence χ (idealNorm P.val.val) *
        (idealNorm P.val.val : ℂ) ^ (-s))⁻¹) =
      (rationalFactor χ p s * rationalFactor (χ.mul psi) p s)⁻¹

def deletionSets : Prop :=
  ∀ D : Finset ℕ, (∀ p ∈ D, p.Prime) → ∃ S : Finset PrimeIdeal, Deletes D S

def factorization : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (D : Finset ℕ) (S : Finset PrimeIdeal), Admissible q D → Deletes D S →
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun P : PrimeIdeal => (1 - dirichletTerm (normWeight χ S) s P.val)⁻¹)
          (idealSeries (normWeight χ S) s) ∧
        idealSeries (normWeight χ S) s =
          χ.LFunction s * (χ.mul psi).LFunction s * multiplier χ D s

def multiplierRegular : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : Finset ℕ),
    (∀ p ∈ D, p.Prime) → AnalyticOnNhd ℂ (multiplier χ D) (halfPlane 0) ∧
      ∀ s : ℂ, 0 < s.re → multiplier χ D s ≠ 0

def psiAtOne : Prop :=
  Summable pairedTerm ∧ psi.LFunction 1 = ((∑' j, pairedTerm j : ℝ) : ℂ) ∧
    0 < ∑' j, pairedTerm j

def companionAtOne : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (χ = 1 →
      χ.mul psi ≠ 1 ∧
      (χ.mul psi).LFunction 1 =
        psi.LFunction 1 * ∏ p ∈ (q.lcm 3).primeFactors, rationalFactor psi p 1 ∧
      (χ.mul psi).LFunction 1 ≠ 0) ∧
    (χ.mul psi = 1 → χ ≠ 1 ∧ χ.LFunction 1 = psi.LFunction 1 ∧ χ.LFunction 1 ≠ 0)

end Spec
end
end LocalUniformity.Eisenstein.ZSplit
