import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.MulChar.Lemmas

open scoped BigOperators
open DirichletCharacter

namespace LocalUniformity.CharSpec

universe u

/-- The primitive inducing pair is unique, with positive level given by the conductor. -/
def primitiveInducingStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.conductor ≠ 0 ∧
    (∃! d : ℕ, ∃ (h : d ∣ q) (ψ : DirichletCharacter ℂ d),
      ψ.IsPrimitive ∧ changeLevel h ψ = χ) ∧
    χ.primitiveCharacter.IsPrimitive ∧
    changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ ∧
    (∀ ψ : DirichletCharacter ℂ χ.conductor,
      changeLevel χ.conductor_dvd_level ψ = χ → ψ = χ.primitiveCharacter)

def inductionStatement : Prop :=
  ∀ {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d) (a : ℤ),
    (changeLevel h χ).conductor = χ.conductor ∧
    (IsCoprime a (q : ℤ) → changeLevel h χ (a : ZMod q) = χ (a : ZMod d)) ∧
    (¬ IsCoprime a (q : ℤ) → changeLevel h χ (a : ZMod q) = 0)

def inductionTransStatement : Prop :=
  ∀ {c d q : ℕ} (h : c ∣ d) (k : d ∣ q) (χ : DirichletCharacter ℂ c),
    changeLevel (h.trans k) χ = changeLevel k (changeLevel h χ)

def conjugationStatement : Prop :=
  ∀ {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d) (a : ZMod d),
    (star χ) a = LocalUniformity.conjugate (χ a) ∧
    (star χ).conductor = χ.conductor ∧
    changeLevel h (star χ) = star (changeLevel h χ)

def commonLevelProductStatement : Prop :=
  ∀ {d e q : ℕ} [NeZero q] (h : d ∣ q) (k : e ∣ q)
    (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
    changeLevel h χ * changeLevel k ψ =
      changeLevel (Nat.lcm_dvd h k) (χ.mul ψ) ∧
    (∀ a : ℤ, IsCoprime a (q : ℤ) →
      (changeLevel h χ * changeLevel k ψ) (a : ZMod q) =
        χ (a : ZMod d) * ψ (a : ZMod e)) ∧
    (∀ a : ℤ, ¬ IsCoprime a (q : ℤ) →
      (changeLevel h χ * changeLevel k ψ) (a : ZMod q) = 0)

def levelOneStatement : Prop :=
  ∀ χ : DirichletCharacter ℂ 1, χ.IsPrimitive ∧ ∀ a : ZMod 1, χ a = 1

/-- The factors are uniquely determined by their product on the unit group.
The global conductor is the product of the local conductors. For a primitive
character all its local factors are primitive. -/
def coprimeFactorsStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (m : ι → ℕ), (∀ i, 0 < m i) →
    Pairwise (Function.onFun Nat.Coprime m) →
    ∀ χ : DirichletCharacter ℂ (∏ i, m i),
      ∃! ψ : (i : ι) → DirichletCharacter ℂ (m i),
        (∀ x : (ZMod (∏ i, m i))ˣ, χ (x : ZMod (∏ i, m i)) =
          ∏ i, ψ i (ZMod.unitsMap (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) x)) ∧
        χ.conductor = ∏ i, (ψ i).conductor ∧
        (χ.IsPrimitive → ∀ i, (ψ i).IsPrimitive)

/-- At a prime dividing the level, the local level is the full prime power in that level.
The empty family is allowed at level one. -/
def primePowerFactorsStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∃! ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p),
      (∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
        ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) ∧
      χ.conductor = ∏ p : q.primeFactors, (ψ p).conductor ∧
      (χ.IsPrimitive → ∀ p, (ψ p).IsPrimitive)

def totientStatement : Prop :=
  ∀ (q : ℕ) [NeZero q], Fintype.card (ZMod q)ˣ = q.totient

def vonMangoldtStatement : Prop :=
  (∀ (p k : ℕ), p.Prime → 0 < k →
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ)) ∧
  (∀ n : ℕ, (¬ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = n) →
    ArithmeticFunction.vonMangoldt n = 0)

end LocalUniformity.CharSpec
