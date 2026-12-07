import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionOfCycles

namespace SchemeFoundations.PeriodicLengthEuler

open Specs.SchemeFoundations.CartierRestrictionOfCycles (intLength mulMap MulCoker)

universe u v

variable {R : Type u} [CommRing R]
variable {M N P Q U V : Type v}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
variable [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- A complex with two degrees and with the displayed maps repeated periodically. -/
structure Differentials (R : Type u) [CommRing R]
    (M N : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  f : M →ₗ[R] N
  g : N →ₗ[R] M
  fg : f.comp g = 0
  gf : g.comp f = 0

namespace Differentials

variable (A : Differentials R M N)

abbrev cyclesQuotient (f : M →ₗ[R] N) (g : N →ₗ[R] M) :=
  f.ker ⧸ g.range.comap f.ker.subtype

abbrev firstHomology := cyclesQuotient A.f A.g

abbrev secondHomology := cyclesQuotient A.g A.f

def FiniteHomology : Prop :=
  IsFiniteLength R A.firstHomology ∧ IsFiniteLength R A.secondHomology

noncomputable def euler : ℤ :=
  intLength R A.firstHomology - intLength R A.secondHomology

def Commutes (B : Differentials R P Q) (i : M →ₗ[R] P) (j : N →ₗ[R] Q) : Prop :=
  j.comp A.f = B.f.comp i ∧ i.comp A.g = B.g.comp j

def scaleFirst (c : R) : Differentials R M N where
  f := c • A.f
  g := A.g
  fg := by simp [LinearMap.smul_comp, A.fg]
  gf := by simp [LinearMap.comp_smul, A.gf]

def scaleSecond (c : R) : Differentials R M N where
  f := A.f
  g := c • A.g
  fg := by simp [LinearMap.comp_smul, A.fg]
  gf := by simp [LinearMap.smul_comp, A.gf]

/-- The periodic complex coming from complementary powers of one nilpotent endomorphism. -/
def powers (t : Module.End R M) (n j : ℕ) (ht : t ^ n = 0) (hj : j ≤ n) :
    Differentials R M M where
  f := t ^ j
  g := t ^ (n - j)
  fg := by
    change t ^ j * t ^ (n - j) = 0
    rw [← pow_add, Nat.add_sub_of_le hj, ht]
  gf := by
    change t ^ (n - j) * t ^ j = 0
    rw [← pow_add, Nat.sub_add_cancel hj, ht]

end Differentials

open Differentials

def addOfShortExactType : Prop :=
  ∀ {R : Type u} [CommRing R]
    {M N P Q U V : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (A : Differentials R M N) (B : Differentials R P Q) (C : Differentials R U V)
    (i₀ : M →ₗ[R] P) (i₁ : N →ₗ[R] Q) (p₀ : P →ₗ[R] U) (p₁ : Q →ₗ[R] V),
    A.Commutes B i₀ i₁ → B.Commutes C p₀ p₁ →
    Function.Injective i₀ → Function.Injective i₁ →
    Function.Exact i₀ p₀ → Function.Exact i₁ p₁ →
    Function.Surjective p₀ → Function.Surjective p₁ →
    ((A.FiniteHomology ∧ B.FiniteHomology) ∨ (A.FiniteHomology ∧ C.FiniteHomology) ∨
      (B.FiniteHomology ∧ C.FiniteHomology)) →
    A.FiniteHomology ∧ B.FiniteHomology ∧ C.FiniteHomology ∧
      B.euler = A.euler + C.euler

def compareType : Prop :=
  ∀ {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (A : Differentials R M M) (B : Differentials R N N) (i : M →ₗ[R] N),
    A.Commutes B i i → IsFiniteLength R i.ker → IsFiniteLength R (N ⧸ i.range) →
    (A.FiniteHomology ∨ B.FiniteHomology) →
    A.FiniteHomology ∧ B.FiniteHomology ∧ A.euler = B.euler

def ofFiniteLengthType : Prop :=
  ∀ {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (A : Differentials R M M), IsFiniteLength R M → A.FiniteHomology ∧ A.euler = 0

def ofNilpotentPowersType : Prop :=
  ∀ {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (t : Module.End R M) (n j : ℕ) (ht : t ^ n = 0) (hj : j ≤ n),
    (powers t n j ht hj).FiniteHomology → (powers t n j ht hj).euler = 0

def scaleFirstType : Prop :=
  ∀ {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (A : Differentials R M M) (c : R),
    Function.Injective (mulMap M c) → IsFiniteLength R (MulCoker A.f.range c) →
    A.FiniteHomology → (A.scaleFirst c).FiniteHomology ∧
      (A.scaleFirst c).euler = A.euler - intLength R (MulCoker A.f.range c)

def scaleSecondType : Prop :=
  ∀ {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (A : Differentials R M M) (c : R),
    Function.Injective (mulMap M c) → IsFiniteLength R (MulCoker A.g.range c) →
    A.FiniteHomology → (A.scaleSecond c).FiniteHomology ∧
      (A.scaleSecond c).euler = A.euler + intLength R (MulCoker A.g.range c)

end SchemeFoundations.PeriodicLengthEuler
