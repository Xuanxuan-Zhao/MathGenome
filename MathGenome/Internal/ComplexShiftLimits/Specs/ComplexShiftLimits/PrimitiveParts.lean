import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApLastLayer

open scoped BigOperators
open DirichletCharacter

namespace ComplexShiftLimits.PrimitivePartsSpec

abbrev UnitsReduction := OrdinaryV89.ApConductorSpec.UnitsReduction
abbrev ConductorFromLocalExponents := OrdinaryV89.ApConductorSpec.ConductorFromLocalExponents
abbrev PrimitiveInducing := OrdinaryV89.ApConductorSpec.PrimitiveInducing
abbrev LevelOne := OrdinaryV89.ApConductorSpec.LevelOne
abbrev PrimitivePairsOfAgreement := OrdinaryV89.ApConductorSpec.PrimitivePairsOfAgreement
abbrev PrimitiveIffLastLayer := OrdinaryV89.ApLastLayerSpec.primitiveIffLastLayerStatement

/-- The character in the CRT decomposition, evaluated in the group of complex units. -/
def PrimePowerFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∃! ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p),
      ∀ x : (ZMod q)ˣ, χ.toUnitHom x =
        ∏ p : q.primeFactors, (ψ p).toUnitHom (ZMod.unitsMap (Nat.ordProj_dvd q p) x)

def PrimitiveLocalFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)),
    (∀ x : (ZMod q)ˣ, χ.toUnitHom x =
      ∏ p : q.primeFactors, (ψ p).toUnitHom (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) →
    χ.IsPrimitive → ∀ p, (ψ p).IsPrimitive

def LeastExponentZero : Prop :=
  ∀ {p e : ℕ}, p.Prime → ∀ (χ : DirichletCharacter ℂ (p ^ e)) (b : ℕ),
    IsLeast {a : ℕ | a ≤ e ∧ χ.FactorsThrough (p ^ a)} b → (b = 0 ↔ χ = 1)

noncomputable def primitiveModel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ResidueSpec.ModelCharacter :=
  ⟨⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩, χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive⟩

abbrev PrimitiveModelType := type_of% @primitiveModel

/-- Complete a character at its given level by giving primes of that level value one. -/
noncomputable def completeCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) : ShiftSpec.Phase :=
  ShiftSpec.ofPrimeValues fun p =>
    if h : p.Prime ∧ ¬ p ∣ q then
      ⟨χ (p : ZMod q), (mem_sphere_zero_iff_norm).2 (by
        have hu := ZMod.isUnit_prime_of_not_dvd h.1 h.2
        rw [← hu.unit_spec]
        exact χ.unit_norm_eq_one hu.unit)⟩
    else 1

abbrev CompleteCharacterType := type_of% @completeCharacter

def CompleteCharacterPrime : Prop :=
  ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ}, p.Prime →
    (¬ p ∣ q → (completeCharacter χ p : ℂ) = χ (p : ZMod q)) ∧
    (p ∣ q → completeCharacter χ p = 1)

def CompleteModelCharacter : Prop :=
  ∀ χ : ResidueSpec.ModelCharacter, completeCharacter χ.character = ResidueSpec.characterStar χ

def PrimitiveExtensionAgreement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {p : ℕ},
    p.Prime → ¬ p ∣ q →
    completeCharacter χ p = ResidueSpec.characterStar (primitiveModel χ) p

/-- A finite signed product on a common level descends to a primitive character.
The completed phases agree at every prime outside that level. -/
def PrimitiveProduct : Prop :=
  ∀ {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]
    (d : ι → ℕ) (hd : ∀ i, d i ∣ q) (χ : ∀ i, DirichletCharacter ℂ (d i)) (m : ι → ℤ),
    ∃ ξ : ResidueSpec.ModelCharacter, ∃ h : (ξ.level : ℕ) ∣ q,
      (∀ x : (ZMod q)ˣ, ξ.character.toUnitHom (ZMod.unitsMap h x) =
        ∏ i, (χ i).toUnitHom (ZMod.unitsMap (hd i) x) ^ m i) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ q →
        ResidueSpec.characterStar ξ p = ∏ i, completeCharacter (χ i) p ^ m i)

def LastKernelCard : Prop :=
  ∀ {p e : ℕ}, p.Prime → 2 ≤ e →
    ∀ h : p ^ (e - 1) ∣ p ^ e, Nat.card (ZMod.unitsMap h).ker = p

def PrimitiveInjectiveOnLastKernel : Prop :=
  ∀ {p e : ℕ}, p.Prime → 2 ≤ e →
    ∀ (χ : DirichletCharacter ℂ (p ^ e)), χ.IsPrimitive →
      ∀ h : p ^ (e - 1) ∣ p ^ e,
        Function.Injective (fun u : (ZMod.unitsMap h).ker => χ.toUnitHom u.val)

end ComplexShiftLimits.PrimitivePartsSpec
