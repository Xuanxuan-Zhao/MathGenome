import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes
import Mathlib.RingTheory.Ideal.Colon
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveSymbols
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticNormCharacter

namespace ShiftLimits.Analytic.Eisenstein.Spec

open LocalUniformity.Eisenstein
open OrdinaryV89
open scoped BigOperators

noncomputable section

def omega_coordinates : Prop := LocalUniformity.Eisenstein.Spec.omegaCoordinatesStatement

def ramified_prime : Prop := EisSpec.ramifiedStatement

def generator : Prop := SexticIdeals.Spec.normalizedGeneratorStatement

def primary_generator_unique : Prop := EisSpec.primaryGeneratorStatement

def generator_primary : Prop := SexticIdeals.Spec.normalizedGeneratorPrimaryStatement

def generator_ramified : Prop := SexticIdeals.Spec.normalizedGeneratorRamifiedStatement

def generator_mul : Prop := SexticIdeals.Spec.normalizedGeneratorMultiplicativeStatement

def generator_norm : Prop := SexticIdeals.Spec.idealElementNorm

def prime_factorization : Prop := SexticIdeals.Spec.primeFactorizationStatement

def ideal_count : Prop := SexticIdealSizes.Spec.idealCount

def ideals_up_to_finite : Prop := ZCountSpec.finiteStatement

def split_primes : Prop := SexticIdealSizes.Spec.splitPrimes

def inert_primes : Prop := SexticIdealSizes.Spec.inertPrimes

def mobius_divisor_sum : Prop := SexticIdeals.Spec.mobiusSumStatement

def divisor_power_bound : Prop := SexticIdealSizes.Spec.divisorPower

def coefficient_exclusions_valid : Prop := SexticIdeals.Spec.coefficientExclusionsValid

def fixed_modulus : Prop := FixedSpec.modulusStatement

def fixed_primary_representatives : Prop := FixedSpec.representativesStatement

def supplementary_characters : Prop := FixedSpec.charactersStatement

def norm_character : Prop := SexticNormCharacterSpec.normCharacterStatement

def fixed_residue_data : Prop := SexticNormCharacterSpec.fixedResidueDataStatement

def sextic_prime_lift : Prop := SexticIdeals.Spec.sexticPrimeLift

def symbol_prime_order : Prop := SymbolsSpec.orderStatement

def symbol_mul_denominator : Prop := SymbolsSpec.multipDenominatorStatement

def symbol_prime_power : Prop := SymbolsSpec.primePowerStatement

def symbol_unit_denominator : Prop := SymbolsSpec.unitDenominatorStatement

def symbol_nonunit : Prop := SexticIdeals.Spec.goodSymbolNonunit

def sextic_good_powers : Prop := SexticIdeals.Spec.sexticGoodPowersStatement

def residue_phase : Prop := SexticIdeals.Spec.residuePhaseOnRepresentativesStatement

def symbol_on_representatives : Prop := SymbolsSpec.symbolOnRepresentativesStatement

def finite_residues : Prop := ∀ I : NonzeroIdeal, Finite (Integer ⧸ I.val)

def gauss_sum : Prop := SexticIdeals.Spec.gaussSumFormula

def cubic_coefficient : Prop := SexticIdeals.Spec.coefficientFormula

def phase_dual : Prop := SexticIdeals.Spec.phaseDualStatement

def normalized_cell_area : Prop := PoissonSpec.areaStatement

def fourier_inversion : Prop := PoissonSpec.inversionStatement

def radial_transform : Prop := RadialSpec.transformStatement

def radial_majorant : Prop := SexticIdeals.Spec.majorantExists

/-- The component symbol has conductor exactly the unweighted product of its five components. -/
def column_decomposition : Prop :=
  ∀ moduli S b, ValidExclusions moduli S → IsGood S b.val →
    SexticSieveDefs.Spec.sixthPowerFreeValue b →
    ∃ a : Fin 5 → NonzeroIdeal,
      (∀ j, CoeffSpec.Squarefree (a j)) ∧
      (∀ i j, i ≠ j → (a i).val ⊔ (a j).val = ⊤) ∧
      (∏ j : Fin 5, (a j).val ^ (j.val + 1)) = b.val ∧
      (∀ x : Integer, sexticSymbol b x =
        ∏ j : Fin 5, residueSymbolPower 6 (a j) (j.val + 1 : ℤ) x) ∧
      SexticSieveSymbols.Spec.HasPrimitiveCharacter (∏ j : Fin 5, (a j).val)
        (sexticSymbol b)

def majorant_compact_fourier_support : Prop :=
  ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    HasCompactSupport (fourier f)

open Classical in
/-- The finite set of integral ideal divisors, with divisibility in reverse inclusion order. -/
def divisors (I : NonzeroIdeal) : Finset NonzeroIdeal :=
  if h : ({J : NonzeroIdeal | I.val ≤ J.val} : Set NonzeroIdeal).Finite then h.toFinset else ∅

/-- The ideal quotient `(I : J)`, which equals `I / J` for a divisor `J` of `I`. -/
def quotient (I J : NonzeroIdeal) : NonzeroIdeal :=
  ⟨I.val.colon (J.val : Set Integer), by
    intro h
    have hle : I.val ≤ I.val.colon (J.val : Set Integer) := Ideal.le_colon
    exact I.property (bot_unique (hle.trans_eq h))⟩

def divisors_membership : Prop :=
  ∀ I J : NonzeroIdeal, J ∈ divisors I ↔ I.val ≤ J.val

def quotient_product : Prop :=
  ∀ I J : NonzeroIdeal, I.val ≤ J.val → (quotient I J).val * J.val = I.val

def mobius_inversion : Prop :=
  ∀ {R : Type} [AddCommGroup R] (f g : NonzeroIdeal → R),
    (∀ I, g I = ∑ J ∈ divisors I, f J) →
    ∀ I, f I = ∑ J ∈ divisors I, idealMobius (quotient I J) • g J

/-- The given integral coordinates are the coefficients in the complex basis `1, ω`. -/
def embedding_coordinates : Prop := LocalUniformity.Eisenstein.Spec.embeddingApplyStatement

def ideal_norm_index : Prop := SexticIdealSizes.Spec.normIndex

def ideal_norm_mul : Prop :=
  ∀ I J K : NonzeroIdeal, K.val = I.val * J.val → idealNorm K = idealNorm I * idealNorm J

open Classical in
/-- The local-power convention applies to all integer exponents, including zero. -/
def character_power : Prop :=
  ∀ moduli S I, ValidExclusions moduli S → IsGood S I.val → ∀ (j : ℤ) (x : Integer),
    residueSymbolPower 6 I j x =
      if IsUnit (Ideal.Quotient.mk I.val x) then sexticSymbol I x ^ j else 0

def sixth_power_free : Prop :=
  ∀ b : NonzeroIdeal, SexticSieveDefs.Spec.sixthPowerFreeValue b ↔
    ∀ P : NonzeroIdeal, P.val.IsPrime → ¬ b.val ≤ P.val ^ 6

/-- One enlarged modulus handles all the supported supplementary twists and all
norm twists whose rational modulus is among the prescribed moduli. -/
def simultaneous_fixed_characters : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      FixedSpec.AdmissibleModulus moduli S M ∧
      Finite (FixedSpec.PrimaryResidues M hm) ∧
      (∀ I, IsGood S I.val → ∃ v : FixedSpec.PrimaryResidues M hm, FixedSpec.Represents I v) ∧
      (∀ w, FixedSpec.Supported S w → ∃ χ : FixedSpec.Character M hm,
        ∀ I (v : FixedSpec.PrimaryResidues M hm), IsGood S I.val → FixedSpec.Represents I v →
          χ (Additive.ofMul v) = sexticSymbol I w) ∧
      (∀ q : ℕ, principal (q : Integer) ∈ moduli → ∀ ψ : DirichletCharacter ℂ q,
        ∃ ξ : FixedSpec.Character M hm,
          ∀ I (v : FixedSpec.PrimaryResidues M hm), FixedSpec.Represents I v →
            ξ (Additive.ofMul v) = ψ (idealNorm I : ZMod q))

end

end ShiftLimits.Analytic.Eisenstein.Spec
