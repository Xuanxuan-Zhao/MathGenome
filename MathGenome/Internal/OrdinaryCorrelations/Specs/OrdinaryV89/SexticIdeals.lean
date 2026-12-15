import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRadial
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount
import Mathlib.Data.Nat.Factors

namespace OrdinaryV89.SexticIdeals

open LocalUniformity.Eisenstein
open scoped ContDiff

noncomputable section

namespace Spec

abbrev idealElementType := NonzeroIdeal → ℂ

def idealElementValue : idealElementType := fun I => embedding (normalizedGenerator I)

abbrev starType := Set (Ideal Integer) → NonzeroIdeal → Prop

def starValue : starType := fun S I => IsGood S I.val ∧ CoeffSpec.Squarefree I

abbrev coefficientExclusionsType := ℕ → Set (Ideal Integer)

/-- The primes above the rational prime divisors of six times the conductor. -/
def coefficientExclusionsValue : coefficientExclusionsType := fun c =>
  {P | P ≠ ⊥ ∧ P.IsPrime ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ 6 * c ∧ (p : Integer) ∈ P}

def coefficientExclusionsValid : Prop :=
  ∀ (c : ℕ), 0 < c → ∀ moduli : Finset (Ideal Integer),
    (∀ M ∈ moduli, M ≠ ⊥) →
    (∀ M ∈ moduli, ∀ P : Ideal Integer, P.IsPrime → M ≤ P →
      ∃ p : ℕ, p.Prime ∧ p ∣ 6 * c ∧ (p : Integer) ∈ P) →
    ValidExclusions moduli (coefficientExclusionsValue c)

def idealElementNorm : Prop :=
  ∀ I : NonzeroIdeal, normSquared (idealElementValue I) = (idealNorm I : ℝ)

def goodSymbolNonunit : Prop :=
  ∀ moduli S I, ValidExclusions moduli S → IsGood S I.val →
    ∀ (j : ℤ) (x : Integer),
      residueSymbolPower 6 I j x = 0 ↔ ¬ IsUnit (Ideal.Quotient.mk I.val x)

def gaussSumFormula : Prop :=
  ∀ (I : NonzeroIdeal) [Fintype (Integer ⧸ I.val)] (j : ℤ)
    (r : (Integer ⧸ I.val) → Integer),
    (∀ x, Ideal.Quotient.mk I.val (r x) = x) →
    normalizedGaussSum I j = (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
      ∑ x : Integer ⧸ I.val, residueSymbolPower 6 I j (r x) *
        phase (embedding (r x) / idealElementValue I)

def coefficientFormula : Prop :=
  ∀ I : NonzeroIdeal, CoeffSpec.aValue I =
    star (angular (idealElementValue I)) * normalizedGaussSum I 2

def sexticPrimeLift : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (6 : Integer) ∉ P.val →
    ∀ x : Integer, x ∉ P.val →
      ∃! u : Integer, u ^ 6 = 1 ∧
        Ideal.Quotient.mk P.val u = (Ideal.Quotient.mk P.val x) ^ ((idealNorm P - 1) / 6) ∧
        localSymbolPower 6 P 1 x = embedding u

abbrev majorantType := (ℝ → ℝ) → SchwartzMap ℂ ℂ → ℝ → Prop

def majorantValue : majorantType := fun Φ f CΦ =>
  0 < CΦ ∧ ContDiffOn ℝ ∞ Φ (Set.Ici 0) ∧
    (∀ s ∈ Set.Ici 0, 0 ≤ Φ s) ∧ (∀ s ∈ Set.Icc 0 1, 1 ≤ Φ s) ∧
    (∀ z, f z = (Φ (normSquared z) : ℂ)) ∧
    Set.Ici 0 ∩ tsupport (RadialSpec.profile (fourier f)) ⊆ Set.Icc 0 CΦ

def majorantExists : Prop :=
  ∃ Φ f CΦ, majorantValue Φ f CΦ

def majorantFourierVanishes : Prop :=
  ∀ Φ f CΦ, majorantValue Φ f CΦ → ∀ w, CΦ < normSquared w → fourier f w = 0

def normalizedGeneratorStatement : Prop := EisSpec.normalizedGeneratorStatement

def normalizedGeneratorPrimaryStatement : Prop := EisSpec.normalizedGeneratorPrimaryStatement

def normalizedGeneratorRamifiedStatement : Prop := EisSpec.normalizedGeneratorRamifiedStatement

def normalizedGeneratorMultiplicativeStatement : Prop := EisSpec.normalizedGeneratorMultiplicativeStatement

def primeFactorizationStatement : Prop := EisSpec.primeFactorizationStatement

def mobiusSumStatement : Prop := EisSpec.mobiusSumStatement

def sexticPrimeOrderStatement : Prop := SymbolsSpec.orderStatement

def sexticGoodPowersStatement : Prop := SymbolsSpec.goodPowersStatement

def residuePhaseOnRepresentativesStatement : Prop := SymbolsSpec.phaseOnRepresentativesStatement

def fixedModulusStatement : Prop := FixedSpec.modulusStatement

def fixedPrimaryRepresentativesStatement : Prop := FixedSpec.representativesStatement

def phaseDualStatement : Prop := LocalUniformity.Eisenstein.Spec.phaseDualStatement

universe u

abbrev sieveBoundType := ∀ {ι : Type u}, (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop

/-- The index includes all moving data. The fixed data are parameters outside this predicate. -/
def sieveBoundValue : sieveBoundType.{u} := fun A B lhs rhs =>
  (∀ i, 1 ≤ A i → 1 ≤ B i → 0 ≤ lhs i ∧ 0 ≤ rhs i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ i, 1 ≤ A i → 1 ≤ B i → lhs i ≤ C * (2 * A i * B i) ^ ε * rhs i

abbrev scaleBoundType := ∀ {ι : Type u}, (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop

/-- The Appendix B bounds after the large sieve use the scale `D ≥ 2`. -/
def scaleBoundValue : scaleBoundType.{u} := fun D lhs rhs =>
  (∀ i, 2 ≤ D i → 0 ≤ lhs i ∧ 0 ≤ rhs i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ i, 2 ≤ D i → lhs i ≤ C * D i ^ ε * rhs i

end Spec

end

end OrdinaryV89.SexticIdeals
