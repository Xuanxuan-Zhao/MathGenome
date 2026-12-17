import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace ArithmeticShiftLaws.ResidueLimitsSpec

open ResidueSpecs

noncomputable section

def digitSamplingStatement : Prop :=
  ComplexShiftLimits.ResidueHaarSpec.digitSamplingStatement

def digitLawsStatement : Prop :=
  ComplexShiftLimits.ResidueHaarSpec.digitLawsStatement

def primeCoordinateLawsStatement : Prop :=
  ComplexShiftLimits.ResidueHaarSpec.coordinateLawsStatement

def coprimeCRTStatement : Prop :=
  ComplexShiftLimits.ResidueCRTSpec.coprimeCRTStatement

def coprimeResidueLawsStatement : Prop :=
  ComplexShiftLimits.ResidueHaarSpec.coprimeResiduesStatement

def uniformResiduesStatement : Prop :=
  IsProbabilityMeasure haarValue ∧ haarValue.IsAddHaarMeasure ∧
    ∀ μ : Measure profiniteIntValue, μ = haarValue ↔
      ∀ (q : ℕ) [NeZero q] (a : ZMod q),
        μ {z | residueValue q z = a} = (q : ℝ≥0∞)⁻¹

def valuationTailsStatement : Prop :=
  ∀ (p : Nat.Primes) (h : ℤ) (k : ℕ),
    haarValue {z | (k : WithTop ℤ) ≤ extendedValuationValue p (translateValue h z)} =
      ((p.val : ℝ≥0∞) ^ k)⁻¹ ∧
    haarValue {z | k ≤ valuationValue p (translateValue h z)} =
      ((p.val : ℝ≥0∞) ^ k)⁻¹

def finiteValuationsStatement : Prop :=
  ∀ᵐ z ∂haarValue, ∀ (p : Nat.Primes) (h : ℤ),
    extendedValuationValue p (translateValue h z) ≠ ⊤

def translationInvariantStatement : Prop :=
  ∀ t : profiniteIntValue, MeasurePreserving (fun z => z + t) haarValue haarValue

def translationErgodicStatement : Prop :=
  Ergodic (translateValue 1) haarValue

def residuePositionStatement : Prop :=
  ∀ N : ℕ → ℕ+, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => ((n : profiniteIntValue), (n : ℝ) / (N j : ℕ))))
      atTop (𝓝 residuePositionLawValue)

/-- The full part of the argument supported on primes dividing the modulus. -/
def modulusPart (q : ℕ) (z : profiniteIntValue) : ℕ :=
  ∏ p : q.primeFactors, p.val ^ valuationValue
    (OrdinaryV89.ProfiniteInt.primeIndex p) z

/-- Divide by the modulus-supported part before reducing modulo the modulus. -/
def strippedResidue (q : ℕ) [NeZero q] (z : profiniteIntValue) : ZMod q :=
  let d := modulusPart q z
  letI : NeZero (d * q) :=
    ⟨mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero) (NeZero.ne q)⟩
  (((residueValue (d * q) z).val / d : ℕ) : ZMod q)

/-- Evaluate the character on the stripped unit, with a fixed exceptional value. -/
def residueCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : profiniteIntValue) : Circle :=
  let a := strippedResidue q z
  if hu : IsUnit a then
    ⟨χ a, mem_sphere_zero_iff_norm.mpr (by
      rw [← hu.unit_spec]
      exact χ.unit_norm_eq_one hu.unit)⟩
  else 1

abbrev residueCharacterType := type_of% @residueCharacter

def strippedResidueUnitStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (z : profiniteIntValue),
    (∀ p : q.primeFactors,
      extendedValuationValue (OrdinaryV89.ProfiniteInt.primeIndex p) z ≠ ⊤) →
    IsUnit (strippedResidue q z)

def characterOnPositiveStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {n : ℕ}, 0 < n →
    residueCharacter χ (n : profiniteIntValue) = CharacterPhaseSpec.characterStar χ n

def characterReadingStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : ℕ),
    ∃ (m : ℕ+) (F : ZMod m.val → Circle), ∀ z,
      (∀ p : q.primeFactors,
        ¬ (b : WithTop ℤ) ≤ extendedValuationValue
          (OrdinaryV89.ProfiniteInt.primeIndex p) z) →
      F (residueValue m.val z) = residueCharacter χ z

/-- Adjoin finite lists of readings to an arbitrary joint limit recording actual residues. -/
def adjoinObservationsStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → ℕ+) (a : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × profiniteIntValue))
    {r s : ℕ} (p : Fin r → Nat.Primes) (h : Fin r → ℤ)
    (q : Fin s → ℕ+) (χ : ∀ i, DirichletCharacter ℂ (q i).val) (k : Fin s → ℤ)
    (vdefault : ℕ) (cdefault : Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (a j n, (n : profiniteIntValue)))) atTop (𝓝 μ) →
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map (fun n : ℕ =>
      ((a j n, (n : profiniteIntValue)),
        ((fun i : Fin r =>
          CoreSpec.signedExtension vdefault (fun m => m.factorization (p i).val) ((n : ℤ) + h i)),
         (fun i : Fin s =>
          CoreSpec.signedExtension cdefault (fun m => CharacterPhaseSpec.characterStar (χ i) m)
            ((n : ℤ) + k i))))))
      atTop (𝓝 (μ.map (fun x =>
        (x, ((fun i : Fin r => valuationValue (p i) (translateValue (h i) x.2)),
             (fun i : Fin s => residueCharacter (χ i) (translateValue (k i) x.2)))))))

end
end ArithmeticShiftLaws.ResidueLimitsSpec
