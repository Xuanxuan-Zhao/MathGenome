import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueCRT
import Mathlib.Dynamics.Ergodic.Action.OfMinimal

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ComplexShiftLimits.ResidueHaarSpec

open ResidueSpec
open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApResidueLawsSpec (RetainedIntegers retainedHaar)

def digitSamplingStatement : Prop :=
  OrdinaryV89.ApResidueLawsSpec.digitSamplingStatement

def digitLawsStatement : Prop :=
  iIndepFun (fun i : Nat.Primes × ℕ => digit i.1 i.2) residueHaar ∧
    ∀ (p : Nat.Primes) (k : ℕ) (a : ZMod p.val),
      (residueHaar.map (digit p k)) {a} = (p.val : ℝ≥0∞)⁻¹

def coordinateLawsStatement : Prop :=
  OrdinaryV89.ApResidueLawsSpec.coordinateLawsStatement

def haarCharacterizationStatement : Prop :=
  IsProbabilityMeasure residueHaar ∧ residueHaar.IsAddHaarMeasure ∧
    ∀ μ : Measure ProfiniteInt, μ = residueHaar ↔
      ∀ (q : ℕ) [NeZero q] (a : ZMod q),
        μ {z | residue q z = a} = (q : ℝ≥0∞)⁻¹

def coprimeResiduesStatement : Prop :=
  OrdinaryV89.ApResidueLawsSpec.coprimeResiduesStatement

def integerDenseStatement : Prop :=
  Function.Injective diagonal ∧ DenseRange diagonal

def translationInvariantStatement : Prop :=
  ∀ t : ProfiniteInt, MeasurePreserving (fun z : ProfiniteInt => t + z)
    residueHaar residueHaar

def translationOneUniqueStatement : Prop :=
  ∀ μ : Measure ProfiniteInt, IsProbabilityMeasure μ →
    MeasurePreserving (translate 1) μ μ → μ = residueHaar

def translationOneErgodicStatement : Prop :=
  Ergodic (translate 1) residueHaar

def primeCosetLawStatement : Prop :=
  ∀ (p : Nat.Primes) (t : ProfiniteInt),
    residueHaar.map (fun z : ProfiniteInt => t + (p.val : ProfiniteInt) * z) =
      (p.val : ℝ≥0∞) •
        residueHaar.restrict {z | residue p.val z = residue p.val t}

def retainedProjectionStatement : Prop :=
  ∀ S : Set Nat.Primes, MeasurePreserving (fun z : ProfiniteInt => fun p : S => z p.val)
    residueHaar (retainedHaar S)

def retainedTranslationErgodicStatement : Prop :=
  ∀ (S : Set Nat.Primes) (L : ℤ), (∀ p : S, ¬ (p.val.val : ℤ) ∣ L) →
    Ergodic (fun z : RetainedIntegers S => (L : RetainedIntegers S) + z) (retainedHaar S)

def finiteTranslationErgodicStatement : Prop :=
  ∀ (S : Set Nat.Primes) (L : ℤ), (∀ p : S, ¬ (p.val.val : ℤ) ∣ L) →
    ∀ (s : Finset S) (a : s → ℕ),
      let R := fun z : RetainedIntegers S => fun p : s =>
        LocalUniformity.Compatible.residue p.val.val.val (a p) (z p.val)
      let ν := (retainedHaar S).map R
      (∀ r : (p : s) → ZMod (p.val.val.val ^ a p),
        ν {r} = (∏ p : s, (p.val.val.val : ℝ≥0∞) ^ a p)⁻¹) ∧
      Ergodic (fun r : (p : s) → ZMod (p.val.val.val ^ a p) =>
        fun p : s => (L : ZMod (p.val.val.val ^ a p)) + r p) ν

end ComplexShiftLimits.ResidueHaarSpec
