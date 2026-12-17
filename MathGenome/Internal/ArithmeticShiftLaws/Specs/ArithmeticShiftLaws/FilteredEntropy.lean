import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilteredSignLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery

open Filter MeasureTheory Set
open scoped ENNReal Topology
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.FilteredEntropySpec

open ResidueSpecs FilteredSignLawSpec AmplitudeProductSpec

noncomputable section

abbrev Source := (profiniteIntValue × ℝ) × Path ℂ

def background (s : Source) (h : ℤ) : profiniteIntValue :=
  translateValue h s.1.1

def observation (J : ℕ → ℂ) (s : Source) (h : ℤ) : ℂ :=
  amplitude J (background s h) * s.2 h

def signAtAmplitude (a : ℂ) : ProbabilityMeasure ℂ :=
  ProbabilityMeasure.map (⟨signMeasure, inferInstance⟩ : ProbabilityMeasure ℂ)
    (fun e => a * e)

def residueKernel (J : ℕ → ℂ) (s : Source) (h : ℤ) : ProbabilityMeasure ℂ :=
  signAtAmplitude (amplitude J (background s h))

def squares (x : Path ℂ) (h : ℤ) : ℂ := x h ^ 2

def law (J : ℕ → ℂ) : ProcessLaw ℂ := signSource.map (observation J)

def fairAmplitudeStatement : Prop :=
  (∀ a : ℂ, (signAtAmplitude a : Measure ℂ) =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-a)) ∧
  (∀ a b : ℂ, signAtAmplitude a = signAtAmplitude b ↔ a ^ 2 = b ^ 2)

def filteredEntropyStatement : Prop :=
  ∀ J : ℕ → ℂ, CoreSpec.IsMultiplicative J → TailCriteriaSpec.PrimeTailCriterion J →
    Tendsto (fun j => (filteredLaw J (cutoff j)).map (fun x => x.2.2)) atTop (𝓝 (law J)) ∧
    (∀ᵐ z ∂haarValue, Summable (fun d : ℕ+ => ‖divisorTerm J z d‖)) ∧
    Stationary (law J) ∧
    RecoveryBridgeSpecs.RealizationProduct (signSource : Measure Source)
      background (observation J) (residueKernel J) ∧
    IsPinskerField (law J) inferInstance
      (observedField (law J : Measure (Path ℂ)) squares univ) ∧
    (∀ᵐ s ∂(signSource : Measure Source), ∀ h,
      squares (observation J s) h = amplitude J (background s h) ^ 2) ∧
    processEntropy (law J) = ENNReal.ofReal (haarValue.real {z | amplitude J z ≠ 0}) ∧
    haarValue.real {z | amplitude J z ≠ 0} = ∏' p : Nat.Primes, localSurvival J p ∧
    0 < ∏' p : Nat.Primes, localSurvival J p

def parityFilter (a : ℂ) (n : ℕ) : ℂ :=
  CoreSpec.pointMass 1 n + a * CoreSpec.pointMass 2 n

def parityExamplesStatement : Prop :=
  ∀ a : ℂ, a = -1 ∨ a = 1 →
    CoreSpec.IsMultiplicative (parityFilter a) ∧ TailCriteriaSpec.PrimeTailCriterion (parityFilter a) ∧
    (∀ z, amplitude (parityFilter a) z = if residueValue 2 z = 0 then 1 + a else 1) ∧
    processEntropy (law (parityFilter a)) = (if a = -1 then (1 / 2 : ℝ≥0∞) else 1) ∧
    ∃ f : Path ℂ → ZMod 2,
      Measurable[MeasurableSpace.comap (fun (x : Path ℂ) (i : {i : ℤ | i < 0}) => x i)
        inferInstance] f ∧
      ∀ᵐ s ∂(signSource : Measure Source), f (observation (parityFilter a) s) = residueValue 2 s.1.1

end
end ArithmeticShiftLaws.FilteredEntropySpec
