import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EvenErasure
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpRealization
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StepApproximation

open MeasureTheory
open scoped ENNReal NNReal

namespace ComplexShiftLimits.QuadraticExampleSpec

open ShiftSpec ResidueSpec RadialSpec EvenErasureSpec ComplexModelSpec ComplexAsMaskSpec
open PhaseModelSpec TopLawSpec NoiseSpec
open ErgodicComponents.Specs (GeneratesInvariant)
open ShiftLimits.ProcessSpec (circleHaar)

noncomputable section

def signRate : ℝ≥0 := ⟨Real.log 2 / 2, by positivity⟩

def signNoise : ProbabilityMeasure Circle :=
  ⟨(3 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1),
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, mul_one]
      rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)⟩⟩

def character : ModelCharacter := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

def weights : RadialLogWeights evenMask := fun _ => 0

def quadratic : TopLawSpec.PhaseModel := .moving 2 1

def phaseParameters (ρ : ProbabilityMeasure Circle) : PhaseModelData :=
  .moving 1 character 1 2 1 ρ

def parameters (ρ : ProbabilityMeasure Circle) : ComplexModelData :=
  .nonzero evenMask weights 0 (phaseParameters ρ)

def law (ρ : ProbabilityMeasure Circle) : ProcessLaw ℂ := complexModelLaw (parameters ρ)

def jointLaw (ρ : ProbabilityMeasure Circle) :
    Measure (Circle × (AbstractMaskSpec.MaskBackground × Path ℂ)) :=
  radialLiftJoint evenMask weights 0 character 1 1 ρ quadratic

def stepTwo {G : Type*} [DivInvMonoid G] (x : Path G) (h : ℤ) : G :=
  x (h + 4) * x h / x (h + 2) ^ (2 : ℕ)

def h₂ (u : ℝ) : ℝ :=
  -(u * Real.logb 2 u + (1 - u) * Real.logb 2 (1 - u))

def noiseStatement : Prop :=
  signNoise = JumpRealizationSpec.compoundPoisson signRate
      ⟨Measure.dirac (-1 : Circle), inferInstance⟩ ∧
    NoiseDataSpec.IsRepresentedNoise signNoise ∧
    fourierMoment fixedNoise 1 = 1 ∧ fourierMoment signNoise 1 = 1 / 2 ∧
    IsAdmissibleComplexModel (parameters fixedNoise) ∧
    IsAdmissibleComplexModel (parameters signNoise)

def phaseDifferenceStatement : Prop :=
  ∀ (u : ℝ) (θ : Fin 2 → ℝ) (h : ℤ),
    stepTwo (PolynomialSpec.polynomialPhasePath 2 1 u θ) h =
      Circle.exp (-4 / u ^ 2)

def realizationStatement : Prop :=
  ∀ ρ ∈ ({fixedNoise, signNoise} : Set (ProbabilityMeasure Circle)),
    ∃ (f : Phase) (N : ℕ → Positive), StrictMono N ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
        (phaseModelMarkedLaw (phaseParameters ρ)) ∧
      let g : Positive → ℂ := fun n => if Odd n.val then (f n.val : ℂ) else 0
      IsCompletelyMultiplicative g ∧
      IsOrdinaryShiftLimitAlong g N (law ρ)

def marginalStatement : Prop :=
  ∀ ρ ∈ ({fixedNoise, signNoise} : Set (ProbabilityMeasure Circle)),
    ∀ h : ℤ, (law ρ : Measure (Path ℂ)).map (fun x => x h) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • (circleHaar : Measure Circle).map (fun z : Circle => (z : ℂ))

def invariantFactorStatement : Prop :=
  ∀ ρ ∈ ({fixedNoise, signNoise} : Set (ProbabilityMeasure Circle)),
    ∃ g : Path ℂ → Circle, Measurable g ∧
      (∀ᵐ x ∂jointLaw ρ, g x.2.2 = x.1 ^ (4 : ℕ)) ∧
      GeneratesInvariant (law ρ : Measure (Path ℂ)) shift g

def invariantStatement : Prop :=
  ∀ ρ ∈ ({fixedNoise, signNoise} : Set (ProbabilityMeasure Circle)),
    ∃ (signal : Path ℂ → Path ℂ) (g : Path ℂ → Circle),
      Measurable signal ∧ Measurable g ∧
      (∀ᵐ x ∂jointLaw ρ, signal x.2.2 =
        complexWord evenMask weights 0 x.2.1.1 x.2.1.2) ∧
      (ρ = fixedNoise → ∀ᵐ x ∂jointLaw ρ, signal x.2.2 = x.2.2) ∧
      (∀ᵐ x ∂jointLaw ρ, (g x.2.2 : ℂ) =
        stepTwo (signal x.2.2) (if signal x.2.2 0 = 0 then 1 else 0) ∧
        g x.2.2 = x.1 ^ (4 : ℕ)) ∧
      GeneratesInvariant (law ρ : Measure (Path ℂ)) shift g

def entropyStatement : Prop :=
  EntropySpec.processEntropy (law fixedNoise) = 0 ∧
    EntropySpec.processEntropy (law signNoise) = ENNReal.ofReal (h₂ (1 / 4) / 2)

end
end ComplexShiftLimits.QuadraticExampleSpec
