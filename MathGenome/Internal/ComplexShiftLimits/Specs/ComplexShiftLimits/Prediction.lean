import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskPrediction

open MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.PredictionSpec

noncomputable section

open ShiftSpec (Path Positive)
open ShiftLimits.ProcessSpec (ProcessLaw circleHaar)
open RadialSpec ResidueSpec ComplexModelSpec ComplexAsMaskSpec
open MaskPredictionSpec (Conclusions)
open EntropySpec (processEntropy atomicEntropy)

/-- Multiplication by the model's radius at the translated residue. -/
def scale (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (z : ProfiniteInt) (h : ℤ) (u : Circle) : ℂ :=
  (radialAmplitude B a ℓ (translate h z) : ℂ) * (u : ℂ)

/-- Read the conditional Haar law using the actual residue at site zero. -/
def haarK (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (x : Path (ProfiniteInt × ℂ)) (h : ℤ) : ProbabilityMeasure ℂ :=
  circleHaar.map (scale B a ℓ (x 0).1 h)

/-- Read the conditional root law using the actual residue and polynomial. -/
def rootedK (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : ShiftSpec.Phase) (r : Positive)
    (ρ : ProbabilityMeasure Circle) (x : Path ((ProfiniteInt × Circle) × ℂ))
    (h : ℤ) : ProbabilityMeasure ℂ :=
  (NoiseSpec.liftLaw r (NoiseSpec.rotateLaw
    (localFactorPath χ w (x 0).1.1 h * (x h).1.2) ρ)).map
    (scale B a ℓ (x 0).1.1 h)

/-- The rooted branches retain the source residue and polynomial joint law. -/
def RootedPrediction (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : ShiftSpec.Phase) (r : Positive)
    (ρ : ProbabilityMeasure Circle) (m : TopLawSpec.PhaseModel)
    (ν : ProcessLaw ℂ) : Prop :=
  (∃ μ : ProcessLaw ((ProfiniteInt × Circle) × ℂ),
    (μ : Measure _) =
      (radialLiftJoint B a ℓ χ w r ρ m).map (MaskPredictionSpec.rootedPath ∘ Prod.snd) ∧
    Conclusions μ (rootedK B a ℓ χ w r ρ) ν) ∧
  processEntropy ν = ENNReal.ofReal (radialDensity B) *
    (ENNReal.ofReal (Real.logb 2 (r : ℕ)) + atomicEntropy ρ) ∧
  (processEntropy ν = 0 ↔ r = 1 ∧
    ∃ z : Circle, (ρ : Measure Circle) = Measure.dirac z)

def ZeroPrediction : Prop :=
  let μ : ProcessLaw (Unit × ℂ) :=
    ⟨Measure.dirac (fun _ : ℤ => ((), (0 : ℂ))), inferInstance⟩
  let K : Path (Unit × ℂ) → Path (ProbabilityMeasure ℂ) :=
    fun _ _ => ⟨Measure.dirac 0, inferInstance⟩
  Conclusions μ K (complexModelLaw .zero) ∧ processEntropy (complexModelLaw .zero) = 0

/-- The prediction and entropy conclusions for every admissible complex model. -/
def Prediction : Prop :=
  ∀ m : ComplexModelData, IsAdmissibleComplexModel m →
    match m with
    | .zero => ZeroPrediction
    | .nonzero B a ℓ .haar =>
        let ν := complexModelLaw m
        Conclusions ((radialHaarJointLaw B a ℓ).map MaskPredictionSpec.haarPath)
          (haarK B a ℓ) ν ∧
        0 < radialDensity B ∧ processEntropy ν = ⊤
    | .nonzero B a ℓ (.fixed r χ w t η) =>
        RootedPrediction B a ℓ χ w r fixedNoise (.fixed t η) (complexModelLaw m)
    | .nonzero B a ℓ (.moving r χ w d β ρ) =>
        RootedPrediction B a ℓ χ w r ρ (.moving d β) (complexModelLaw m)

end
end ComplexShiftLimits.PredictionSpec
