import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseMarginals
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Quotient

open MeasureTheory

namespace ComplexShiftLimits.PhaseUniqueSpec

open ShiftSpec ResidueSpec PhaseModelSpec LocalPairsSpec CosetTestSpec
open ComplexAsMaskSpec FiniteTestNecessitySpec
open ShiftLimits.ProcessSpec (circleHaar)

noncomputable section

/-- The fixed parameters are intrinsic. In the moving branch the noise
law is specified up to a common rotation. -/
def SamePhaseParameters : PhaseModelData → PhaseModelData → Prop
  | .haar, .haar => True
  | .fixed r χ w t η, .fixed r' χ' w' t' η' =>
      r = r' ∧ χ = χ' ∧ w = w' ∧ t = t' ∧ η = η'
  | .moving r χ w d β ρ, .moving r' χ' w' d' β' ρ' =>
      r = r' ∧ χ = χ' ∧ w = w' ∧ d = d' ∧ β = β' ∧
        ∃ v : Circle, ρ' = NoiseSpec.rotateLaw v ρ
  | _, _ => False

def phaseParametersStatement : Prop :=
  ∀ a b : PhaseModelData, IsAdmissiblePhaseModel a → IsAdmissiblePhaseModel b →
    (phaseModelLaw a = phaseModelLaw b ↔ SamePhaseParameters a b)

def localDataStatement : Prop :=
  ∀ (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    (∀ p, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) → χ₁ = χ₂ ∧ w₁ = w₂

def emptyComparisonStatement : Prop :=
  ∀ (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    (∀ p, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    comparisonModulus ∅ k χ₁ χ₂ = 1 ∧
      (∀ x, comparisonRatio ∅ k χ₁ χ₂ w₁ w₂ 0 x = 1) ∧
      comparisonPhases ∅ k χ₁ χ₂ w₁ w₂ = {1}

/-- Rotation of the noise can be absorbed by the uniform constant phase
of a moving model. -/
def movingNoiseRotationStatement : Prop :=
  ∀ r χ w d β (ρ : ProbabilityMeasure Circle) (v : Circle),
    NoiseSpec.stabilizer ρ = {1} →
    phaseModelLaw (.moving r χ w d β (NoiseSpec.rotateLaw v ρ)) =
      phaseModelLaw (.moving r χ w d β ρ)

/-- Use the source realization, with the chosen noise representative and
without erasure. The observation is read back on the circle site by site.
The two measurable maps recover the active coordinates and the entire
phase polynomial, respectively. -/
def phaseRecoveryStatement : Prop :=
  ∀ (a : PhaseModelData), IsAdmissiblePhaseModel a →
    ∀ (r : Positive) χ w s ν, sourceData a = some (χ, w, s, ν) →
    r.val = phaseModelRootOrder a →
    let μ := radialLiftJoint ∅ (fun _ => 0) 0 χ w r ν s
    let obs := fun x : Circle × (AbstractMaskSpec.MaskBackground × Path ℂ) =>
      fun h => LiveKernelSpec.unitPhase (x.2.2 h)
    μ.map obs = (phaseModelLaw a : Measure (Path Circle)) ∧
      (∃ f : Path Circle → ((p : {p // PhaseActive ∅ χ w p}) →
          OrdinaryV89.PrimeIntegers p.val), Measurable f ∧
        ∃ g : Path Circle → Path Circle, Measurable g ∧
          ∀ᵐ x ∂μ, (∀ p : {p // PhaseActive ∅ χ w p}, f (obs x) p = x.2.1.1 p.val) ∧
            g (obs x) = x.2.1.2)

def phaseOneSiteHaarStatement : Prop := PhaseMarginalsSpec.phaseModelOneSiteHaarStatement

def phaseSimultaneousRotationStatement : Prop :=
  PhaseMarginalsSpec.haarPhaseRotationStatement ∧ PhaseMarginalsSpec.movingPhaseRotationStatement

end
end ComplexShiftLimits.PhaseUniqueSpec
