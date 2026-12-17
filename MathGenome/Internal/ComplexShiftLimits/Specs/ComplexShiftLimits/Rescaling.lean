import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RescalePrefix
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalLaws
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits.RescalingSpec

open ShiftSpec EndpointActionSpec ComplexModelSpec PhaseModelSpec PolynomialSpec

noncomputable section

abbrev PositionPath := ℝ × Path ℂ

/-- One draw supplies the position and the whole shifted path. -/
def intervalEmpirical (f : Positive → ℂ) (N : Positive) (L R : ℕ) :
    ProbabilityMeasure PositionPath :=
  if h : L < R then
    ProbabilityMeasure.map (⟨uniformOn (Ioc L R), isProbabilityMeasure_uniformOn
      (Set.finite_Ioc L R) ⟨R, h, le_rfl⟩⟩ : ProbabilityMeasure ℕ)
      (fun n : ℕ => ((n : ℝ) / (N : ℝ), ShiftLimits.ProcessSpec.shiftedRow (extend f) n))
  else (uniformPrefix N).map
      (fun n : ℕ => ((n : ℝ) / (N : ℝ), ShiftLimits.ProcessSpec.shiftedRow (extend f) n))

def prefixPosition (f : Positive → ℂ) (N : Positive) : ProbabilityMeasure PositionPath :=
  (markedEmpiricalLaw (extend f) N).map Prod.snd

/-- Retain the original model's latent draws and use the supplied position law. -/
def modelPhaseWithPosition (q : ProbabilityMeasure ℝ) : PhaseModelData → MarkedLaw Circle
  | .haar => ⟨ResidueSpec.residueHaar.prod ((q : Measure ℝ).prod
      (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure (Path Circle))),
      inferInstance⟩
  | .fixed r χ w t η => liftMarkedPhase r (poweredPhaseMarkedLaw χ w
      (q.map fun u => (u, fixedPhasePath t η u)) ⟨Measure.dirac 1, inferInstance⟩)
  | .moving r χ w d β ρ => liftMarkedPhase r (poweredPhaseMarkedLaw χ w
      ((q.prod (lowerAngleLaw d)).map fun x => (x.1, polynomialPhasePath d β x.1 x.2)) ρ)

def modelWithPosition (q : ProbabilityMeasure ℝ) : ComplexModelData → ProbabilityMeasure PositionPath
  | .zero => q.map fun u => (u, (0 : Path ℂ))
  | .nonzero B a ℓ phase => (radialPhaseMarkedLaw B a ℓ (modelPhaseWithPosition q phase)).map Prod.snd

def uniformInterval (a b : ℝ) (hab : a < b) : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Ioo a b), ⟨by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top]⟩⟩

def positivePrefixStatement : Prop :=
  ∀ (f : Positive → ℂ) (N M : ℕ → Positive) (X : ProcessLaw ℂ) (c : ℝ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X → 0 < c →
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c) →
    ∃ hX : X ∈ ComplexModelLaws,
      IsOrdinaryShiftLimitAlong f M (endpointAction c ⟨X, hX⟩).val

def fixedPrefixStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ) (c : ℝ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X → 0 < c →
    ∃ hX : X ∈ ComplexModelLaws,
      IsOrdinaryShiftLimitAlong f (fun j => (⌊c * (N j : ℝ)⌋₊).toPNat')
        (endpointAction c ⟨X, hX⟩).val

def prefixPositionLimitStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (m : ComplexModelData),
    IsCompletelyMultiplicative f → IsAdmissibleComplexModel m →
    IsOrdinaryShiftLimitAlong f N (complexModelLaw m) →
    Tendsto (fun j => prefixPosition f (N j)) atTop (𝓝 (modelWithPosition unitIntervalUniform m))

def positionDeterminedStatement : Prop :=
  ∀ m m', IsAdmissibleComplexModel m → IsAdmissibleComplexModel m' →
    complexModelLaw m = complexModelLaw m' →
    modelWithPosition unitIntervalUniform m = modelWithPosition unitIntervalUniform m'

def intervalPositionDeterminedStatement : Prop :=
  ∀ m m' (a b : ℝ) (hab : a < b), 0 ≤ a →
    IsAdmissibleComplexModel m → IsAdmissibleComplexModel m' →
    complexModelLaw m = complexModelLaw m' →
    modelWithPosition (uniformInterval a b hab) m = modelWithPosition (uniformInterval a b hab) m'

def intervalLimitStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (L R : ℕ → ℕ) (m : ComplexModelData)
    (a b : ℝ) (hab : a < b),
    IsCompletelyMultiplicative f → IsAdmissibleComplexModel m → 0 ≤ a →
    IsOrdinaryShiftLimitAlong f N (complexModelLaw m) →
    Tendsto (fun j => (L j : ℝ) / (N j : ℝ)) atTop (𝓝 a) →
    Tendsto (fun j => (R j : ℝ) / (N j : ℝ)) atTop (𝓝 b) →
    Tendsto (fun j => intervalEmpirical f (N j) (L j) (R j)) atTop
      (𝓝 (modelWithPosition (uniformInterval a b hab) m))

/-- Add the lower endpoint term to state the weighted measure difference. -/
def intervalFormulaStatement : Prop :=
  ∀ (m : ComplexModelData) (a b : ℝ) (hab : a < b),
    IsAdmissibleComplexModel m → 0 ≤ a →
    ENNReal.ofReal (b - a) •
        ((modelWithPosition (uniformInterval a b hab) m).map Prod.snd : Measure (Path ℂ)) +
      (if a = 0 then 0 else ENNReal.ofReal a •
        (complexModelLaw (rescaleModelData a m) : Measure (Path ℂ))) =
      ENNReal.ofReal b • (complexModelLaw (rescaleModelData b m) : Measure (Path ℂ))

/-- Apply the interval theorem on the original sequence for any finite path limit.
The marginal law is characterized by the weighted endpoint identity. -/
def ordinaryIntervalStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (L R : ℕ → ℕ) (X : ProcessLaw ℂ)
    (a b : ℝ) (hab : a < b),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X → 0 ≤ a →
    Tendsto (fun j => (L j : ℝ) / (N j : ℝ)) atTop (𝓝 a) →
    Tendsto (fun j => (R j : ℝ) / (N j : ℝ)) atTop (𝓝 b) →
    ∃ (hX : X ∈ ComplexModelLaws) (m : ComplexModelData),
      IsAdmissibleComplexModel m ∧ complexModelLaw m = X ∧
      let J := modelWithPosition (uniformInterval a b hab) m
      let Y := J.map Prod.snd
      Tendsto (fun j => intervalEmpirical f (N j) (L j) (R j)) atTop (𝓝 J) ∧
      Tendsto (fun j => (intervalEmpirical f (N j) (L j) (R j)).map Prod.snd) atTop (𝓝 Y) ∧
      ENNReal.ofReal (b - a) • (Y : Measure (Path ℂ)) +
        (if a = 0 then 0 else ENNReal.ofReal a •
          ((endpointAction a ⟨X, hX⟩).val : Measure (Path ℂ))) =
        ENNReal.ofReal b • ((endpointAction b ⟨X, hX⟩).val : Measure (Path ℂ))

/-- Evaluate the whole model at a common position, keeping its other draws. -/
def positionConditionalStatement : Prop :=
  ∀ (q : ProbabilityMeasure ℝ) (m : ComplexModelData),
    ∃ κ : Kernel ℝ (Path ℂ), IsMarkovKernel κ ∧
      (q : Measure ℝ) ⊗ₘ κ = (modelWithPosition q m : Measure PositionPath) ∧
      ∀ x, κ x =
        ((modelWithPosition ⟨Measure.dirac x, inferInstance⟩ m).map Prod.snd : Measure (Path ℂ))

def freePositionIndependentStatement : Prop :=
  ∀ (q : ProbabilityMeasure ℝ) B a ℓ r χ w d ρ,
    let m := ComplexModelData.nonzero B a ℓ (.moving r χ w d 0 ρ)
    modelWithPosition q m = q.prod (complexModelLaw m)

end
end ComplexShiftLimits.RescalingSpec
