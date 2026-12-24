import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Flow
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowData
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace YeChenII.RtCompleteSpec

open Specs.YeChenII.FlowExist

/-- The Laurent expansion at a simple pole, with its residue. -/
def SimpleTimePole (form : ℂ → ℂ) (p r : ℂ) : Prop :=
  r ≠ 0 ∧ ∃ R > 0, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball p R) ∧
    ∀ z ∈ ball p R, z ≠ p → form z = r / (z - p) + h z

/-- The extension uses the same field on an open collar of the compact region. -/
def CompleteExtension (S : Set ℂ) (X : ℂ → ℂ) (F : Field) : Prop :=
  F.domain = univ ∧ ContDiff ℝ ∞ (velocity F) ∧ HasCompactSupport (velocity F) ∧
    (∃ W : Set ℂ, IsOpen W ∧ S ⊆ W ∧ EqOn (velocity F) X W) ∧
    (∀ x : ℂ, (timeInterval F x).carrier = univ) ∧
    ContDiff ℝ ∞ (fun q : ℝ × ℂ => flow F q.1 q.2)

def cutoffFlow_type : Prop :=
  ∀ (S U : Set ℂ) (X : ℂ → ℂ), IsCompact S → IsOpen U → S ⊆ U →
    DifferentiableOn ℂ X U → ∃ F : Field, CompleteExtension S X F

def poleCoordinate_type : Prop :=
  ∀ (U : Set ℂ) (form X : ℂ → ℂ) (p r : ℂ), IsOpen U → p ∈ U →
    SimpleTimePole form p r → X p = 0 →
    (∀ z ∈ U, z ≠ p → form z * X z = 1) →
    ∃ R > 0, ball p R ⊆ U ∧ ∃ ζ : ℂ → ℂ,
      DifferentiableOn ℂ ζ (ball p R) ∧ ζ p = 0 ∧ deriv ζ p ≠ 0 ∧
      (∀ z ∈ ball p R, z ≠ p → ζ z ≠ 0) ∧
      (∀ z ∈ ball p R, deriv ζ z * X z = ζ z / r) ∧
      ∀ z ∈ ball p R, z ≠ p → form z = r * deriv ζ z / ζ z

/-- In the compactifying plane chart, the caps are the boundary circles
of the compact region. The area density is the coefficient of the time
form squared in this chart. -/
def preCapCompact_type : Prop :=
  ∀ (S U poles B : Set ℂ) (form X : ℂ → ℂ) (F : Field),
    IsCompact S → IsOpen U → S ⊆ U → poles ⊆ S → poles.Finite →
    IsCompact B → B ⊆ interior S \ poles →
    DifferentiableOn ℂ form (U \ poles) →
    (∀ z ∈ U \ poles, form z * X z = 1) →
    (∀ p ∈ poles, X p = 0 ∧ ∃ r, 0 ≤ r.re ∧ SimpleTimePole form p r) →
    CompleteExtension S X F →
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S \ poles ∧
      (∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume) < ⊤ ∧
      ∀ x ∈ B, ∀ T ≥ (0 : ℝ),
        (∀ t ∈ Ico 0 T, flow F t x ∉ frontier S) →
        MapsTo (fun t => flow F t x) (Icc 0 T) K

/-- The rectangle is parametrized by t + iv, so the pulled back time
form applied to a tangent h is h. The identity and the continuous
transverse derivative include every finite terminal time in the collar. -/
def rectangleTimeForm_type : Prop :=
  ∀ (F : Field) (U V : Set ℂ) (form X : ℂ → ℂ) (a b T : ℝ) (σ : ℝ → ℂ),
    F.domain = univ → ContDiff ℝ ∞ (velocity F) →
    (∀ x : ℂ, (timeInterval F x).carrier = univ) →
    IsOpen U → V ⊆ U → DifferentiableOn ℂ X U →
    EqOn (velocity F) X U → (∀ z ∈ V, form z * X z = 1) →
    0 ≤ T →
    (∀ v ∈ Ioo a b, HasDerivAt σ (Complex.I * X (σ v)) v) →
    (∀ v ∈ Ioo a b, MapsTo (fun t => flow F t (σ v)) (Icc 0 T) V) →
    let P : ℂ → ℂ := fun w => flow F w.re (σ w.im)
    let R : Set ℂ := {w | w.re ∈ Icc 0 T ∧ w.im ∈ Ioo a b}
    ContinuousOn (fun w => deriv (fun v => flow F w.re (σ v)) w.im) R ∧
    ∀ w ∈ R,
      HasDerivAt (fun t => flow F t (σ w.im)) (X (P w)) w.re ∧
      HasDerivAt (fun v => flow F w.re (σ v)) (Complex.I * X (P w)) w.im ∧
      HasDerivAt P (X (P w)) w ∧
      ∀ h : ℂ, form (P w) * (fderiv ℝ P w) h = h

/-- Agreement of the lifted area measure and the plane chart density,
with the measure restricted to the open disk or unfilled cylinder. -/
def flowCoordinateArea_type : Prop :=
  ∀ (D : RtFlowDataSpec.FlowDomain) (η : ℝ) (E : Set ℂ),
    MeasurableSet E →
    (match D with
     | .disk .. => True
     | .cylinder _ => D.finiteEnds.Nonempty ∧
         ∀ z ∈ D.omegaLift,
           RtFlowDataSpec.flowTimeForm η D.Δ (z + 1) =
             RtFlowDataSpec.flowTimeForm η D.Δ z) →
    RtFlowDataSpec.flowFormArea D η E =
      ∫⁻ z in E ∩ D.omega, ENNReal.ofReal (‖RtFlowDataSpec.flowCoordinateForm D η z‖ ^ 2)
        ∂volume

end YeChenII.RtCompleteSpec
