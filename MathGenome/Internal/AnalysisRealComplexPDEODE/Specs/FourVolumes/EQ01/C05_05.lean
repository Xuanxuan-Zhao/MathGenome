import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.LinearPDE.P201Specs.Heat.WeakDirichlet

noncomputable section
namespace FourVolumes.EQ01.C05_05
open ExpandedFA.Evolution.HilbertTripleSpec ExpandedFA.Evolution.HilbertTripleTraceSpec
open P201Specs.Heat.WeakDirichlet P201Specs GradientNorm.Spec
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open MeasureTheory hiding Lp

variable {n : ℕ} (Ω : Domain n) (T : ℝ)
abbrev Path (X : Type) [NormedAddCommGroup X] := timeLpValue X 2 T
abbrev V := GradientSpace ℝ Ω
abbrev Dual := V Ω →L[ℝ] ℝ
abbrev PrimalMap := Path T (H10 ℝ Ω) ≃L[ℝ] Path T (V Ω)
abbrev DualMap := Path T (Hminus1 ℝ Ω) ≃L[ℝ] Path T (Dual Ω)

variable {Ω T} {hT : 0 ≤ T} {f : Path T (Hminus1 ℝ Ω)} {g : Lp ℝ Ω 2}

def Estimates (P : PrimalMap Ω T) (Q : DualMap Ω T) (z : Solution Ω T hT f g) : Prop :=
  (∀ᵐ t ∂timeMeasureValue T, HasDerivAt (fun s => (1/2 : ℝ) * ‖extendCurve z.curve s‖ ^ 2)
    (f t (z.value t) - ‖hGradient (z.value t).val‖ ^ 2) t) ∧
  (∀ t : Set.Icc 0 T, ‖z.curve t‖ ^ 2 +
    (∫ s in 0..t.val, ‖hGradient (z.value s).val‖ ^ 2) ≤
    ‖g‖ ^ 2 + (∫ s in 0..t.val, ‖Q f s‖ ^ 2)) ∧
  ‖z.curve‖ ^ 2 + ‖P z.value‖ ^ 2 ≤ 2 * (‖g‖ ^ 2 + ‖Q f‖ ^ 2)

/-- Full-norm coordinates for the weak equation. Both changes of path coordinates
are onto, including the one for the distributional derivative and forcing. -/
def ForcedHeat : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)), IsBoundedLipschitzOpen Ω →
  ∀ (T : ℝ) (hT : 0 < T),
  ∃ (E : H10 ℝ Ω ≃L[ℝ] V Ω) (P : PrimalMap Ω T) (Q : DualMap Ω T),
    (∀ v, (E v).val = hGradient v.val) ∧
    (∀ u, ∀ᵐ t ∂timeMeasureValue T, P u t = E (u t)) ∧
    (∀ f, ∀ᵐ t ∂timeMeasureValue T, ∀ v, Q f t (E v) = f t v) ∧
    ∀ (f : Path T (Hminus1 ℝ Ω)) (g : Lp ℝ Ω 2),
    ∃ z : Solution Ω T hT.le f g, (∀ w : Solution Ω T hT.le f g, w = z) ∧
      Estimates P Q z ∧
      ∀ (b : Path T (Hminus1 ℝ Ω)) (a : Lp ℝ Ω 2) (w : Solution Ω T hT.le b a),
      ∃ d : Solution Ω T hT.le (f-b) (g-a),
        d.value = z.value - w.value ∧ d.derivative = z.derivative - w.derivative ∧
        d.curve = z.curve - w.curve ∧ Estimates P Q d

end FourVolumes.EQ01.C05_05
