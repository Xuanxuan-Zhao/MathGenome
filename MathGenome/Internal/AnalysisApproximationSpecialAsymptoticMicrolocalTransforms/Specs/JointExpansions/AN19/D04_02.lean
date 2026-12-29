import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LineEquator
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_01

noncomputable section
open MeasureTheory Set JointExpansions.AN16
namespace JointExpansions.AN19.WeightedNormal
open LineEquator LineAdjoint

/-- Dimension k+1. The equator is parametrized isometrically by the
unit sphere in dimension k. The measure in dimension one counts both points. -/
def Expected.visibility : Prop :=
  LineAdjoint.Expected.hilbert ∧ LineEquator.Expected.counting ∧
  ∀ {k : ℕ}, 1 ≤ k → ∀ w : Weight (k+1),
    ∃ (χ : ℝ → ℂ) (K : Kernel (n := k+1) ⊤) (p : Sym (k+1)),
      TimeCut χ ∧
      (∀ u : TestSpace (n := k+1) ⊤, Op (localSymbol w χ) u = normal w u) ∧
      (∀ u v, kernelAction K u v = testPairing (normal w u) v) ∧
      IsClassicalPsi (-1) K ∧ ProperlySupported K ∧
      HasLeftSymbol (-1) K (localSymbol w χ) ∧
      PrincipalHomogeneous univ (-1) (localSymbol w χ) p ∧
      ∀ x (v : Direction (k+1)) (R : ℝ), 0 < R →
        (∀ e : Frame v, p (x,R • v.val) = 2 * (Real.pi : ℂ) / R *
          ∫ η, (↑(‖w.W (x,(e η.val).val)‖ ^ 2) : ℂ) ∂surfaceMeasure k) ∧
        (KernelEllipticAt (-1) K (x,R • v.val) ↔
          ∃ θ : Direction (k+1), dot θ.val v.val = 0 ∧ w.eval x θ ≠ 0)
end JointExpansions.AN19.WeightedNormal
