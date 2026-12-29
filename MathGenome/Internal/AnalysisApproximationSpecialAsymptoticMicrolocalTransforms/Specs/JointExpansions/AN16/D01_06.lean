import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ChordMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_04

noncomputable section
open MeasureTheory Complex JointExpansions.AN19
namespace JointExpansions.AN16.D01_06

def integrand (g : Direction 2 → ℝ → ℂ) (x : E 2) (w : Direction 2) (r : ℝ) : ℂ :=
  exp (I * ↑(dot x w.val * r)) * (↑|r| *
    ∫ p, exp (-I * ↑(p * r)) * g w p ∂offsetVolume)

def Expected.hyperbolic : Prop :=
  KleinChords.Expected.disk ∧ KleinChords.Expected.chords ∧
  ChordMeasure.Expected.extension ∧ ChordMeasure.Expected.reduction ∧
  (∀ f, IsHyperbolicTest f → ∀ x : ↥kleinDisk,
    let K := integrand (kleinData f) x.val
    (∀ w, Integrable (K w)) ∧
    Integrable (Function.uncurry K) ((surfaceMeasure 2).prod volume) ∧
    f (kappa x) = (↑(1 - ‖x.val‖^2 : ℝ) / (2 * (2 * (Real.pi : ℂ))^2)) *
      ∫ w, ∫ r, K w r ∂volume ∂surfaceMeasure 2) ∧
  ∀ f h, IsHyperbolicTest f → IsHyperbolicTest h →
    (∀ w p, |p| < 1 → IH f w p = IH h w p) → f = h

end JointExpansions.AN16.D01_06
