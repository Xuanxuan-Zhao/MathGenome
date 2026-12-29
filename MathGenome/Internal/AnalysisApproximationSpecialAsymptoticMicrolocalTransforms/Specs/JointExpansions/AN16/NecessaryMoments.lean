import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MomentConditions
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section
open JointExpansions.AN19 MeasureTheory
namespace JointExpansions.AN16.NecessaryMoments.Expected

def polynomial : Prop :=
  ∀ {n : ℕ} (f : SchwartzMap (E n) ℂ) (j : ℕ),
    isHomogeneousPolynomial j (fun u =>
      ∫ x : E n, (dot x u : ℂ) ^ j * f x ∂euclideanVolume n)

def moment : Prop :=
  ∀ {n : ℕ} (f : SchwartzMap (E n) ℂ) (j : ℕ) (v : Direction n),
    (∫ s : ℝ, (s : ℂ) ^ j * R f v s ∂offsetVolume) =
      ∫ x : E n, (dot x v.val : ℂ) ^ j * f x ∂euclideanVolume n

def necessary : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ f : SchwartzMap (E n) ℂ, hyperplaneRangeConditions (R f)

def compact : Prop :=
  ∀ {n : ℕ} (f : E n → ℂ), HasCompactSupport f → uniformCompactHyperplane (R f)

end JointExpansions.AN16.NecessaryMoments.Expected
