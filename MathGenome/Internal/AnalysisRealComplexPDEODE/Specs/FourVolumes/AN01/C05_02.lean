import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Specs.FourVolumes.AN01.C05_02
open _root_.SingleVariableAnalysis.Riemann Set

def fundamentalAccumulation : Prop :=
  ∀ (f : ℝ → ℝ) {a b : ℝ}, RealIntegrable f a b →
    let agrees := fun F : ℝ → ℝ =>
      ∀ x ∈ Icc a b, ∃ h : RealIntegrable f a x, F x = realIntegral f h
    (∃ F, agrees F) ∧
    ∀ F, agrees F →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |F y - F x| ≤ sSup ((fun t => |f t|) '' Icc a b) * |y - x|) ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt f (Icc a b) x → HasDerivAt F (f x) x) ∧
      (a < b → ContinuousWithinAt f (Icc a b) a → HasDerivWithinAt F (f a) (Ici a) a) ∧
      (a < b → ContinuousWithinAt f (Icc a b) b → HasDerivWithinAt F (f b) (Iic b) b)

end Specs.FourVolumes.AN01.C05_02
