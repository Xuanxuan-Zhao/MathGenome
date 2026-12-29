import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Specs.FourVolumes.AN01.C05_04
open _root_.SingleVariableAnalysis.Riemann Set Filter Topology

def accumulationOneSided : Prop :=
  ∀ (f : ℝ → ℝ) {a b c L R : ℝ}, RealIntegrable f a b → c ∈ Ioo a b →
    Tendsto f (𝓝[<] c) (𝓝 L) → Tendsto f (𝓝[>] c) (𝓝 R) →
    ∀ F : ℝ → ℝ, (∀ x ∈ Icc a b, ∃ h : RealIntegrable f a x, F x = realIntegral f h) →
      HasDerivWithinAt F L (Iic c) c ∧ HasDerivWithinAt F R (Ici c) c ∧
      (DifferentiableAt ℝ F c ↔ L = R) ∧ (L = R → HasDerivAt F L c)

end Specs.FourVolumes.AN01.C05_04
