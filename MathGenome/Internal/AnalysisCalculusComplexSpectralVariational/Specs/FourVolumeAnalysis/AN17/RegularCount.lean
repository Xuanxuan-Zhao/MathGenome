import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeData
import Mathlib.Basic.Real.Sign

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Forms
open scoped ContDiff

def regularCount : Prop :=
  ∀ {n : ℕ} (G : E n → E n) (U V : Set (E n)) (z : E n),
    IsOpen U → Bornology.IsBounded U → IsOpen V → closure U ⊆ V →
    ContDiffOn ℝ ∞ G V → z ∉ G '' frontier U →
    (∀ x ∈ U, G x = z → Function.Bijective (fderiv ℝ G x)) →
    ∃ h : {x ∈ U | G x = z}.Finite,
      ∃ W : Set (E n), IsOpen W ∧ z ∈ W ∧
        ∀ form : fieldValue n n, smoothValue form → HasCompactSupport form → tsupport form ⊆ W →
          integralValue Set.univ form = 1 →
          choiceIntegralValue U G form = ∑ x ∈ h.toFinset, Real.sign (fderiv ℝ G x).det

end Specs.FourVolumeAnalysis.AN17.Brouwer
