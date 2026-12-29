import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RapidMollification
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

open JointExpansions.AN19
namespace JointExpansions.AN16.Expected

def exteriorSupport : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {f : E n → ℂ}, RapidMollification.Rapid f →
    ∀ A : ℝ, (∀ w s, A < |s| → R f w s = 0) →
      tsupport f ⊆ {x | ‖x‖ ≤ A}

def convexSupport : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {f : E n → ℂ}, RapidMollification.Rapid f →
    ∀ {K : Set (E n)}, IsSupportSet K →
      (∀ w : Direction n, ∀ s : ℝ, Disjoint {x | dot x w.val = s} K → R f w s = 0) →
      tsupport f ⊆ K

end JointExpansions.AN16.Expected
