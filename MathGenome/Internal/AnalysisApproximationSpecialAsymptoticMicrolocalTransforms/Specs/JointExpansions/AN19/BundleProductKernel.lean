import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

namespace JointExpansions.AN19.BundleProductKernel
open BundleCalculus

def Expected.existsProper : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B},
    Cutoffs A → Proper m K → Proper l L →
    (∃ M, Product K L M) ∧ ∀ M, Product K L M → BundleProperlySupported M

end JointExpansions.AN19.BundleProductKernel
