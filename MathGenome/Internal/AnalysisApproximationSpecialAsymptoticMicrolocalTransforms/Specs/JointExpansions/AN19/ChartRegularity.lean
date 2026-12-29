import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData

namespace JointExpansions.AN19.ChartRegularity
open ChartTransport

def Expected.regularity : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} (D : FrameBundle A q) (i : A.Index)
    (f g : A.Base → ℂ) (K : Kernel (patch A i)) (T : BundleKernel D D),
    Weights A i f g → Lifted D i f g K T →
    BundleProperlySupported T ∧ bundleKernelSupport T ⊆ tsupport f ×ˢ tsupport g ∧
    (SmoothOffDiagonal K → BundleSmoothOffDiagonal T) ∧
    (IsSmoothingKernel K → BundleCalculus.Smooth T) ∧
    ∀ p : PuncturedCotangent A, p.val.1 ∉ tsupport f → BundleRapidAt T p

end JointExpansions.AN19.ChartRegularity
