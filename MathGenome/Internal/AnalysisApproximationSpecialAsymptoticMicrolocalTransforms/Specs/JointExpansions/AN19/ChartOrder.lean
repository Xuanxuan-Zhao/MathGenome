import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit

open TopologicalSpace Filter Topology
namespace JointExpansions.AN19.ChartOrder
open ChartTransport

def Expected.order : Prop :=
  ∀ {n q : ℕ} [NeZero n] {A : SmoothAtlas n} (D : FrameBundle A q) (i : A.Index)
    (f g : A.Base → ℂ) (K : Kernel (patch A i)) (T : BundleKernel D D),
    Weights A i f g → Lifted D i f g K T → BundleSmoothOffDiagonal T →
    (∀ x ∈ tsupport f, ∀ᶠ y in 𝓝 x, g y = 1) →
    ∀ b : Sym n, IsSymbol Set.univ 0 b → IsAmplitudeKernel (KernelLimit.left b) K →
    IsBundlePsi 0 T ∧
    ∀ x ∈ tsupport f, ∀ j k : Fin q, ∃ V : Opens (E n), A.chart i x ∈ V ∧
      HasLocalLeftSymbol V 0 (diagonalKernel T i j k)
        (fun z => if j = k then f ((A.chart i).symm z.1) * b z else 0)

end JointExpansions.AN19.ChartOrder
