import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

namespace JointExpansions.AN19.BundleProductSymbols
open BundleCalculus _root_.JointExpansions.AN19.Composition

def Expected.laws : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B},
    ∀ (_C : Cutoffs A), Proper m K → Proper l L → ∀ M, Product K L M →
    BundleProperlySupported M → IsBundlePsi (m+l) M ∧
    (∀ i V a b, V ≤ patch A i → LocalMatrixSymbol V m (diagonalKernel K i) a →
      LocalMatrixSymbol V l (diagonalKernel L i) b →
      Leading V (m+l) (diagonalKernel M i) (fun z => a z * b z)) ∧
    (IsClassicalBundlePsi m K → IsClassicalBundlePsi l L → IsClassicalBundlePsi (m+l) M ∧
      ∀ a b, Principal m K a → Principal l L b → Principal (m+l) M (fun i z => a i z * b i z))

end JointExpansions.AN19.BundleProductSymbols
