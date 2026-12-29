import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

namespace JointExpansions.AN19.InverseIdentityError
open BundleCalculus Composition TopologicalSpace

def Expected.subtract : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q} {M : BundleKernel D D},
    Proper 0 M → ∃ E : BundleKernel D D, Proper 0 E ∧
      (∀ i j u v, bundleKernelAction E i j u v = bundleKernelAction M i j u v -
        ∑ a, testPairing (fun x => components D i j u x a) (v a)) ∧
      ∀ i V c, V ≤ patch A i → LocalMatrixSymbol V 0 (diagonalKernel M i) c →
        LocalMatrixSymbol V 0 (diagonalKernel E i) (c - 1)

end JointExpansions.AN19.InverseIdentityError
