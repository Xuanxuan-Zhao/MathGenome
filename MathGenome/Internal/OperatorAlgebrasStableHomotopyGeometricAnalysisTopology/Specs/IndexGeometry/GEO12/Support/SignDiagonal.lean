import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignKernel

namespace IndexGeometry.GEO12.SignDiagonal
open JointExpansions.AN19 TopologicalSpace SignKernel Filter Topology

def Spec.leftSymbol : Prop :=
  ∀ K D : ℂ → ℂ, RayData K D →
    ∃ χ : E 1 → ℂ, SymbolCutoff χ ∧
      ∀ U : Opens (E 1), Set.InjOn point U → ∀ Q : Kernel U,
        (∀ φ : KernelTest U, Tendsto (fun s => kernelPairing (regular K s) φ)
          (𝓝[>] 0) (𝓝 (Q φ))) →
        HasLeftSymbol 0 Q (fun z => χ z.2 * SignBlock.principal (z.1 0) (z.2 0))

end IndexGeometry.GEO12.SignDiagonal
