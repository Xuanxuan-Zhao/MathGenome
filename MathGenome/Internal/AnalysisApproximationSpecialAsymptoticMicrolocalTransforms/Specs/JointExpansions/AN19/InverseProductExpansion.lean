import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02

namespace JointExpansions.AN19.InverseProductExpansion
open BundleCalculus Composition TopologicalSpace

def Expected.error : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {r : ℝ}
    {K : BundleKernel R D} {L : BundleKernel D R},
    Proper r K → Proper (-r) L →
    ∀ (i : A.Index) (V : Opens (E n)) (a b : MatrixSym n q q), V ≤ patch A i →
    LocalMatrixSymbol V r (diagonalKernel K i) a →
    LocalMatrixSymbol V (-r) (diagonalKernel L i) b →
    ∃ F : BundleKernel D D, Proper 0 F ∧ MicrolocalInverse.Error K L F ∧
      (∃ c : MatrixSym n q q, LocalMatrixSymbol V 0 (diagonalKernel F i) (c - 1) ∧
        ∀ j k, ∀ N : ℕ, 1 ≤ N → IsSymbol V (-(N : ℝ))
          ((fun z => c z j k) - ∑ l, CompactComposition.expansion
            (fun z => a z j l) (fun z => b z l k) N)) ∧
      ∀ (w : PuncturedCotangent A) t (h : w.val.1 ∈ (A.chart t).source),
        BundleRapidAt F w ↔ ∀ j k, KernelRapidAt (diagonalKernel F t j k)
          (A.chart t w.val.1, w.val.2.coord t h)

end JointExpansions.AN19.InverseProductExpansion
