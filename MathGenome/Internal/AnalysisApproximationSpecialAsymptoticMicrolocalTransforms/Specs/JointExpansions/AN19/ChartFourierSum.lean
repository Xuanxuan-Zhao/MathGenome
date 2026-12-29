import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData

open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.ChartFourierSum

def Expected.realize : Prop :=
  ∀ {n : ℕ} [NeZero n] {U : Opens (E n)} {C : Set (E n)}, IsCompact C → C ⊆ U →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (b : ι → Sym n),
    (∀ r, IsSymbol Set.univ 0 (b r)) → ∀ χ : E n → ℂ, SymbolCutoff χ →
    (∀ x ∈ C, ∀ ξ, ∑ r, b r (x, ξ) = χ ξ) →
    ∃ (K : ι → Kernel U) (S : Kernel U),
      (∀ r, IsAmplitudeKernel (KernelLimit.left (b r)) (K r) ∧ SmoothOffDiagonal (K r)) ∧
      IsSmoothingKernel S ∧
      ∀ φ : KernelTest U, (∀ z : E n × E n, z.1 ∉ C → φ z = 0) →
        ∑ r, K r φ = S φ + ∫ x, φ (x, x) ∂euclideanVolume n

end JointExpansions.AN19.ChartFourierSum
