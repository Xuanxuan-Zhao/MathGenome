import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore

open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.UniformMapping
open SobolevCore

/-- Global order-zero bound on physical-space L², agreeing on compact smooth inputs. -/
def Expected.mapping : Prop :=
  ∀ n : ℕ, ∃ (F : Finset (MI n × MI n)) (C : ℝ), 0 ≤ C ∧
    ∀ a : Sym n, UniformSymbol Set.univ 0 a →
      ∃ T : Hilbert n →L[ℂ] Hilbert n,
        ‖T‖ ≤ C * ∑ b ∈ F, symbolSeminorm Set.univ 0 b.1 b.2 a ∧
        ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : Hilbert n),
          (u : E n → ℂ) =ᵐ[volume] φ → (T u : E n → ℂ) =ᵐ[volume] Op a φ

end JointExpansions.AN19.UniformMapping
