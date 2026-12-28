import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmLocal

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09.WeylSequenceSpec
universe u

/-- Theorem 6.5 (ii) iff (iii), with weak convergence tested in H. -/
def criterion : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    (∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A) ∧
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A →
    ∀ a : ℝ,
    (∀ ε : ℝ, 0 < ε →
      ¬ FiniteDimensional ℂ (E (Set.Ioo (a - ε) (a + ε))).range) ↔
    ∃ x : ℕ → A.domain, (∀ n, ‖(x n : H)‖ = 1) ∧
      (∀ y : H, Tendsto (fun n => ⟪y, (x n : H)⟫_ℂ) atTop (nhds 0)) ∧
      Tendsto (fun n => A (x n) - (a : ℂ) • (x n : H)) atTop (nhds 0)

end FourVolumeAnalysis.AN09.WeylSequenceSpec
