import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WeylIntervals
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WeylSequence

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09.D01_05.Spec
open GraphFredholm.Spec
universe u

/-- The kernel of the graph shift represents the eigenspace via first projection.
The weak tests put the sequence in Mathlib's linear inner product slot. -/
def criterion : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    (∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A ∧
      ∀ a : ℝ,
        let large := ∀ ε : ℝ, 0 < ε →
          ¬ FiniteDimensional ℂ (E (Set.Ioo (a - ε) (a + ε))).range
        ((a : ℂ) ∈ essentialSpectrumValue A ↔ large) ∧
        (large ↔ ∃ x : ℕ → A.domain, (∀ n, ‖(x n : H)‖ = 1) ∧
          (∀ y : H, Tendsto (fun n => ⟪y, (x n : H)⟫_ℂ) atTop (nhds 0)) ∧
          Tendsto (fun n => A (x n) - (a : ℂ) • (x n : H)) atTop (nhds 0))) ∧
    essentialSpectrumValue A = operatorSpectrum A \ {z : ℂ |
      (∃ r : ℝ, 0 < r ∧ ∀ w ∈ operatorSpectrum A, dist w z < r → w = z) ∧
      Nontrivial (shiftValue A z).ker ∧ FiniteDimensional ℂ (shiftValue A z).ker}

end FourVolumeAnalysis.AN09.D01_05.Spec
