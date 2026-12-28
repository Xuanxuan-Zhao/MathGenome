import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Splitting
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_01

namespace FourVolumeAnalysis.AN17
open Splitting
universe u

/-- The strict gap is expressed by a lower bound above the boundary maximum,
so it also rules out an unbounded-below restriction to Z. -/
def Expected.finiteDimensionalSaddle : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y], Y.IsTopCompl Z →
    1 ≤ Module.finrank ℝ Y → ∀ (R : ℝ), 0 < R →
    ∀ (J : X → ℝ) (hJ : ContDiff ℝ 1 J),
    let B := boundary Y (D Y R)
    let g := inclusion Y (D Y R)
    let c := minimaxLevel J B g
    (∃ a : ℝ, (⨆ b : B, J (g b)) < a ∧ ∀ z : Z, a ≤ J z) →
    IsGLB (Set.range fun z : Z => J z) (⨅ z : Z, J z) ∧
    (⨅ z : Z, J z) ≤ c ∧ (PalaisSmaleAt J hJ c → IsCriticalValue J hJ c)

end FourVolumeAnalysis.AN17
