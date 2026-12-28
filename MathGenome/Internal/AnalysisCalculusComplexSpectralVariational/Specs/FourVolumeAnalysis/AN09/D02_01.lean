import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Dilation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_05
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Specs.FourVolumeAnalysis.AN09
open _root_.FourVolumeAnalysis.AN09

def defectSpaceDilation : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), ‖T‖ ≤ 1 →
    let D := CFC.sqrt (1 - T.adjoint * T)
    let L := (LinearMap.range D.toLinearMap).topologicalClosure
    let K := WithLp 2 (H × lp (fun _ : ℕ => ↥L) 2)
    D.IsPositive ∧ D ^ 2 = 1 - T.adjoint * T ∧
    ∃ (j : H →ₗᵢ[ℂ] K) (V : K →ₗᵢ[ℂ] K),
      (∀ h, j h = WithLp.toLp 2 (h, 0)) ∧
      (∀ x, (V x).fst = T x.fst ∧ ((V x).snd 0 : H) = D x.fst ∧
        ∀ n : ℕ, (V x).snd (n+1) = x.snd n) ∧
      MinimalIsometricPowerDilationValue T j V

end Specs.FourVolumeAnalysis.AN09
