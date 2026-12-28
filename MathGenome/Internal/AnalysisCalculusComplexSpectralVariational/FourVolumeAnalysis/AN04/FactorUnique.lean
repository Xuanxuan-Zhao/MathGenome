import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyFactors
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PositiveHarmonic

open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic
namespace FourVolumeAnalysis.AN04.FactorUnique
open HardyFactors

theorem unique (c d : ℂ) (σ τ : Measure Circle) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hσ : SingularMeasure σ) (hτ : SingularMeasure τ)
    (h : ∀ z : ℂ, ‖z‖ < 1 → c * singular σ z = d * singular τ z) :
    σ = τ ∧ c = d := by
  have : IsFiniteMeasure σ := hσ.1
  have : IsFiniteMeasure τ := hτ.1
  have heq : σ = τ := by
    apply poissonExtension_injective
    intro z hz
    have hl := congrArg (fun w : ℂ => Real.log ‖w‖) (h z hz)
    rw [norm_mul, norm_mul, hc, hd, one_mul, one_mul,
      ((singular_properties σ hσ.1).2.2 z hz).2.2,
      ((singular_properties τ hτ.1).2.2 z hz).2.2] at hl
    exact neg_injective hl
  subst τ
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  exact ⟨rfl, mul_right_cancel₀ (((singular_properties σ hσ.1).2.2 0 hz).1) (h 0 hz)⟩

end FourVolumeAnalysis.AN04.FactorUnique
