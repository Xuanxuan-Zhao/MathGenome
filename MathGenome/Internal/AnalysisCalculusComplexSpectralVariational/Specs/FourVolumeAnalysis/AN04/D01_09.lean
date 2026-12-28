import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyPower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFactors

open MeasureTheory
namespace FourVolumeAnalysis.AN04.D01_09Spec
open HardySpec HardyFactorsSpec BlaschkeZerosSpec

def canonical : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    ∃ (σ : Measure _root_.Circle) (c : ℂ),
      let i := fun z : Disk => B f z * singular σ z
      let o := fun z : Disk => outerOf f z
      SingularMeasure σ ∧ ‖c‖ = 1 ∧
      (∀ z : Disk, f z = c * i z * o z) ∧
      (∃ a : ℝ, 0 < a ∧ singular σ 0 = (a : ℂ)) ∧
      (∃ b : ℝ, 0 < b ∧ outerOf f 0 = (b : ℂ)) ∧
      o ∈ Hp p ∧ (∀ z, o z ≠ 0) ∧ i ∈ HInf ∧
      (∀ᵐ t ∂dm, NTLimit i t (HardySpec.star i t) ∧ ‖HardySpec.star i t‖ = 1 ∧
        NTLimit o t (HardySpec.star o t) ∧ ‖HardySpec.star o t‖ = ‖HardySpec.star f t‖) ∧
      ∀ (τ : Measure _root_.Circle) (d : ℂ), SingularMeasure τ → ‖d‖ = 1 →
        (∀ z : Disk, f z = d * (B f z * singular τ z) * o z) → σ = τ ∧ c = d

end FourVolumeAnalysis.AN04.D01_09Spec
