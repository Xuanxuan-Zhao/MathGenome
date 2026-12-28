import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ZeroFreeFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_05

open MeasureTheory
namespace Specs.FourVolumeAnalysis.AN04.D01_08
open _root_.FourVolumeAnalysis.AN04
open HardySpec HardyFactorsSpec BlaschkeZerosSpec

def canonicalFactorization : Prop :=
  ∀ f ∈ Hp 2, f ≠ 0 →
    ∃ (σ : Measure _root_.Circle) (c : ℂ),
      let i := fun z : Disk => B f z * singular σ z
      let o := fun z : Disk => outerOf f z
      SingularMeasure σ ∧ ‖c‖ = 1 ∧
      (∀ z : Disk, f z = c * B f z * singular σ z * outerOf f z) ∧
      (∃ a : ℝ, 0 < a ∧ singular σ 0 = (a : ℂ)) ∧
      (∃ a : ℝ, 0 < a ∧ outerOf f 0 = (a : ℂ)) ∧
      i ∈ HInf ∧
      (∀ᵐ t ∂dm, NTLimit i t (HardySpec.star i t) ∧ ‖HardySpec.star i t‖ = 1) ∧
      o ∈ Hp 2 ∧ ZeroFreeFactorsSpec.Cyclic o ∧
      ∀ (τ : Measure _root_.Circle) (d : ℂ), SingularMeasure τ → ‖d‖ = 1 →
        (∀ z : Disk, f z = d * B f z * singular τ z * outerOf f z) →
        σ = τ ∧ c = d

end Specs.FourVolumeAnalysis.AN04.D01_08
