import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.H2Limits

open MeasureTheory
namespace FourVolumeAnalysis.AN04.ZeroFreeFactorsSpec
open HardySpec HardyFactorsSpec

abbrev CyclicType := (Disk → ℂ) → Prop

def Cyclic : CyclicType := fun o =>
  let V := Submodule.span ℂ (Set.range (fun n : ℕ => fun z : Disk => z.val ^ n * o z))
  (V : Set (Disk → ℂ)) ⊆ Hp 2 ∧
    ∀ g ∈ Hp 2, ∀ ε : ℝ, 0 < ε → ∃ p ∈ V, hpNorm 2 (g - p) < ε

def factorization : Prop :=
  ∀ f ∈ Hp 2, (∀ z : Disk, f z ≠ 0) →
    ∃ (μ : Measure _root_.Circle) (c : ℂ),
      let s := fun z : Disk => singular μ z
      let o := fun z : Disk => outerOf f z
      SingularMeasure μ ∧ ‖c‖ = 1 ∧
      (∀ z : Disk, f z = c * s z * o z) ∧
      s ∈ HInf ∧ (∀ᵐ t ∂dm, ‖HardySpec.star s t‖ = 1) ∧
      o ∈ Hp 2 ∧ Cyclic o ∧
      ∀ᵐ t ∂dm, ‖HardySpec.star o t‖ = ‖HardySpec.star f t‖

end FourVolumeAnalysis.AN04.ZeroFreeFactorsSpec
