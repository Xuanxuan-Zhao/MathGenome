import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkKernel
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ComplexShiftLimits.PairSupportSpec

open NoiseDataSpec
open NoiseSpec (PartSize)
open MarkKernelSpec (angleAtSize)

noncomputable section

/-- Progressions may repeat points. Only their ratio must be nontrivial. -/
def NoProgression (F : Set Circle) (k : ℕ) : Prop :=
  ∀ v u : Circle, u ≠ 1 → ∃ j : ℕ, j ≤ k ∧ v * u ^ j ∉ F

/-- The two angles are sampled independently, conditional on the first size x. -/
def pairPhaseKernel (κ : Kernel PartSize Angle) (s : ℝ) : Kernel ℝ Circle :=
  (((angleAtSize κ).prod ((angleAtSize κ).comap (fun x => s - x)
    (measurable_const.sub measurable_id))).map
    (fun a => Circle.exp ((a.1 : ℝ) + (a.2 : ℝ))))

/-- Average the product of phases over a uniform split of the total size. -/
def pairPhaseLaw (κ : Kernel PartSize Angle) (s : ℝ) : Measure Circle :=
  ((ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).restrict (Ioo 0 s)).bind
    (pairPhaseKernel κ s)

def jumpConstantStatement : Prop :=
  ∀ (F : Set Circle) (k : ℕ) (γ : Circle)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (μ : Measure MarkedPart) (Q : MarkedPartition → ℝ)
    (B : JumpMeasure) (J : ProbabilityMeasure Circle),
    IsClosed F → 2 ≤ k → NoProgression F k →
    IsCompensatedPartitionSum μ 1 κ Q → IsJumpLaw B J →
    (∀ᵐ z ∂(rotatedNoiseLaw γ J κ Q : Measure Circle), z ∈ F) →
    ∃ z : Circle, (J : Measure Circle) = Measure.dirac z

def pairConstantStatement : Prop :=
  ∀ (F : Set Circle) (k : ℕ) (γ : Circle)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (μ : Measure MarkedPart) (Q : MarkedPartition → ℝ)
    (J : ProbabilityMeasure Circle),
    IsClosed F → 2 ≤ k → NoProgression F k →
    IsNoiseIntensity μ → IsNoiseDisintegration μ κ →
    IsCompensatedPartitionSum μ 1 κ Q →
    (∀ᵐ z ∂(rotatedNoiseLaw γ J κ Q : Measure Circle), z ∈ F) →
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 (1 / (k : ℝ))),
      ∃ z : Circle, pairPhaseLaw κ s = Measure.dirac z

end
end ComplexShiftLimits.PairSupportSpec
