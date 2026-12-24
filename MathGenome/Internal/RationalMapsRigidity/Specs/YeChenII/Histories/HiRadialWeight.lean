import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped ENNReal Real

noncomputable section

namespace YeChenII.HiRadialWeightSpec

abbrev radialPoint_type := ℝ → ℝ → ℂ

def radialPoint : radialPoint_type := fun r θ =>
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

abbrev weightedDiskEnergy_type := (ℂ → ℝ) → ℝ≥0∞

def weightedDiskEnergy : weightedDiskEnergy_type := fun H =>
  ∫⁻ z in DiskSpec.unitDisk, ENNReal.ofReal (H z ^ 2 * √(1 - ‖z‖)) ∂DiskSpec.planeArea

abbrev radialWeightProfile_type := (ℂ → ℝ) → ℝ → ℝ

def radialWeightProfile : radialWeightProfile_type := fun H θ =>
  √(∫ r in Ioo (1 / 2 : ℝ) 1, H (radialPoint r θ) ^ 2 * √(1 - r))

def radialWeightBound_type : Prop :=
  ∀ H : ℂ → ℝ, Measurable (DiskSpec.unitDisk.indicator H) →
    (∀ z ∈ DiskSpec.unitDisk, 0 ≤ H z) → weightedDiskEnergy H < ∞ →
    (∀ a : ℝ, IntegrableOn (fun θ => radialWeightProfile H θ ^ 2) (Ioc a (a + 2 * π)) ∧
      (∫ θ in Ioc a (a + 2 * π), radialWeightProfile H θ ^ 2) ≤
        2 * (weightedDiskEnergy H).toReal) ∧
    ∀ᵐ θ : ℝ ∂volume, ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      IntegrableOn (fun r => H (radialPoint r θ)) (Ioo t 1) ∧
      (∫ r in Ioo t 1, H (radialPoint r θ)) ≤
        √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * radialWeightProfile H θ

universe u

def radialWeightBound_countable_type : Prop :=
  ∀ {ι : Type u} [Countable ι] (H : ι → ℂ → ℝ),
    (∀ i, Measurable (DiskSpec.unitDisk.indicator (H i))) →
    (∀ i, ∀ z ∈ DiskSpec.unitDisk, 0 ≤ H i z) →
    (∀ i, weightedDiskEnergy (H i) < ∞) →
    ∀ᵐ θ : ℝ ∂volume, ∀ i, ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      IntegrableOn (fun r => H i (radialPoint r θ)) (Ioo t 1) ∧
      (∫ r in Ioo t 1, H i (radialPoint r θ)) ≤
        √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * radialWeightProfile (H i) θ

end YeChenII.HiRadialWeightSpec
