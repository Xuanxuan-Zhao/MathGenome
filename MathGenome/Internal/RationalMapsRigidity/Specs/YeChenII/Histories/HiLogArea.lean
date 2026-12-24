import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.HiLogAreaSpec

open DiskSpec

def existsLogBranch_type : Prop :=
  ∀ (g : ℂ → ℂ) (y : ℂ), UnivalentOn unitDisk g → y ∉ g '' unitDisk →
    ∃ L : ℂ → ℂ, UnivalentOn unitDisk L ∧
      ∀ z ∈ unitDisk, Complex.exp (L z) = g z - y

def logBranchAreaBound_type : Prop :=
  ∀ (g L : ℂ → ℂ) (y : ℂ), UnivalentOn unitDisk g → y ∉ g '' unitDisk →
    HolomorphicOn unitDisk L → (∀ z ∈ unitDisk, Complex.exp (L z) = g z - y) →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      planeArea (L '' disk 0 t) ≤ ENNReal.ofReal (C * (1 + Real.log (1 / (1 - t))))

/-- Nonnegative integral form of the layer identity, together with finiteness. -/
def logBranchEnergy_type : Prop :=
  ∀ (g L : ℂ → ℂ) (y : ℂ), UnivalentOn unitDisk g → y ∉ g '' unitDisk →
    HolomorphicOn unitDisk L → (∀ z ∈ unitDisk, Complex.exp (L z) = g z - y) →
    let energy := ∫⁻ z in unitDisk,
      ENNReal.ofReal (‖deriv L z‖ ^ 2 * Real.sqrt (1 - ‖z‖)) ∂planeArea
    let layers := ∫⁻ t in Ioo (0 : ℝ) 1,
      planeArea (L '' disk 0 t) * ENNReal.ofReal (1 / (2 * Real.sqrt (1 - t)))
    energy = layers ∧ energy < ∞

end YeChenII.HiLogAreaSpec
