import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CircleParseval
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CDirichlet

open Base (planeArea unitDisk)
open CircleParseval (coeff)

/-- The normalized Dirichlet integral, including the infinite-energy case. -/
def dirichletEnergy (F : ℂ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ u in unitDisk, ENNReal.ofReal (‖deriv F u‖ ^ 2) ∂planeArea

/-- The logarithmic kernel based at a point of the disk, with value zero at zero. -/
def dirichletKernel (w u : ℂ) : ℂ := -Complex.log (1 - (star w) * u)

def dirichletEnergy_type := (ℂ → ℂ) → ℝ≥0∞
def dirichletKernel_type := ℂ → ℂ → ℂ

/-- The series is indexed by positive degree via the shift by one. -/
def dirichletEnergy_eq_tsum_type : Prop :=
  ∀ (F : ℂ → ℂ), D12Complex.HolomorphicOn unitDisk F →
    dirichletEnergy F = ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) * ‖coeff F (n + 1)‖ ^ 2)

def dirichletEnergy_sub_kernel_type : Prop :=
  ∀ (F : ℂ → ℂ) (w : ℂ), D12Complex.HolomorphicOn unitDisk F → F 0 = 0 →
    dirichletEnergy F < ⊤ → w ∈ unitDisk →
    dirichletEnergy (fun u => F u - dirichletKernel w u) < ⊤ ∧
    (dirichletEnergy (fun u => F u - dirichletKernel w u)).toReal =
      (dirichletEnergy F).toReal - 2 * (F w).re + (dirichletKernel w w).re

/-- Applies to the truncated domain by taking D to be the truncated disk. -/
def dirichletEnergy_removed_type : Prop :=
  ∀ (D : Set ℂ) (I J : ℂ → ℂ) (w : ℂ),
    D ⊆ unitDisk → D12Complex.BiholomorphicPair unitDisk D I J →
    I 0 = 0 → w ∈ unitDisk → I w ≠ 0 →
    let z := I w
    Real.pi⁻¹ * (∫ u in unitDisk \ D, ‖z‖ ^ 2 / ‖1 - (star z) * u‖ ^ 2 ∂planeArea) =
      Real.log ((1 - ‖z‖ ^ 2) / (1 - ‖w‖ ^ 2)) -
        (dirichletEnergy (dirichletKernel z ∘ I - dirichletKernel w)).toReal

end Specs.YeChenExp.CDirichlet
