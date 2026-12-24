import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory

namespace Specs.YeChenExp.CDirectional

open Base (T planeArea unitDisk)
open CChainDef
open CTruncDef

/-- The removed area with the boundary-pole weight, in each direction of small loss. -/
def chainDirectionalArea_bound_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0, ∀ K ∈ Icc 0 (chainEndTime Ω), ∀ ξ : T,
      let α := chainDirectionalLoss U r K ξ
      α ≤ 1 / 2 →
        IntegrableOn (fun u : ℂ => (‖u - (ξ : ℂ)‖ ^ 2)⁻¹)
          (unitDisk \ chainTruncatedDisk U r K) planeArea ∧
        (∫ u in unitDisk \ chainTruncatedDisk U r K,
            (‖u - (ξ : ℂ)‖ ^ 2)⁻¹ ∂planeArea) ≤ Real.pi * Real.log (1 / (1 - α)) ∧
        Real.pi * Real.log (1 / (1 - α)) ≤ (2 * Real.pi * Real.log 2) * α

/-- The least linear coefficient for the logarithmic bound on the specified interval. -/
def directionalLog_linear_sharp_type : Prop :=
  IsLeast {C : ℝ | ∀ α ∈ Icc (0 : ℝ) (1 / 2),
    Real.pi * Real.log (1 / (1 - α)) ≤ C * α} (2 * Real.pi * Real.log 2)

end Specs.YeChenExp.CDirectional
