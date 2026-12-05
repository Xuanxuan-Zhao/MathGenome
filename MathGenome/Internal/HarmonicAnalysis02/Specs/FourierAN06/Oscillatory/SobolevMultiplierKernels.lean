import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.SobolevSymbolData
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fractional Sobolev estimates for the dyadic multiplier kernels of AN06-D03-12. -/

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.FourierAN06.Oscillatory.SobolevMultiplierKernels

open Specs.AN06.Fourier (Euclidean L2)
open Specs.AN06.Multipliers.Mihlin (IsCutoff inverseKernel gradient finiteKernel)
open SobolevSymbolData (sobolevENormValue symbolSobolevBoundValue)

noncomputable section

/-- A fixed smooth compactly supported factor acts boundedly on every positive
inhomogeneous Sobolev order, on the full domain in the Plancherel space. -/
def smoothMulSobolevType : Prop :=
  ∀ {d : ℕ} {s : ℝ}, 0 < s → ∀ {b : Euclidean d → ℂ},
    ContDiff ℝ ∞ b → HasCompactSupport b →
    ∃ C : ℝ≥0, ∀ a : L2 d, sobolevENormValue s a < ⊤ →
      ∃ hp : MemLp (fun ξ => b ξ * a ξ) 2 volume,
        sobolevENormValue s (hp.toLp _) ≤ C * sobolevENormValue s a

/-- Localized kernel bounds with the full Euclidean gradient and fractional tail. -/
def localizedKernelEstimatesType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {s : ℝ}, (d : ℝ) / 2 < s →
    ∀ {χ : Euclidean d → ℝ}, IsCutoff χ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euclidean d → ℂ}, MemLp m ∞ volume →
      symbolSobolevBoundValue χ m s < ⊤ → ∀ j : ℤ,
        let A := (symbolSobolevBoundValue χ m s).toReal
        let L := inverseKernel χ m j
        let G := gradient L
        let w := fun x : Euclidean d => (1 + ‖x‖) ^ s
        ContDiff ℝ 1 L ∧
        MemLp (fun x => w x • L x) 2 volume ∧
        MemLp (fun x => w x • G x) 2 volume ∧
        lpNorm (fun x => w x • L x) 2 volume +
          lpNorm (fun x => w x • G x) 2 volume ≤ C * A ∧
        Integrable L ∧ Integrable G ∧
        (∫ x, ‖L x‖) + (∫ x, ‖G x‖) ≤ C * A ∧
        ∀ R : ℝ, 1 ≤ R →
          (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤ C * A * R ^ (-(s - (d : ℝ) / 2))

/-- Integral Hörmander bounds for all finite sums and their reflected conjugates. -/
def finiteKernelHormanderType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {s : ℝ}, (d : ℝ) / 2 < s →
    ∀ {χ : Euclidean d → ℝ}, IsCutoff χ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euclidean d → ℂ}, MemLp m ∞ volume →
      symbolSobolevBoundValue χ m s < ⊤ → ∀ J : Finset ℤ,
        let A := (symbolSobolevBoundValue χ m s).toReal
        let K := finiteKernel χ m J
        let Kstar := fun x => star (K (-x))
        Integrable K ∧ Integrable Kstar ∧
        ∀ h : Euclidean d, h ≠ 0 →
          let S := {x : Euclidean d | 2 * ‖h‖ < ‖x‖}
          IntegrableOn (fun x => ‖K (x - h) - K x‖) S ∧
          IntegrableOn (fun x => ‖Kstar (x - h) - Kstar x‖) S ∧
          (∫ x in S, ‖K (x - h) - K x‖) ≤ C * A ∧
          (∫ x in S, ‖Kstar (x - h) - Kstar x‖) ≤ C * A

end

end Specs.FourierAN06.Oscillatory.SobolevMultiplierKernels
