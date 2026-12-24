import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtThinSolve

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace YeChenII.ThinTorusSpec

open ThinSpectrumSpec (Torus TorusL2 haar)
open ThinSolveSpec (mean lift)
open QcSpec (HasW12Derivatives wirtingerBar wirtingerZ)
open DiskSpec (planeArea)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Solve the torus equation for a coefficient with essential bound `κ`. -/
def fixedPoint_type : Prop :=
  ∀ (S : TorusL2 →ₗᵢ[ℂ] TorusL2) (b : Torus → ℂ) (κ : ℝ≥0),
    AEStronglyMeasurable b haar → (∀ᵐ t ∂haar, ‖b t‖ ≤ κ) →
    κ ≤ 1 / 2 →
    ∃ w : TorusL2, ‖w‖ ≤ 2 * (κ : ℝ) ∧
      (∀ᵐ t ∂haar, w t = b t * (1 + S w t))

/-- The weak plane solution, with the ordinary area norm uniform as the signed
horizontal period tends to zero. Bounding the error on every centered closed
ball in particular gives the bound on every fixed bounded rectangle. -/
def solve_type : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ≥0 → ℝ≥0,
    ∀ d : ℝ, d ≠ 0 → |d| ≤ M →
    ∀ (β : ℂ → ℂ) (κ : ℝ≥0), Measurable β →
      Function.Periodic β (d : ℂ) → Function.Periodic β ((M : ℂ) * Complex.I) →
      (∀ᵐ z ∂planeArea, ‖β z‖ ≤ κ) → κ ≤ 1 / 2 →
      ∃ (w u : TorusL2) (S : TorusL2 →ₗᵢ[ℂ] TorusL2) (H dx dy : ℂ → ℂ),
        ‖w‖ ≤ 2 * (κ : ℝ) ∧ mean u = 0 ∧
        (∀ z, H z = z + mean w * (star z - z) + lift |d| M u z) ∧
        HasW12Derivatives univ H dx dy ∧
        (∀ᵐ z ∂planeArea, H (z + (d : ℂ)) = H z + (d : ℂ)) ∧
        (∀ᵐ z ∂planeArea,
          wirtingerBar (dx z) (dy z) = lift |d| M w z ∧
          wirtingerBar (dx z) (dy z) = β z * wirtingerZ (dx z) (dy z) ∧
          wirtingerZ (dx z) (dy z) = 1 + lift |d| M (S w) z) ∧
        ∀ R : ℝ≥0,
          eLpNorm (fun z => H z - z) 2
            (planeArea.restrict (Metric.closedBall 0 (R : ℝ))) ≤
            (↑(C R * κ) : ℝ≥0∞)

end YeChenII.ThinTorusSpec
