import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCommonCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CPacking

open Base Geometry

/-- The curvature −1 hyperbolic area of a centered Euclidean disk. -/
def hyperbolicArea_centeredDisk_type : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    (∫⁻ z in disk 0 r, hyperbolicAreaDensity unitDisk z ∂planeArea) =
      ENNReal.ofReal (4 * Real.pi * r ^ 2 / (1 - r ^ 2))

/-- Packing in a common disk coordinate, with distinct lags counted even when
their centers coincide. The constants precede the family and the depth. -/
def commonDomain_packing_type : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ M : ℝ, 1 ≤ M →
        ∃ C : ℝ, 0 < C ∧
          ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi lo' hi' : ℕ)
            (η θ C₀ : ℝ) (V : Set ℂ) (S : Finset ℕ) (ψ φ : ℂ → ℂ),
            0 < η → CEnergyDef.ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
            lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi →
            (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
            S ⊆ Finset.Icc lo' hi' →
            IsOpen V → IsSimplyConnected V → V ≠ univ →
            D12Complex.BiholomorphicPair unitDisk V ψ φ →
            0 < θ → θ ≤ 1 → Real.exp 1 ≤ C₀ →
            (∀ t ∈ S,
              0 ∈ CPuzzleDef.lagPiece c Γ x q m t ∧
              CPuzzleDef.lagPoint c x q t ∈ V ∧
              a * θ * conformalRadius V (CPuzzleDef.lagPoint c x q t) ≤
                CHeightDef.lagRadius c Γ x q m t ∧
              CHeightDef.lagRadius c Γ x q m t ≤
                conformalRadius V (CPuzzleDef.lagPoint c x q t)) →
            (∀ t ∈ S, ‖φ (CPuzzleDef.lagPoint c x q t)‖ ≤ 1 - b * θ) →
            (S.card : ℝ) ≤ C * θ⁻¹ ^ 3 * Real.log (C₀ / θ)

end Specs.YeChenExp.CPacking
