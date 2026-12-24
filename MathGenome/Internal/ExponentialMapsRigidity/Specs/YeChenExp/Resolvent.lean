import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beurling

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal

namespace Specs.YeChenExp.Resolvent

open Beurling (L2 S)

/-- Essential supremum of the modulus of a bounded coefficient. -/
def coefficientNorm (β : ℂ → ℂ) : ℝ :=
  (eLpNorm β ∞ Base.planeArea).toReal

/-- The resolvent equation in the almost-everywhere representatives of planar L². -/
def Solves (b β : ℂ → ℂ) (u : L2) : Prop :=
  ∀ᵐ z ∂Base.planeArea, u z = b z + β z * S u z

def solve_type : Prop :=
  ∀ (b β : ℂ → ℂ) (k : ℝ),
    ContDiff ℝ ∞ b → HasCompactSupport b →
    ContDiff ℝ ∞ β → HasCompactSupport β →
    coefficientNorm β ≤ k → k < 1 →
    ∃ u : L2, Solves b β u ∧
      (∀ v : L2, Solves b β v → v = u) ∧
      ‖u‖ ≤ (eLpNorm b 2 Base.planeArea).toReal / (1 - k) ∧
      (∀ᵐ z ∂Base.planeArea, z ∉ tsupport b ∪ tsupport β → u z = 0)

def holomorphic_type : Prop :=
  ∀ (β : ℂ → ℂ), ContDiff ℝ ∞ β → HasCompactSupport β →
    ∃ u : ℂ → L2,
      DifferentiableOn ℂ u {t | ‖t‖ * coefficientNorm β < 1} ∧
      ∀ t : ℂ, ‖t‖ * coefficientNorm β < 1 →
        Solves (fun z => t * β z) (fun z => t * β z) (u t) ∧
        (∀ v : L2, Solves (fun z => t * β z) (fun z => t * β z) v → v = u t)

end Specs.YeChenExp.Resolvent
