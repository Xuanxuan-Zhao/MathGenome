import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Area

noncomputable section

open Set
open scoped ENNReal

namespace Specs.YeChenExp.EscapeHole

open Base (disk UnivalentOn planeArea)
open Exp (f)

def rightOrbitSet_type := ℂ → Set ℂ

def rightOrbitSet : rightOrbitSet_type :=
  fun c => {x | ∀ j : ℕ, 40 < ((f c)^[j] x).re}

def escape_hole_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ x ∈ rightOrbitSet c, ∀ n : ℕ,
    let A : ℝ := 4 * Real.pi
    let q : ℝ := (40 - A)⁻¹
    let y := (f c)^[n] x
    ∃ g : ℂ → ℂ,
      UnivalentOn (disk y A) g ∧ g y = x ∧
      LeftInvOn ((f c)^[n]) g (disk y A) ∧
      let t := ‖deriv g y‖
      0 < t ∧ t ≤ q ^ n ∧
      ∃ θ : ℝ, θ ∈ Icc (-Real.pi) Real.pi ∧
        let B := disk (y + (θ : ℂ) * Complex.I) 1
        B ⊆ disk y (A / 2) ∧
        (∀ z ∈ B, (f c z).re < 0) ∧
        g '' B ⊆ disk x (2 * A * t) \ rightOrbitSet c ∧
        ENNReal.ofReal (Real.pi * (4 / 27 : ℝ)^2 * t^2) ≤ planeArea (g '' B)

end Specs.YeChenExp.EscapeHole
