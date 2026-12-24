import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleAverage
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcweak

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.RtRectangleWeakSpec

open RtRectangleDefSpec RtRectangleAverageSpec DiskSpec QcSpec

/-- Centered representative in the interval `[-L/2,L/2)` for a positive period. -/
def centeredRepresentative (L x : ℝ) : ℝ :=
  x - (⌊x / L + 1 / 2⌋ : ℝ) * L

def inverseCoefficient (T : ℂ → ℂ) (w : ℂ) : ℂ :=
  planeDbar T w / planeDz T w

/-- Extend the coefficient on the centered cell by zero above and below the
usable horizontal strip, then extend periodically in both variables. -/
def extendedCoefficient (Y r d M : ℝ) (T : ℂ → ℂ) (w : ℂ) : ℂ :=
  let y := centeredRepresentative M w.im
  if |y| < Y - 9 * r / 4 then
    inverseCoefficient T ⟨centeredRepresentative |d| w.re, y⟩
  else 0

def CoefficientExtension (X Y r d ε M K : ℝ) (T β : ℂ → ℂ) : Prop :=
  β = extendedCoefficient Y r d M T ∧
  (∀ w ∈ trimmedRectangle X Y (2 * r),
    planeDz T w ≠ 0 ∧ ‖inverseCoefficient T w‖ ≤ K * ε / r) ∧
  (∀ w ∈ trimmedRectangle X Y (9 * r / 4),
    w + (d : ℂ) ∈ trimmedRectangle X Y (2 * r) ∧
    inverseCoefficient T (w + (d : ℂ)) = inverseCoefficient T w) ∧
  Measurable β ∧ Function.Periodic β (d : ℂ) ∧
    Function.Periodic β ((M : ℂ) * Complex.I) ∧
  (∀ w, ‖β w‖ ≤ K * ε / r) ∧
  EqOn β (inverseCoefficient T) (trimmedRectangle X Y (5 * r / 2))

def extend_coefficient_type : Prop :=
  ∀ lower upper C M : ℝ, 0 < lower → lower ≤ upper → 0 < C → 2 * upper < M →
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧
      ∀ X Y r d ε c P Θ T,
        RectangleSmallStep lower upper r₀ X Y r d ε P →
        SmoothCoordinate X Y r d ε c C P Θ T →
        CoefficientExtension X Y r d ε M K T (extendedCoefficient Y r d M T)

def straighten_type : Prop :=
  ∀ lower upper C M : ℝ, 0 < lower → lower ≤ upper → 0 < C → 2 * upper < M →
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧
      ∀ X Y r d ε c P Θ T,
        RectangleSmallStep lower upper r₀ X Y r d ε P →
        SmoothCoordinate X Y r d ε c C P Θ T →
        let β := extendedCoefficient Y r d M T
        ∃ H dx dy Ψ : ℂ → ℂ,
          HasW12Derivatives univ H dx dy ∧
          (∀ᵐ w ∂planeArea,
            wirtingerBar (dx w) (dy w) = β w * wirtingerZ (dx w) (dy w)) ∧
          (∀ᵐ w ∂planeArea, H (w + (d : ℂ)) = H w + (d : ℂ)) ∧
          MapsTo Θ (trimmedRectangle X Y (3 * r)) (trimmedRectangle X Y (5 * r / 2)) ∧
          HolomorphicOn (trimmedRectangle X Y (3 * r)) Ψ ∧
          Ψ =ᵐ[planeArea.restrict (trimmedRectangle X Y (3 * r))] H ∘ Θ ∧
          eLpNorm (fun z => Ψ z - z) 2
            (planeArea.restrict (trimmedRectangle X Y (3 * r))) ≤ ENNReal.ofReal (K * ε / r) ∧
          MapsTo P (trimmedRectangle X Y (5 * r)) (trimmedRectangle X Y (4 * r)) ∧
          (∀ z ∈ trimmedRectangle X Y (5 * r), Ψ (P z) = Ψ z + (d : ℂ))

end YeChenII.RtRectangleWeakSpec
