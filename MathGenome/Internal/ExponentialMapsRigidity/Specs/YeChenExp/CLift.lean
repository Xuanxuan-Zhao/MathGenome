import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftLocal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Area

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
open scoped Classical

namespace Specs.YeChenExp.CLift

open Base (planeArea Jac)
open CLiftDef (CLiftData endpoint)

universe u

/-- The label recovers the input, and a smooth ambient map gives the Jacobian
at each point of that label in the chart neighborhood. -/
def lift_local_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L),
    (∀ x y : d.A, d.label x = d.label y → endpoint d x = endpoint d y → x = y) ∧
    ∀ x : d.A, ∃ (W : Set ℂ) (F : ℂ → ℂ),
      IsOpen W ∧ (x : ℂ) ∈ W ∧ ContDiffOn ℝ ∞ F W ∧
      ∀ y : d.A, (y : ℂ) ∈ W → d.label y = d.label x →
        endpoint d y = F y ∧
          Jac F y = M * ‖deriv (d.chart y).J (M : ℂ) / deriv (d.chart y).J 1‖ ^ 2

/-- The endpoint and derivative weight are extended by zero off the input set.
All measurability assertions are for completed planar area. -/
def lift_area_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (B : Set ℂ),
    (∀ x y : d.A, endpoint d x = endpoint d y → d.label x = d.label y) →
    Set.range (endpoint d) ⊆ B → NullMeasurableSet B planeArea →
    let Ψ := fun x : ℂ => if hx : x ∈ d.A then endpoint d ⟨x, hx⟩ else 0
    let w := fun x : ℂ => if hx : x ∈ d.A then
      ENNReal.ofReal (‖deriv (d.chart ⟨x, hx⟩).J (M : ℂ) /
        deriv (d.chart ⟨x, hx⟩).J 1‖ ^ 2) else 0
    Function.Injective (endpoint d) ∧ AEMeasurable Ψ planeArea ∧
      NullMeasurableSet (Set.range (endpoint d)) planeArea ∧ AEMeasurable w planeArea ∧
      ENNReal.ofReal M * (∫⁻ x in d.A, w x ∂planeArea) ≤ planeArea B

end Specs.YeChenExp.CLift
