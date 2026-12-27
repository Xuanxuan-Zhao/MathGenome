import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_01
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz

namespace JointAnalysis.AN08.Moduli.Spec
open Filter
universe u v

/-- AN08-C02-06. The sequence may lie outside the constraint set. -/
def unique_asymptotic_center : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X], UniformlyConvexValue 𝕜 X →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ (C : Set X), C.Nonempty → IsClosed C → Convex ℝ C →
    ∀ (a : ℕ → X), Bornology.IsBounded (Set.range a) →
    ∃! y : X, y ∈ C ∧ ∀ z ∈ C,
      limsup (fun j => ‖a j - y‖) atTop ≤ limsup (fun j => ‖a j - z‖) atTop

/-- AN08-C02-06. Nonexpansiveness uses the induced metric on C. -/
def nonexpansive_fixed_point : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X], UniformlyConvexValue 𝕜 X →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ (C : Set X), C.Nonempty → IsClosed C → Convex ℝ C →
    Bornology.IsBounded C → ∀ T : C → C, LipschitzWith 1 T → ∃ y : C, T y = y

end JointAnalysis.AN08.Moduli.Spec
