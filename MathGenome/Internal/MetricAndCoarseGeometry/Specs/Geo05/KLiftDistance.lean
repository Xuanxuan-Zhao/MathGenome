import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves
import Mathlib.Topology.Path

/-! Independent specifications for the lifted distance used in C04.05. -/

open scoped ENNReal
open Set

namespace Specs.Geo05.KLiftDistance

universe u v

def LiftedDistanceType :=
  ∀ {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y],
    (E → Y) → E → E → ℝ≥0∞

/-- Infimum of projected lengths of competitors in the original topology on (E).
The formula applies in particular to surjective covering projections. -/
noncomputable def liftedDistanceValue : LiftedDistanceType.{u, v} :=
  fun p x y =>
    sInf {l | ∃ (a b : ℝ) (c : ℝ → _),
      (a ≤ b ∧ ContinuousOn c (Icc a b)) ∧ c a = x ∧ c b = y ∧
        l = Curves.lengthValue (p ∘ c) a b}

def LiftedDistanceEqIInfPath : Prop :=
  ∀ {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y]
    (p : E → Y) (x y : E),
    liftedDistanceValue p x y =
      ⨅ c : Path x y, Curves.lengthValue (p ∘ c.extend) 0 1

def LiftedDistanceEqTopOfIsEmptyPath : Prop :=
  ∀ {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y]
    (p : E → Y) (x y : E), IsEmpty (Path x y) → liftedDistanceValue p x y = ⊤

end Specs.Geo05.KLiftDistance
