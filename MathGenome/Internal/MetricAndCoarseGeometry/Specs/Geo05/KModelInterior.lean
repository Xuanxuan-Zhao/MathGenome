import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KAngles

set_option autoImplicit false

noncomputable section

namespace Specs.Geo05.KModelInterior

open Specs.Geo05.KModels

def modelDistanceType : Type := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- In the triangle with side lengths `xy = a + b`, `xz = A`, and `yz = B`,
the distance from `z` to the point at distance `a` along `xy` from `x`. -/
def modelDistanceValue : modelDistanceType :=
  fun k a b A B => sidePointDistanceValue k (a + b) A B (a / (a + b)) 1

def flatModelDistanceSqType : Prop :=
  ∀ {a b A B : ℝ}, 0 < a → 0 < b → admissibleLengthsValue 0 (a + b) A B →
    modelDistanceValue 0 a b A B ^ 2 = (b * A ^ 2 + a * B ^ 2) / (a + b) - a * b

def sphericalModelDistanceCosType : Prop :=
  ∀ {k a b A B : ℝ}, 0 < k → 0 < a → 0 < b → admissibleLengthsValue k (a + b) A B →
    let s := Real.sqrt k
    Real.cos (s * modelDistanceValue k a b A B) =
      (Real.sin (s * b) * Real.cos (s * A) + Real.sin (s * a) * Real.cos (s * B)) /
        Real.sin (s * (a + b))

def hyperbolicModelDistanceCoshType : Prop :=
  ∀ {k a b A B : ℝ}, k < 0 → 0 < a → 0 < b → admissibleLengthsValue k (a + b) A B →
    let s := Real.sqrt (-k)
    Real.cosh (s * modelDistanceValue k a b A B) =
      (Real.sinh (s * b) * Real.cosh (s * A) + Real.sinh (s * a) * Real.cosh (s * B)) /
        Real.sinh (s * (a + b))

/-- The model distance is a lower bound for the trial radius exactly when
the two comparison angles at the split point add to at most a straight angle. -/
def modelDistanceLeIffAngleSumLePiType : Prop :=
  ∀ {k a b A B r : ℝ}, 0 < a → 0 < b →
    admissibleLengthsValue k (a + b) A B → 0 < r →
    admissibleLengthsValue k a r A → admissibleLengthsValue k b r B →
    (modelDistanceValue k a b A B ≤ r ↔
      comparisonAngleValue k a r A + comparisonAngleValue k b r B ≤ Real.pi)

end Specs.Geo05.KModelInterior
