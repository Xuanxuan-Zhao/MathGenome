import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

open scoped BigOperators NNReal

namespace Geo05.MPeriodicSmoothSpec

open MTorusSpec (E T PlaneNorm Flat proj flatDist)
open MPeriodicSpec (IsSmoothPeriodic torusRepresentative periodicPartial)

def FDerivPeriodicity : Prop :=
  ∀ (φ : T → ℝ) (x y : E), proj x = proj y →
    fderiv ℝ (φ ∘ proj) x = fderiv ℝ (φ ∘ proj) y

def FDerivContinuous : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ →
    Continuous (fun p : T => fderiv ℝ (φ ∘ proj) (torusRepresentative p))

def FDerivBounded : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ (φ ∘ proj) x‖ ≤ C

def PartialContinuous : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ → ∀ i : Fin 2, Continuous (periodicPartial φ i)

def PartialBounded : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 2) (p : T), |periodicPartial φ i p| ≤ C

def DifferentialFormula : Prop :=
  ∀ (φ : T → ℝ), IsSmoothPeriodic φ → ∀ x v : E,
    fderiv ℝ (φ ∘ proj) x v = ∑ i, periodicPartial φ i (proj x) * v i

def FlatLipschitz : Prop :=
  ∀ (F : PlaneNorm) (φ : T → ℝ), IsSmoothPeriodic φ →
    ∃ C : ℝ≥0, ∀ p q : Flat F,
      dist (φ p.toTorus) (φ q.toTorus) ≤ (C : ℝ) * flatDist F p q

end Geo05.MPeriodicSmoothSpec
