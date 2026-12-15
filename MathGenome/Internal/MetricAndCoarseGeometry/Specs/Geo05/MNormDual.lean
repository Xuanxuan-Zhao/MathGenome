import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus

open scoped BigOperators

namespace Geo05.MNormDualSpec

open MTorusSpec (E PlaneNorm dualNorm euclideanNorm)

def NormContinuous : Prop :=
  ∀ F : PlaneNorm, Continuous (F.1 : E → ℝ)

def NormComparisonMax : Prop :=
  ∀ F : PlaneNorm, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ v : E, c * ‖v‖ ≤ F.1 v ∧ F.1 v ≤ C * ‖v‖

def NormComparisonEuclidean : Prop :=
  ∀ F : PlaneNorm, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ v : E, c * euclideanNorm.1 v ≤ F.1 v ∧ F.1 v ≤ C * euclideanNorm.1 v

def UnitBallCompact : Prop :=
  ∀ F : PlaneNorm, IsCompact {v : E | F.1 v ≤ 1}

def DualAttainment : Prop :=
  ∀ (F : PlaneNorm) (a : E), ∃ v : E, F.1 v = 1 ∧ |∑ i, a i * v i| = dualNorm F a

def DualIsNorm : Prop :=
  ∀ F : PlaneNorm, ∃ G : PlaneNorm, ∀ a : E, G.1 a = dualNorm F a

def DualContinuous : Prop :=
  ∀ F : PlaneNorm, Continuous (dualNorm F)

def DualComparisonEuclidean : Prop :=
  ∀ F : PlaneNorm, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a : E, c * euclideanNorm.1 a ≤ dualNorm F a ∧ dualNorm F a ≤ C * euclideanNorm.1 a

def DualPairingBound : Prop :=
  ∀ (F : PlaneNorm) (a v : E), |∑ i, a i * v i| ≤ dualNorm F a * F.1 v

end Geo05.MNormDualSpec
