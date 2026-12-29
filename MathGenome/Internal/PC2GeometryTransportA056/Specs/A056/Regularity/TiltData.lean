import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056

variable {N m : ℕ} {U : Set (E N)}

/-- Squared Hilbert–Schmidt distance of the two orthogonal projections. -/
def projectionGapSq (S P : G N m) : ℝ :=
  ∑ i : Fin N, ‖(S.val - P.val) (EuclideanSpace.basisFun (Fin N) ℝ i)‖ ^ 2

def planeDisk (P : G N m) (r : ℝ) : Set (planeSubspace P) :=
  Metric.ball 0 r

namespace Varifold
variable (V : Varifold U m)

/-- Ambient points of the support taken relative to the open domain U. -/
def relativeSupport : Set (E N) := Subtype.val '' V.M

/-- Essential bound in the variation domain (take U to be the indicated ball). -/
def curvatureBound (H : U → E N) : ℝ≥0∞ := eLpNorm H ∞ V.weight

def HasBoundedMeanCurvature (H : U → E N) : Prop :=
  V.HasGeneralizedMeanCurvature H ∧ V.curvatureBound H < ∞

/-- Normalized tilt on open balls of positive radius, allowing infinite mass. -/
def tilt (P : G N m) (a : E N) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ z in {z : GrassmannBundle U m | z.1.val ∈ Metric.ball a r},
    ENNReal.ofReal (projectionGapSq z.2 P) ∂V.val) / ENNReal.ofReal r ^ m

def UnitScale (W : Varifold (Metric.ball (0 : E N) 1) m)
    (P : G N m) (H : ↥(Metric.ball (0 : E N) 1) → E N) (e : ℝ) : Prop :=
  1 ≤ m ∧ m < N ∧ 0 ≤ e ∧ W.IsIntegral ∧ 0 ∈ W.relativeSupport ∧
  W.HasBoundedMeanCurvature H ∧ W.ballMass 0 1 ≤ ω m + ENNReal.ofReal e ∧
  W.curvatureBound H ≤ ENNReal.ofReal e ∧ W.tilt P 0 1 ≤ ENNReal.ofReal e

end Varifold

namespace TiltDataSpec

def projectionGapSqType := ∀ {N m : ℕ}, G N m → G N m → ℝ
def projectionGapSqValue : projectionGapSqType := @A056.projectionGapSq

def planeDiskType := ∀ {N m : ℕ}, (P : G N m) → ℝ → Set (planeSubspace P)
def planeDiskValue : planeDiskType := @A056.planeDisk

def relativeSupportType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Set (E N)
def relativeSupportValue : relativeSupportType := @A056.Varifold.relativeSupport

def curvatureBoundType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → (U → E N) → ℝ≥0∞
def curvatureBoundValue : curvatureBoundType := @A056.Varifold.curvatureBound

def HasBoundedMeanCurvatureType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → (U → E N) → Prop
def HasBoundedMeanCurvatureValue : HasBoundedMeanCurvatureType := @A056.Varifold.HasBoundedMeanCurvature

def tiltType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → G N m → E N → ℝ → ℝ≥0∞
def tiltValue : tiltType := @A056.Varifold.tilt

def UnitScaleType := ∀ {N m : ℕ}, Varifold (Metric.ball (0 : E N) 1) m → G N m → (↥(Metric.ball (0 : E N) 1) → E N) → ℝ → Prop
def UnitScaleValue : UnitScaleType := @A056.Varifold.UnitScale

def tilt_eq_tangent : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} {V : Varifold U m} {M : Set (E N)}
    {θ : U → ℝ} {T : E N → G N m}, V.Represents M θ T →
    ∀ (P : G N m) (a : E N) (r : ℝ), V.tilt P a r =
      (∫⁻ x in {x : U | x.val ∈ Metric.ball a r},
        ENNReal.ofReal (projectionGapSq (T x.val) P) ∂V.weight) / ENNReal.ofReal r ^ m

end TiltDataSpec
end A056
