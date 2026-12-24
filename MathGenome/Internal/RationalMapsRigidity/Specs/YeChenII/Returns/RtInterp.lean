import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

noncomputable section

open Set Metric
open scoped ContDiff

namespace YeChenII.RtInterpSpec

open RtCylDataSpec DiskSpec

def imaginaryTime (t : ℝ) : ℂ := (t : ℂ) * Complex.I

def complexTimeDomain (T : CylinderTrajectory) : Set ℂ :=
  ⋃ t ∈ T.time.withEnds, ball (imaginaryTime t) 61

def interpolationDomain (T : CylinderTrajectory) : Set ℂ :=
  {z ∈ T.time.strip 16 | -16 < z.re ∧ z.re < 17}

def normalizeAt (r : CylinderReturn) (T : CylinderTrajectory) (t : ℝ) (z : ℂ) : ℂ :=
  (z - T.w t) / T.d r t

def velocityAt (r : CylinderReturn) (T : CylinderTrajectory) (t : ℝ) (u : ℂ) : ℂ :=
  r.displacement (T.w t + T.d r t * u) / T.d r t

/-- The radius-100 estimates from distortion in the stopped charts. -/
def NormalizedCylinderVelocity (r : CylinderReturn) (T : CylinderTrajectory)
    (ε : ℝ) : Prop :=
  ∀ t ∈ T.time.withEnds,
    T.d r t ≠ 0 ∧ DifferentiableOn ℂ (velocityAt r T t) (ball 0 100) ∧
    ∀ u ∈ closedBall (0 : ℂ) 100,
      r.iterate r.k (T.w t + T.d r t * u) ∈ finiteChart.source ∧
      ‖velocityAt r T t u - 1‖ ≤ ε ∧ ‖deriv (velocityAt r T t) u‖ ≤ ε

def InterpolationCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x ≤ 1 / 4, χ x = 0) ∧ (∀ x ≥ 3 / 4, χ x = 1)

def ComplexCylinderFlow (r : CylinderReturn) (T : CylinderTrajectory)
    (Ψ : ℂ → ℂ) (ε : ℝ) : Prop :=
  (∀ z ∈ complexTimeDomain T, HasDerivAt Ψ (r.displacement (Ψ z)) z ∧
    r.iterate r.k (Ψ z) ∈ finiteChart.source) ∧
  ∀ t ∈ T.time.withEnds, Ψ (imaginaryTime t) = T.w t ∧
    ∀ v ∈ closedBall (0 : ℂ) 60,
      ‖normalizeAt r T t (Ψ (imaginaryTime t + v)) - v‖ ≤ ε ∧
      ‖deriv Ψ (imaginaryTime t + v) / T.d r t - 1‖ ≤ ε

def CylinderInterpolation (r : CylinderReturn) (T : CylinderTrajectory)
    (χ : ℝ → ℝ) (Ψ J : ℂ → ℂ) (ε : ℝ) : Prop :=
  let U := interpolationDomain T
  ContDiffOn ℝ ∞ J U ∧
  (∀ z ∈ U, 0 ≤ z.re → z.re ≤ 1 →
    J z = Ψ z + (χ z.re : ℂ) * (r.finiteIterate r.k (Ψ (z - 1)) - Ψ z)) ∧
  (∀ z ∈ U, z + 1 ∈ U → r.iterate r.k (J z) = sphereFinite (J (z + 1))) ∧
  (∀ z ∈ U,
    ‖QcSpec.planeDbar J z‖ < ‖QcSpec.planeDz J z‖ ∧
    ‖QcSpec.planeDbar J z / QcSpec.planeDz J z‖ ≤ ε ∧
    (|z.re| < 1 / 4 → J z = Ψ z ∧ QcSpec.planeDbar J z = 0)) ∧
  ∀ t ∈ T.time.withEnds, ∀ v ∈ closedBall (0 : ℂ) 14,
    let H := fun z => normalizeAt r T t (J (imaginaryTime t + z))
    ‖H v - v‖ ≤ ε ∧ ‖fderiv ℝ H v - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε

def complexCylinderFlow_type : Prop :=
  ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ (r : CylinderReturn) (T : CylinderTrajectory) (α τ ε : ℝ),
      0 < ε → ε < ε₀ →
      StoppedCylinderCurve r α τ T → CylinderStopEndpoints r α τ T →
      NormalizedCylinderVelocity r T ε →
      ∃ Ψ, ComplexCylinderFlow r T Ψ (C * ε)

def cylinderInterpolation_type : Prop :=
  ∀ χ, InterpolationCutoff χ →
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (r : CylinderReturn) (T : CylinderTrajectory) (α τ ε : ℝ),
        0 < ε → ε < ε₀ →
        StoppedCylinderCurve r α τ T → CylinderStopEndpoints r α τ T →
        NormalizedCylinderVelocity r T ε →
        ∀ Ψ, ComplexCylinderFlow r T Ψ ε →
        ∃ J, CylinderInterpolation r T χ Ψ J (C * ε)

end YeChenII.RtInterpSpec
