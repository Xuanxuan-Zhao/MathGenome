import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Deform

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace YeChenII.RtStraightGraphSpec

open DiskSpec CoefficientSpec QcSpec QcIntegrationSpec RtCylDataSpec

/-- The rectangle in which interpolation has already made the step exact. -/
def interpolationRectangle (T : CylinderTrajectory) : Set ℂ :=
  T.time.strip 16 ∩ {z | -(16 : ℝ) < z.re ∧ z.re < 17}

def imaginaryTime (t : ℝ) : ℂ := (t : ℂ) * Complex.I

def interpolationDilatation (J : ℂ → ℂ) (z : ℂ) : ℂ :=
  planeDbar J z / planeDz J z

/-- Local inputs supplied by the interpolation on the widened rectangle.
The bound is on the actual errors and is independent of the length of the time interval. -/
def StraightGraphInput (r : CylinderReturn) (T : CylinderTrajectory) (J : ℂ → ℂ)
    (η : ℝ) : Prop :=
  let U := interpolationRectangle T
  CylinderODE r T ∧
  (∀ t ∈ T.time.withEnds, r.iterate r.k (T.w t) ∈ finiteChart.source ∧ T.d r t ≠ 0) ∧
  ContDiffOn ℝ ∞ J U ∧
  (∀ z ∈ U, planeDz J z ≠ 0 ∧ ‖interpolationDilatation J z‖ ≤ η) ∧
  (∀ z ∈ U, |z.re| < 1 / 4 → interpolationDilatation J z = 0) ∧
  (∀ z ∈ U, z + 1 ∈ U → r.iterate r.k (J z) = sphereFinite (J (z + 1))) ∧
  ∀ t ∈ T.time.withEnds, J (imaginaryTime t) = T.w t ∧
    ∀ v ∈ closedBall (0 : ℂ) 14,
      let j := fun u : ℂ => (J (imaginaryTime t + u) - T.w t) / T.d r t
      ‖j v - v‖ ≤ η ∧ ‖fderiv ℝ (fun u => j u - u) v‖ ≤ η

def CylinderCoefficientExtension (T : CylinderTrajectory) (J : ℂ → ℂ)
    (μ : ℂ → ℂ) : Prop :=
  Measurable μ ∧ Function.Periodic μ 1 ∧
  EqOn μ (interpolationDilatation J) (interpolationRectangle T) ∧
  EqOn μ 0 (T.time.strip 16)ᶜ

/-- The sphere coefficient class uses the finite-coordinate representative. -/
def CylinderSphereCoefficient (μ : ℂ → ℂ) (β : SphereCoefficient univ) : Prop :=
  (β : S → ℂ) =ᵐ[sphericalArea] (fun p => OnePoint.elim p 0 μ)

def cylinderFixedTriple : Fin 3 → S :=
  ![sphereFinite 0, sphereFinite 1, sphereInfty]

def cylinderPlaneMap (H : S ≃ₜ S) (z : ℂ) : ℂ :=
  finiteChart (H (sphereFinite z))

def CylinderIncrementBounds (H : S ≃ₜ S) (ε : ℝ) : Prop :=
  ∀ z : ℂ, ∀ u ∈ closedBall (0 : ℂ) 13,
    ‖cylinderPlaneMap H (z + u) - cylinderPlaneMap H z - u‖ ≤ ε ∧
    ‖cylinderPlaneMap H.symm (cylinderPlaneMap H z + u) - z - u‖ ≤ ε

/-- A modulus of continuity at zero for increments of normalized periodic solutions. -/
def cylinder_periodic_increment_bounds_type : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1,
    ∀ (β : SphereCoefficient univ) (H : S ≃ₜ S),
      (∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ δ) →
      NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H →
      (∀ z : ℂ, cylinderPlaneMap H (z + 1) = cylinderPlaneMap H z + 1) →
      CylinderIncrementBounds H ε

/-- The extension, normalized integration, and straightened graph on the same
trajectory. The tolerance works for all intervals and for all actual input errors
below a common threshold. -/
def cylinder_straight_graph_type : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1,
    ∀ (r : CylinderReturn) (T : CylinderTrajectory) (J : ℂ → ℂ) (η τ : ℝ),
      0 ≤ η → η ≤ δ → StraightGraphInput r T J η →
      ∃ (μ : ℂ → ℂ) (β : SphereCoefficient univ) (H : S ≃ₜ S) (C : CylinderData),
        CylinderCoefficientExtension T J μ ∧
        CylinderSphereCoefficient μ β ∧
        (∀ z : ℂ, ‖μ z‖ ≤ η) ∧
        NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H ∧
        (∀ z : ℂ, cylinderPlaneMap H (z + 1) = cylinderPlaneMap H z + 1) ∧
        CylinderIncrementBounds H ε ∧
        (∀ t ∈ T.time.withEnds, DifferentiableAt ℂ (cylinderPlaneMap H) (imaginaryTime t) ∧
          ‖deriv (cylinderPlaneMap H) (imaginaryTime t) - 1‖ ≤ ε) ∧
        C.trajectory = T ∧ C.τ = τ ∧ CylinderGraph r C ∧
        (∀ t ∈ T.time.withEnds,
          C.heightAtTime t = (cylinderPlaneMap H (imaginaryTime t)).im ∧
          C.graph (C.heightAtTime t) = cylinderPlaneMap H (imaginaryTime t) ∧
          |derivWithin C.heightAtTime T.time.withEnds t - 1| ≤ ε) ∧
        (∀ s : CylinderEnd, (C.heights.infinite s ↔ T.time.infinite s) ∧
          ∀ e : ℝ, T.time.endpoint s = (e : EReal) →
            C.heights.endpoint s = (C.heightAtTime e : EReal)) ∧
        (∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ ε) ∧
        C.windowDomain = cylinderPlaneMap H '' interpolationRectangle T ∧
        EqOn C.W (J ∘ cylinderPlaneMap H.symm) C.windowDomain ∧
        (∀ y ∈ C.heights.withEnds, closedBall (C.graph y) 12 ⊆ C.windowDomain) ∧
        FixedCylinderWindows r C ε

end YeChenII.RtStraightGraphSpec
