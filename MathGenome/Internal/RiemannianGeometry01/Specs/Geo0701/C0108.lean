import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceArcLength
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FrenetEquations
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FrenetReconstruction

open Set
open scoped Matrix

namespace Specs.Geo0701.C0108

open SpaceCurveData

/-- A direct Euclidean motion preserves the unit-speed condition and the
Frenet invariants, with derivatives taken on the original parameter interval. -/
def DirectMotionInvariance : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3} {f : Vec3 → Vec3},
    IsDifferentiationInterval I → SmoothOn I γ → IsUnitSpeedOn I γ →
    (∀ t ∈ I, 0 < curvature I γ t) → IsDirectMotion f →
    SmoothOn I (f ∘ γ) ∧ IsUnitSpeedOn I (f ∘ γ) ∧
      EqOn (curvature I (f ∘ γ)) (curvature I γ) I ∧
      EqOn (torsion I (f ∘ γ)) (torsion I γ) I

/-- An arc-length parametrization of a singleton restriction comes from
parametrizing its regular representative and restricting to arc coordinate zero. -/
def PointArcLengthParametrization : Prop :=
  ∀ {t : ℝ} (g : CurveGermAt t), IsRegularOn g.domain g.curve →
    let s := arcCoordinate g.domain g.curve t
    let J := arcLengthInterval g.domain g.curve t
    IsDifferentiationInterval J ∧ s '' ({t} : Set ℝ) = {0} ∧
      ∃ u : ℝ → ℝ, StrictMonoOn u J ∧ LeftInvOn u s g.domain ∧
        MapsTo u J g.domain ∧ u 0 = t ∧
        SmoothOn J (g.curve ∘ u) ∧ IsUnitSpeedOn J (g.curve ∘ u)

/-- The Frenet equations for a singleton restriction use the derivatives
of its unit-speed representative. -/
def PointFrenetEquations : Prop :=
  ∀ {t : ℝ} (g : CurveGermAt t), IsUnitSpeedOn g.domain g.curve →
    0 < curvature g.domain g.curve t →
    let I := g.domain
    let γ := g.curve
    IsPositiveOrthonormalFrame (frenetFrame I γ t) ∧
    derivWithin (tangent I γ) I t = curvature I γ t • normal I γ t ∧
    derivWithin (normal I γ) I t =
      (-curvature I γ t) • tangent I γ t + torsion I γ t • binormal I γ t ∧
    derivWithin (binormal I γ) I t = (-torsion I γ t) • normal I γ t

/-- Prescribed data at a singleton admit a unit-speed representative with
constant curvature and torsion on its interval. -/
def PointReconstruction : Prop :=
  ∀ (t κ τ : ℝ) (p : Vec3) (F₀ : Mat3), 0 < κ → IsPositiveOrthonormalFrame F₀ →
    ∃ g : CurveGermAt t, IsUnitSpeedOn g.domain g.curve ∧
      g.curve t = p ∧ frenetFrame g.domain g.curve t = F₀ ∧
      EqOn (curvature g.domain g.curve) (fun _ => κ) g.domain ∧
      EqOn (torsion g.domain g.curve) (fun _ => τ) g.domain

/-- Two singleton realizations of the same pointwise invariants are related
on the singleton by a direct motion matching their Frenet frames there. -/
def PointUniqueness : Prop :=
  ∀ {t : ℝ} (g₁ g₂ : CurveGermAt t),
    IsUnitSpeedOn g₁.domain g₁.curve → IsUnitSpeedOn g₂.domain g₂.curve →
    0 < curvature g₁.domain g₁.curve t →
    0 < curvature g₂.domain g₂.curve t →
    curvature g₁.domain g₁.curve t = curvature g₂.domain g₂.curve t →
    torsion g₁.domain g₁.curve t = torsion g₂.domain g₂.curve t →
    ∃ U : Mat3, ∃ a : Vec3, IsPositiveOrthonormalFrame U ∧
      U * frenetFrame g₁.domain g₁.curve t = frenetFrame g₂.domain g₂.curve t ∧
      EqOn g₂.curve (directMotion U a ∘ g₁.curve) {t}

/-- Every nonempty parameter interval is covered by either intrinsic interval
differentiation or the singleton restriction convention. -/
def ParameterIntervalCases : Prop :=
  ∀ {I : Set ℝ} {t : ℝ}, I.OrdConnected → t ∈ I →
    IsDifferentiationInterval I ∨ I = {t}

/-- Arc length, the Frenet equations, and reconstruction up to direct motion
in oriented Euclidean three-space. -/
def ArcLengthAndFrenetReconstruction : Prop :=
  SpaceArcLength.ArcCoordinateDerivative ∧
  SpaceArcLength.ArcLengthParametrization ∧
  SpaceArcLength.ArcLengthEqCoordinateSub ∧
  SpaceArcLength.ArcLengthReparametrization ∧
  FrenetEquations.FrenetDataSmooth ∧
  FrenetEquations.FrenetFramePositiveOrthonormal ∧
  FrenetEquations.FrenetEquationsOn ∧
  FrenetReconstruction.Reconstruction ∧
  FrenetReconstruction.UniquenessUpToDirectMotion ∧
  DirectMotionInvariance ∧
  PointArcLengthParametrization ∧ PointFrenetEquations ∧ PointReconstruction ∧ PointUniqueness ∧
  ParameterIntervalCases

end Specs.Geo0701.C0108
