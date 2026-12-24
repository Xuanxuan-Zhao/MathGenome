import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Schwarz

noncomputable section

namespace YeChenII.RadiusSpec

open Set DiskSpec CoverdefsSpec GermSpec LiftSpec

/-- A pointed disk cover in either of the shared coordinate models. -/
abbrev PointedDiskCover {M : Model} (U : Set M.Point) (x : M.Point)
    (f : ℂ → M.Point) : Prop :=
  x ∈ U ∧ HolomorphicCover (E := .plane) unitDisk (connectedComponentIn U x) f ∧ f 0 = x

abbrev Hyperbolic : {M : Model} → Set M.Point → Prop
  | .plane => IsPlaneHyperbolic
  | .sphere => IsHyperbolic

abbrev radius : {M : Model} → Set M.Point → M.Point → ℝ
  | .plane => planeCoveringRadius
  | .sphere => coveringRadius

abbrev metricDensity : {M : Model} → Set M.Point → M.Point → ℝ
  | .plane => planeHyperbolicDensity
  | .sphere => hyperbolicDensity

def pointedDiskCover_rotation_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {f g : ℂ → M.Point},
    PointedDiskCover U x f → PointedDiskCover U x g →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn (fun z => g (c * z)) f unitDisk

def pointedDiskCover_radius_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {f : ℂ → M.Point},
    PointedDiskCover U x f →
      radius U x = derivativeNorm (M := .plane) f 0 ∧ 0 < radius U x

def coveringRadius_outside_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point}, x ∉ U → radius U x = 0

def coveringRadius_isGreatest_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point}, Hyperbolic U → x ∈ U →
    IsGreatest {r : ℝ | ∃ f : ℂ → M.Point, Holomorphic (M := .plane) unitDisk f ∧
      MapsTo f unitDisk U ∧ f 0 = x ∧ r = derivativeNorm (M := .plane) f 0}
      (radius U x)

def coveringRadius_comp_le_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {p : M.Point → N.Point},
    Hyperbolic U → Hyperbolic V → Holomorphic U p → MapsTo p U V →
    ∀ x ∈ U, derivativeNorm p x * radius U x ≤ radius V (p x)

def coveringRadius_comp_eq_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {p : M.Point → N.Point},
    Hyperbolic U → Hyperbolic V → HolomorphicCover U V p →
    ∀ x ∈ U, derivativeNorm p x * radius U x = radius V (p x)

def coveringRadius_mono_type : Prop :=
  ∀ {M : Model} {U V : Set M.Point}, Hyperbolic U → Hyperbolic V → U ⊆ V →
    ∀ x, radius U x ≤ radius V x

def coveringRadius_coordinate_type : Prop :=
  ∀ (c : D12Complex.SphereCoordinate) {U : Set S},
    IsHyperbolic U → U ⊆ (D12Complex.sphereCoordinate c).source →
    let V := D12Complex.sphereCoordinate c '' U
    IsPlaneHyperbolic V ∧ ∀ x ∈ U,
      coveringRadiusIn c U (D12Complex.sphereCoordinate c x) =
        planeCoveringRadius V (D12Complex.sphereCoordinate c x) ∧
      hyperbolicDensityIn c U (D12Complex.sphereCoordinate c x) =
        planeHyperbolicDensity V (D12Complex.sphereCoordinate c x)

def coveringRadius_liftedDensity_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {f : ℂ → M.Point},
    PointedDiskCover U x f → ∀ z ∈ unitDisk,
      metricDensity U (f z) * derivativeNorm (M := .plane) f z = 2 / (1 - ‖z‖ ^ 2)

end YeChenII.RadiusSpec
