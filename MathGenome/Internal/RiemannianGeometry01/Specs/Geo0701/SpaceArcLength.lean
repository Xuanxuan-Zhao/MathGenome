import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData

/-! Arc-length coordinates and increasing changes of parameter for smooth regular curves. -/

open Set
open scoped ContDiff

namespace Specs.Geo0701.SpaceArcLength

open SpaceCurveData

def ArcCoordinateDerivative : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3} {t₀ : ℝ},
    IsDifferentiationInterval I → SmoothOn I γ → IsRegularOn I γ → t₀ ∈ I →
    ∀ t ∈ I, HasDerivWithinAt (arcCoordinate I γ t₀) (speed I γ t) I t

def ArcLengthParametrization : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3} {t₀ : ℝ},
    IsDifferentiationInterval I → SmoothOn I γ → IsRegularOn I γ → t₀ ∈ I →
    let s := arcCoordinate I γ t₀
    let J := arcLengthInterval I γ t₀
    StrictMonoOn s I ∧ IsDifferentiationInterval J ∧
      ∃ u : ℝ → ℝ,
        StrictMonoOn u J ∧ ContDiffOn ℝ ∞ u J ∧ MapsTo u J I ∧
        LeftInvOn u s I ∧ RightInvOn u s J ∧
        (∀ r ∈ J, HasDerivWithinAt u (speed I γ (u r))⁻¹ J r) ∧
        SmoothOn J (γ ∘ u) ∧ IsUnitSpeedOn J (γ ∘ u) ∧
        EqOn γ ((γ ∘ u) ∘ s) I

def ArcLengthEqCoordinateSub : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3} {t₀ a b : ℝ},
    IsDifferentiationInterval I → SmoothOn I γ → IsRegularOn I γ →
    t₀ ∈ I → a ∈ I → b ∈ I →
    arcLength I γ a b = arcCoordinate I γ t₀ b - arcCoordinate I γ t₀ a

def ArcLengthReparametrization : Prop :=
  ∀ {I K : Set ℝ} {γ : ℝ → Vec3} {φ : ℝ → ℝ} {a b : ℝ},
    IsDifferentiationInterval I → IsDifferentiationInterval K →
    SmoothOn I γ → IsRegularOn I γ →
    ContDiffOn ℝ ∞ φ K → MapsTo φ K I → StrictMonoOn φ K →
    a ∈ K → b ∈ K → a ≤ b →
    arcLength K (γ ∘ φ) a b = arcLength I γ (φ a) (φ b)

end Specs.Geo0701.SpaceArcLength
