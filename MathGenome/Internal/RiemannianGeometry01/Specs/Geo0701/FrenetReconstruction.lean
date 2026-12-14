import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData

open Set
open scoped ContDiff Matrix

namespace Specs.Geo0701.FrenetReconstruction

open SpaceCurveData

/-- Prescribed positive curvature and torsion are realized on the whole interval,
with arbitrary initial position and positively oriented orthonormal frame. -/
def Reconstruction : Prop :=
  ∀ {I : Set ℝ} {κ τ : ℝ → ℝ} {t₀ : ℝ} {p : Vec3} {F₀ : Mat3},
    IsDifferentiationInterval I →
    ContDiffOn ℝ ∞ κ I → ContDiffOn ℝ ∞ τ I →
    (∀ t ∈ I, 0 < κ t) → t₀ ∈ I → IsPositiveOrthonormalFrame F₀ →
    ∃ γ : ℝ → Vec3, SmoothOn I γ ∧ IsUnitSpeedOn I γ ∧
      γ t₀ = p ∧ frenetFrame I γ t₀ = F₀ ∧
      EqOn (curvature I γ) κ I ∧ EqOn (torsion I γ) τ I

/-- Two realizations of the same data differ by the direct motion matching
their frames and positions at any common choice of initial parameter. -/
def UniquenessUpToDirectMotion : Prop :=
  ∀ {I : Set ℝ} {κ τ : ℝ → ℝ} {t₀ : ℝ} {γ₁ γ₂ : ℝ → Vec3},
    IsDifferentiationInterval I →
    ContDiffOn ℝ ∞ κ I → ContDiffOn ℝ ∞ τ I →
    (∀ t ∈ I, 0 < κ t) → t₀ ∈ I →
    SmoothOn I γ₁ → IsUnitSpeedOn I γ₁ →
    EqOn (curvature I γ₁) κ I → EqOn (torsion I γ₁) τ I →
    SmoothOn I γ₂ → IsUnitSpeedOn I γ₂ →
    EqOn (curvature I γ₂) κ I → EqOn (torsion I γ₂) τ I →
    let U := frenetFrame I γ₂ t₀ * (frenetFrame I γ₁ t₀)ᵀ
    let a := γ₂ t₀ - U *ᵥ γ₁ t₀
    IsPositiveOrthonormalFrame U ∧ EqOn γ₂ (directMotion U a ∘ γ₁) I

/-- For identical initial position and frame, the realizations agree throughout
the interval. -/
def UniquenessWithInitialData : Prop :=
  ∀ {I : Set ℝ} {κ τ : ℝ → ℝ} {t₀ : ℝ} {γ₁ γ₂ : ℝ → Vec3},
    IsDifferentiationInterval I →
    ContDiffOn ℝ ∞ κ I → ContDiffOn ℝ ∞ τ I →
    (∀ t ∈ I, 0 < κ t) → t₀ ∈ I →
    SmoothOn I γ₁ → IsUnitSpeedOn I γ₁ →
    EqOn (curvature I γ₁) κ I → EqOn (torsion I γ₁) τ I →
    SmoothOn I γ₂ → IsUnitSpeedOn I γ₂ →
    EqOn (curvature I γ₂) κ I → EqOn (torsion I γ₂) τ I →
    γ₁ t₀ = γ₂ t₀ → frenetFrame I γ₁ t₀ = frenetFrame I γ₂ t₀ →
    EqOn γ₂ γ₁ I

end Specs.Geo0701.FrenetReconstruction
