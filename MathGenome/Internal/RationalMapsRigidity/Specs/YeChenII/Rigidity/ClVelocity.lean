import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Moving

noncomputable section

namespace YeChenII.ClVelocitySpec

open Set D12Complex
open DiskSpec (S)
open ClSectionSpec
open D12Complex.Mobius (IsMobiusTransformation)

/-- A jointly continuous one-complex-parameter motion of the sphere, based at zero. -/
abbrev DiskMotion_type := ℝ → (ℂ → S → S) → Prop

def DiskMotion : DiskMotion_type := fun r h =>
  0 < r ∧ ContinuousOn (fun a : ℂ × S => h a.1 a.2) (Metric.ball 0 r ×ˢ univ) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) r, Function.Injective (h t)) ∧
    h 0 = id ∧ ∀ p : S, PlaneSphereHolomorphicOn (Metric.ball 0 r) (fun t => h t p)

/-- The velocity in the chosen tangent coordinates of a section along the identity. -/
abbrev motionVelocity_type := (ℂ → S → S) → SectionAlong id

def motionVelocity : motionVelocity_type := fun h p =>
  deriv (fun t => sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) (h t p)) 0

def motionVelocity_continuous_type : Prop :=
  ∀ {r : ℝ} {h : ℂ → S → S}, DiskMotion r h →
    ∀ c : SphereCoordinate,
      Continuous (sectionIn id c c (motionVelocity h)) ∧
      ∀ p ∈ (sphereCoordinate c).source,
        HasDerivAt (fun t => sphereCoordinate c (h t p))
          (sectionValueIn id c (motionVelocity h) p) 0

/-- The affine chart has one omitted point, which is the third normalization label. -/
abbrev chartPole_type := SphereCoordinate → S

def chartPole : chartPole_type
  | .finite => DiskSpec.sphereInfty
  | .reciprocal => DiskSpec.sphereFinite 0

/-- Normalize in either affine chart, with the correction a global holomorphic section. -/
def normalizedMotionVelocity_type : Prop :=
  ∀ {r : ℝ} {h : ℂ → S → S}, DiskMotion r h → ∀ c : SphereCoordinate,
    let p₀ := (sphereCoordinate c).symm 0
    let p₁ := (sphereCoordinate c).symm 1
    let pInf := chartPole c
    ∃ M : ℂ → S → S,
      (∀ t ∈ Metric.ball (0 : ℂ) r, IsMobiusTransformation (M t) ∧
        M t (h t p₀) = p₀ ∧ M t (h t p₁) = p₁ ∧ M t (h t pInf) = pInf) ∧
      (∀ p : S, PlaneSphereHolomorphicOn (Metric.ball 0 r) (fun t => M t p)) ∧
      let H := fun t p => M t (h t p)
      DiskMotion r H ∧
      (∃ W ∈ holomorphicVectorFields, motionVelocity H = motionVelocity h + W) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
        (1 : ℝ) / 4 ≤ ‖(y - x) / (z - x)‖ → ‖(y - x) / (z - x)‖ ≤ 4 →
        let V := sectionIn id c c (motionVelocity H)
        ‖(V y - V x) / (y - x) - (V z - V x) / (z - x)‖ ≤ C

end YeChenII.ClVelocitySpec
