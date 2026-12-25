import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundModel

/-! Great circles and minimizers in GEO03-C05-01. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.RoundMinimizerSpecs

open JointGeometry.SpaceFormSpecs JointGeometry.RoundModelSpecs
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData P202.CurveData Set

variable {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}

namespace Expected

def geodesicLine_iff_planeType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ L : Set (Sphere n),
    IsGeodesicLine (sphereMetric B) B.connection L ↔
      ∃ W : Submodule ℝ (E (n + 1)), Module.finrank ℝ W = 2 ∧
        L = {p | p.val ∈ W}

def segment_distanceType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ γ : ℝ → Phase B.manifold,
    IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ →
    ∀ s t : ℝ, |t - s| ≤ Real.pi →
      lengthDistance (sphereMetric B) (γ s).1 (γ t).1 = |t - s|

def minor_directionType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ p q : Sphere n,
    let θ := lengthDistance (sphereMetric B) p q
    0 < θ → θ < Real.pi →
      ∀ e : E (n + 1),
        (∃ γ : ℝ → Phase B.manifold,
          IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
          (γ 0).1 = p ∧ (γ θ).1 = q ∧
          B.ambientVector (γ 0).1 (γ 0).2 = e) ↔
        e = (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val)

def antipodal_directionType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ (p : Sphere n) (e : E (n + 1)),
      (∃ γ : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
        IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi γ ∧
        B.ambientVector (γ 0).1 (γ 0).2 = e) ↔
      e ∈ sphereTangentPlane p ∧ ‖e‖ = 1

def segment_existsType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    2 ≤ n → IsRound B → ∀ p q : Sphere n,
    ∃ γ : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q
        (lengthDistance (sphereMetric B) p q) γ

def segment_extendsType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ (p q : Sphere n) (L : ℝ) (γ : ℝ → Phase B.manifold),
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q L γ →
      ∃ η : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection η ∧
        EqOn γ η (Icc 0 L)

def minimizing_path_arcType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    2 ≤ n → IsRound B → ∀ {a b : ℝ} (c : PiecewiseC1Curve B.manifold a b),
      length (sphereMetric B) c = lengthDistance (sphereMetric B) (c a) (c b) →
      IsMinimizingArc (sphereMetric B) B.connection (c a) (c b) a b c ∧
      ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        (∫ x in s..t, speed (sphereMetric B) c x) =
          lengthDistance (sphereMetric B) (c s) (c t)

def minor_segments_uniqueType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ p q : Sphere n, p ≠ q → q ≠ -p →
    ∀ (s t : ℝ) (γ η : ℝ → Phase B.manifold),
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q s γ →
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q t η →
      s = t ∧ EqOn γ η (Icc 0 s)

def antipodal_plane_directionsType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ (W : Submodule ℝ (E (n + 1))) (p : Sphere n),
      Module.finrank ℝ W = 2 → p.val ∈ W →
      ∃ e : E (n + 1), e ≠ -e ∧ ∀ v : E (n + 1),
        (∃ γ : ℝ → Phase B.manifold,
          IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
          IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi γ ∧
          (∀ t ∈ Icc 0 Real.pi, (γ t).1.val ∈ W) ∧
          B.ambientVector (γ 0).1 (γ 0).2 = v) ↔
        v = e ∨ v = -e

end Expected
end JointGeometry.RoundMinimizerSpecs
