import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundMinimizers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SignQuotient
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective

set_option autoImplicit false

noncomputable section

namespace JointGeometry.EllipticSpecs

open Set
open SpaceFormSpecs RoundModelSpecs SignCoverSpecs
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData P202.CurveData P202.ConnectionData P202.MetricData P202.LeviCivitaData
open SmoothManifolds.AtlasData

theorem sphere_ne_zero {n : ℕ} (p : Sphere n) : p.val ≠ 0 := by
  have hp : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  intro h
  simp [h] at hp

/-- Forget the normalization while keeping the line through the origin. -/
def projectivePoint (n : ℕ) : SphereSignQuotient n → Projectivization ℝ (E (n + 1)) :=
  Quotient.lift (fun p : Sphere n => Projectivization.mk ℝ p.val (sphere_ne_zero p)) (by
    intro p q h
    change p = q ∨ p = -q at h
    rcases h with rfl | rfl
    · rfl
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1, by simp⟩)

def MinimizingImage {m : ℕ} {X : Type} [TopologicalSpace X]
    {M : SmoothManifold m .euclidean X} (g : RiemannianMetric M)
    (x y : X) (S : Set X) : Prop :=
  ∃ (a b : ℝ) (c : PiecewiseC1Curve M a b), c a = x ∧ c b = y ∧
    length g c = lengthDistance g x y ∧ S = c '' Icc a b

namespace Expected

def modelsType : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n 1 A)
      (Q : SmoothManifold n .euclidean (SphereSignQuotient n)) (g : RiemannianMetric Q)
      (K : Connection (tangentBundle Q)), IsRound B ∧ IsSignCover B Q g ∧ IsLeviCivita g K

def sphericalType : Prop :=
  (∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    IsRound B → ∀ p q : Sphere n,
      lengthDistance (sphereMetric B) p q = Real.arccos (sphereDot p.val q.val)) ∧
  RoundMinimizerSpecs.Expected.geodesicLine_iff_planeType ∧
  RoundMinimizerSpecs.Expected.segment_existsType ∧
  RoundMinimizerSpecs.Expected.minor_segments_uniqueType ∧
  RoundMinimizerSpecs.Expected.minimizing_path_arcType ∧
  RoundMinimizerSpecs.Expected.antipodal_plane_directionsType

def minor_arcType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    2 ≤ n → IsRound B → ∀ p q : Sphere n, p ≠ q → q ≠ -p →
    ∃ (r : ℝ) (c : ℝ → Phase B.manifold),
      0 < r ∧ r < Real.pi ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q r c ∧
      ∀ S : Set (Sphere n), MinimizingImage (sphereMetric B) p q S ↔
        S = (fun t => (c t).1) '' Icc 0 r

def antipodal_semicirclesType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A},
    2 ≤ n → IsRound B → ∀ (W : Submodule ℝ (E (n + 1))) (p : Sphere n),
    Module.finrank ℝ W = 2 → p.val ∈ W →
    ∃ (e : E (n + 1)) (c₁ c₂ : ℝ → Phase B.manifold),
      e ∈ sphereTangentPlane p ∧ ‖e‖ = 1 ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi c₁ ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi c₂ ∧
      (∀ t, (c₁ t).1.val = Real.cos t • p.val + Real.sin t • e ∧
            (c₂ t).1.val = Real.cos t • p.val + Real.sin t • (-e)) ∧
      let f₁ := fun t => (c₁ t).1
      let f₂ := fun t => (c₂ t).1
      let S₁ := f₁ '' Icc 0 Real.pi
      let S₂ := f₂ '' Icc 0 Real.pi
      S₁ ≠ S₂ ∧ Disjoint (f₁ '' Ioo 0 Real.pi) (f₂ '' Ioo 0 Real.pi) ∧
      ∀ S : Set (Sphere n), MinimizingImage (sphereMetric B) p (-p) S ∧
        S ⊆ {z | z.val ∈ W} ↔ S = S₁ ∨ S = S₂

def projectivePoint_bijectiveType : Prop :=
  ∀ n : ℕ, Function.Bijective (projectivePoint n)

def distanceType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    2 ≤ n → IsRound B → IsSignCover B Q g → ∀ p q : Sphere n,
    lengthDistance g (sphereSignProjection p) (sphereSignProjection q) =
      Real.arccos |sphereDot p.val q.val|

def line_iffType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    IsRound B → IsSignCover B Q g →
    ∀ K : Connection (tangentBundle Q), IsLeviCivita g K → ∀ L : Set (SphereSignQuotient n),
    IsGeodesicLine g K L ↔ ∃ W : Submodule ℝ (E (n + 1)),
      ProjectiveSpec.IsLine W ∧ projectivePoint n '' L = ProjectiveSpec.pointSet W

def unique_lineType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    IsRound B → IsSignCover B Q g →
    ∀ K : Connection (tangentBundle Q), IsLeviCivita g K →
    ∀ x y : SphereSignQuotient n, x ≠ y →
      ∃! L : Set (SphereSignQuotient n), IsGeodesicLine g K L ∧ x ∈ L ∧ y ∈ L

def orthogonal_arcsType : Prop :=
  ∀ ⦃n : ℕ⦄ {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    2 ≤ n → IsRound B → IsSignCover B Q g →
    ∀ K : Connection (tangentBundle Q), IsLeviCivita g K →
    ∀ p q : Sphere n, sphereDot p.val q.val = 0 →
    let x := sphereSignProjection p
    let y := sphereSignProjection q
    let r := Real.pi / 2
    ∃ (L : Set (SphereSignQuotient n)) (c₁ c₂ : ℝ → Phase Q),
      IsGeodesicLine g K L ∧ x ∈ L ∧ y ∈ L ∧
      IsUnitSpeedMinimizingSegment g K x y r c₁ ∧ IsUnitSpeedMinimizingSegment g K x y r c₂ ∧
      let f₁ := fun t => (c₁ t).1
      let f₂ := fun t => (c₂ t).1
      let S₁ := f₁ '' Icc 0 r
      let S₂ := f₂ '' Icc 0 r
      S₁ ⊆ L ∧ S₂ ⊆ L ∧ S₁ ≠ S₂ ∧
      Disjoint (f₁ '' Ioo 0 r) (f₂ '' Ioo 0 r) ∧
      ∀ S, MinimizingImage g x y S ↔ S = S₁ ∨ S = S₂

end Expected
end JointGeometry.EllipticSpecs
