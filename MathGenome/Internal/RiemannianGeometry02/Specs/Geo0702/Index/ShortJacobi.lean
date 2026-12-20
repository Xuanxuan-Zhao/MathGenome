import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.ParallelReduction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexParts

set_option autoImplicit false

namespace Specs.Geo0702.Index.ShortJacobi

open Set
open scoped ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.ConnectionData P202.CurvatureData P202.GeodesicData P202.LeviCivitaData
  P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ParallelReduction

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
  {a b : ℝ}

/-- Restriction of the positions and velocities to a nondegenerate subinterval. -/
def subsegment (γ : Segment C a b) {l r : ℝ} (hlr : l < r) (h : Icc l r ⊆ Icc a b) :
    Segment C l r where
  ordered := hlr
  phase t := γ.phase ⟨t, h t.property⟩
  extends_geodesic := by
    obtain ⟨I, q, H, hq, he⟩ := γ.extends_geodesic
    exact ⟨I, q, h.trans H, hq, fun t => he ⟨t, h t.property⟩⟩

def PositiveFixedIndex (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) : Prop :=
  ∀ V : fixedEndpoints γ (piecewiseSmoothFields γ), V ≠ 0 →
    0 < fixedIndexForm g R γ ⊤ (by simp) V V

/-- The same length bound works for every subinterval of the compact segment. -/
def UniformPositivity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b),
    ∃ h > (0 : ℝ), ∀ {l r : ℝ} (hlr : l < r) (hs : Icc l r ⊆ Icc a b),
      r - l ≤ h → PositiveFixedIndex g R (subsegment γ hlr hs)

/-- Positive index form gives nonconjugacy and linear Jacobi interpolation. -/
def EndpointInterpolation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b), PositiveFixedIndex g R γ →
      (∀ J : fixedEndpoints γ (jacobiFields γ R), J = 0) ∧
      ∃ e : jacobiFields γ R ≃ₗ[ℝ]
        (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.right).1),
        ∀ J, e J = (J.val γ.left, J.val γ.right)

/-- The interpolant, in a fixed parallel orthonormal frame, has a smooth
extension jointly in field time, moving right endpoint, and endpoint data. -/
def SmoothInterpolation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
      (hq : IsGeodesicOn S C I.carrier q) {l r : ℝ} (hlr : l < r) (hs : Icc l r ⊆ I.carrier),
      (∀ J : fixedEndpoints (restrictSegmentValue C I q hq hlr hs)
        (jacobiFields (restrictSegmentValue C I q hq hlr hs) R), J = 0) →
      ∃ (F : Frame g C I q) (O : Set ℝ), IsOpen O ∧ r ∈ O ∧
        (∀ r' ∈ O, l < r' ∧ Icc l r' ⊆ I.carrier) ∧
        ∃ U : ℝ → ℝ → (Euclidean n × Euclidean n) → Euclidean n,
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Euclidean n × Euclidean n) =>
            U z.1 z.2.1 z.2.2) (I.carrier ×ˢ O ×ˢ univ) ∧
          ∀ r' ∈ O, ∀ (hlr' : l < r') (hs' : Icc l r' ⊆ I.carrier)
            (x y : Euclidean n),
            let γ := restrictSegmentValue C I q hq hlr' hs'
            ∃ J : jacobiFields γ R,
              J.val γ.left = F.atTime l x ∧ J.val γ.right = F.atTime r' y ∧
              (∀ t : Icc l r', J.val t = F.atTime t (U t r' (x, y))) ∧
              ∀ K : jacobiFields γ R,
                K.val γ.left = F.atTime l x → K.val γ.right = F.atTime r' y → K = J

end Specs.Geo0702.Index.ShortJacobi
