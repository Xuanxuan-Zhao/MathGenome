import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafContinuation
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductMetric

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.JointMap

open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LeafData
open _root_.Geo0701.Specs.UniversalDeck (projection)
open P202Specs.Topology (SubgroupCover)
open P202.MetricData P202.ConnectionData P202.CompletenessData P202.KillingHopfData
open P202.ExponentialJacobiData (castTangent)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue riemannianGeodesicFamilyValue)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.LeafContinuation (MarkedLeaf)
open Specs.Geo0702.Holonomy.LeafShift (geodesicEnd)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath HasLocalSmoothTransportFrames)
open Specs.Geo0702.Core.TransportData (basedTransportValue)

universe u

attribute [local instance] leafTopology

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {E : SmoothSubbundle (tangentBundle S) k} {F : SmoothSubbundle (tangentBundle S) l}
    {A D : Set (ModelChart n .euclidean M)} {p : M}

variable (R : MarkedLeaf g F D p)
    (first : (y : leafSet D l p) → MarkedLeaf g E A y.val)

abbrev ShiftFamily :=
  ∀ {x y : leafSet D l p}, Path.Homotopic.Quotient x y → (first x).Space ≃ₜ (first y).Space

/-- The continuation data on path classes, with the marked differential
specified by ambient parallel transport. -/
structure IsContinuation (B : ShiftFamily first) : Prop where
  mark : ∀ {x y} (c : Path.Homotopic.Quotient x y), B c (first x).mark = (first y).mark
  isometry : ∀ {x y} (c : Path.Homotopic.Quotient x y),
    IsRiemannianIsometry (first x).coverMetric (first y).coverMetric (B c)
  refl : ∀ x, B (.refl x) = Homeomorph.refl _
  trans : ∀ {x y z} (c : Path.Homotopic.Quotient x y) (d : Path.Homotopic.Quotient y z),
    B (c.trans d) = (B c).trans (B d)
  markedTransport : ∀ {x y : leafSet D l p} {a b : ℝ} (β : BasedPath R.leaf a b x y)
    (γ : BasedPath S a b x.val y.val), IsImagePath Subtype.val β γ →
    ∀ w : TangentSpace (first x).cover (first x).mark,
      (first y).tangentAtMark
          (castTangent (first y).cover (mark (.mk β.toPath))
            (differential (first x).cover (first y).cover (B (.mk β.toPath))
              (isometry (.mk β.toPath)).1.1.1 (first x).mark w)) =
        basedTransportValue (leviCivitaConnectionValue g) γ ((first x).tangentAtMark w)

/-- Apply the continuation along the path class representing the second
coordinate, then project the resulting first-leaf cover to the ambient manifold. -/
def IsJointMap (B : ShiftFamily first)
    (f : (first R.point).Space × R.Space → M) : Prop :=
  ∀ {y : leafSet D l p} (c : Path.Homotopic.Quotient R.point y) (a : (first R.point).Space),
    f (a, SubgroupCover.mkClass ⊥ c) = (first y).ambient (B c a)

/-- Transport on the first-leaf cover is the transport along any of its
piecewise smooth representatives, in either the intrinsic or ambient notation. -/
def RepresentsTransport (L : MarkedLeaf g E A p)
    (P : (a : L.Space) → F.fiber L.point.val ≃ₗ[ℝ] F.fiber (L.ambient a)) : Prop :=
  ∀ {y : leafSet A k p} {s t : ℝ} (α : BasedPath L.leaf s t L.point y)
    (γ : BasedPath S s t L.point.val y.val), IsImagePath Subtype.val α γ →
    ∀ w, (P (SubgroupCover.mk ⊥ α.toPath) w).val =
      basedTransportValue (leviCivitaConnectionValue g) γ w.val

/-- Joint regularity and the two partial differentials in the intrinsic
covering structures. The second continuation formula is expressed using
geodesics of the second covering metric, whose initial velocities identify
with the second distribution by the ambient projection. -/
def JointMapStatement : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), LengthMetricComplete g →
    ∀ (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
      IsOrthogonalSplitting g E F →
      IsParallelSubbundle (leviCivitaConnectionValue g) E →
      IsParallelSubbundle (leviCivitaConnectionValue g) F →
    ∀ (A D : Set (ModelChart n .euclidean M)),
      IsCountableAdaptedAtlas (tangentDistribution E) A →
      IsCountableAdaptedAtlas (tangentDistribution F) D →
    ∀ (p : M) (R : MarkedLeaf g F D p)
      (first : (y : leafSet D l p) → MarkedLeaf g E A y.val),
    ∀ (B : ShiftFamily first), IsContinuation R first B →
    ∀ (T : SmoothManifold (k + l) .euclidean ((first R.point).Space × R.Space))
      (hT : IsOrdinaryProduct (first R.point).cover R.cover T)
      (G : RiemannianMetric T), HasProductPairing hT (first R.point).coverMetric R.coverMetric G →
    ∃ (f : (first R.point).Space × R.Space → M), IsJointMap R first B f ∧
      ∃ hf : IsLocalIsometry G g f,
      (∀ a, f (a, R.mark) = (first R.point).ambient a) ∧
      (∀ b, f ((first R.point).mark, b) = R.ambient b) ∧
      ∀ {y : leafSet D l p} (c : Path.Homotopic.Quotient R.point y),
        let b := SubgroupCover.mkClass ⊥ c
        let L := first y
        let z := L.ambient ∘ B c
        let D₂ := differential R.cover S R.ambient R.ambient_smooth b
        ∃ (hz : IsSmoothMap (first R.point).cover S z)
          (Q : (d : L.Space) → F.fiber L.point.val ≃ₗ[ℝ] F.fiber (L.ambient d)),
          HasLocalSmoothTransportFrames F Subtype.val L.cover Q ∧
          RepresentsTransport L Q ∧
          ∃ hD₂ : LinearMap.range D₂ = F.fiber y.val,
          ∀ a,
            ∃ (h₁ : IsSmoothMap (first R.point).cover T (fun a' => (a', b)))
              (h₂ : IsSmoothMap R.cover T (fun b' => (a, b')))
              (e : f (a, b) = z a),
              let J₁ := differential (first R.point).cover T _ h₁ a
              let J₂ := differential R.cover T _ h₂ b
              let df := differential T S f hf.1.1 (a, b)
              LinearMap.range (df.comp J₁) = E.fiber (f (a, b)) ∧
              LinearMap.range (df.comp J₂) = F.fiber (f (a, b)) ∧
              (∀ v, castTangent S e (df (J₁ v)) = differential _ S z hz a v) ∧
              ∀ w : TangentSpace R.cover b,
                let v : F.fiber L.point.val :=
                  ⟨castTangent S L.point_val.symm (D₂ w), by
                    exact Eq.rec (motive := fun q h => castTangent S h (D₂ w) ∈ F.fiber q)
                      (hD₂ ▸ LinearMap.mem_range_self D₂ w) L.point_val.symm⟩
                castTangent S e (df (J₂ w)) = (Q (B c a) v).val ∧
                  f (a, geodesicEnd R.coverMetric b w) = geodesicEnd g (z a) (Q (B c a) v).val

end Specs.Geo0702.Holonomy.JointMap
