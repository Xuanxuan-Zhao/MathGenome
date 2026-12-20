import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0104
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricGeodesicCompleteness

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.PartnerData

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveData P202.MetricData P202.CurvatureData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Core.TransportData (fiberCastValue)

universe u v

variable {n m l : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

/-- A linear equivalence of the actual tangent fibers preserving their metric pairings. -/
def TangentIsometry (g : RiemannianMetric S) (h : RiemannianMetric T) (p : M) (q : N) :=
  { A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T q //
    ∀ X Y, pairing h q (A X) (A Y) = pairing g p X Y }

namespace TangentIsometry

def refl (g : RiemannianMetric S) (p : M) : TangentIsometry g g p p :=
  ⟨LinearEquiv.refl ℝ _, fun _ _ => rfl⟩

def symm {p : M} {q : N} (A : TangentIsometry g h p q) : TangentIsometry h g q p :=
  ⟨A.val.symm, fun X Y => by
    have he := A.property (A.val.symm X) (A.val.symm Y)
    simpa only [LinearEquiv.apply_symm_apply] using he.symm⟩

def trans {L : Type*} [TopologicalSpace L] {U : SmoothManifold l .euclidean L}
    {k : RiemannianMetric U} {p : M} {q : N} {r : L}
    (A : TangentIsometry g h p q) (B : TangentIsometry h k q r) :
    TangentIsometry g k p r :=
  ⟨A.val.trans B.val, fun X Y => (B.property (A.val X) (A.val Y)).trans (A.property X Y)⟩

def reindex {p p' : M} {q q' : N} (A : TangentIsometry g h p q)
    (hp : p = p') (hq : q = q') : TangentIsometry g h p' q' := by
  subst p'
  subst q'
  exact A

end TangentIsometry

private theorem phase_on {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) (t : Icc a b) : γ.phaseRepresentative t = γ.phase t :=
  congrArg γ.phase (projIcc_of_mem γ.ordered.le t.property)

private theorem segment_regular {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) :
    CoordinateC1On S (fun s => (γ.phaseRepresentative s).1) (Icc a b) := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hbase : ∀ s ∈ Icc a b, (γ.phaseRepresentative s).1 = (q s).1 :=
    fun s hs => congrArg Sigma.fst ((phase_on γ ⟨s, hs⟩).trans (heq ⟨s, hs⟩).symm)
  intro t ht
  obtain ⟨e, he, hp, f, hf, hft, hevent⟩ :=
    P202.Geometry.MetricGeodesicCompleteness.geodesic_coordinateC1 C I q hq t (hsub ht)
  have hpt : (γ.phaseRepresentative t).1 ∈ e.source := by
    rw [hbase t ht]
    exact hp
  refine ⟨e, he, hpt, f, hf, ?_, ?_⟩
  · exact hft.trans (congrArg (fun z => (e z).val) (hbase t ht).symm)
  · refine EventuallyEq.trans ?_ (hevent.filter_mono (nhdsWithin_mono t hsub))
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hbase s hs]

/-- The position of an affine segment, with its one-piece partition. -/
def segmentCurveValue {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) : PiecewiseC1Curve S a b where
  ordered := γ.ordered.le
  toFun := fun t => (γ.phaseRepresentative t).1
  continuousOn := by
    obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
    apply ContinuousOn.congr
      (fun t ht => ((hq t (hsub ht)).1.1).mono (subset_univ _))
    intro t ht
    exact congrArg Sigma.fst ((phase_on γ ⟨t, ht⟩).trans (heq ⟨t, ht⟩).symm)
  pieces := 1
  node := ![a, b]
  monotone_node := by
    have hab := γ.ordered.le
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  first_node := rfl
  last_node := rfl
  regular := by
    intro i
    fin_cases i
    exact segment_regular γ

theorem segmentCurve_apply {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) (t : Icc a b) : segmentCurveValue γ t = (γ.phase t).1 :=
  congrArg Sigma.fst (phase_on γ t)

private def curveTransport (g : RiemannianMetric S) {a b : ℝ}
    (c : PiecewiseC1Curve S a b) (s t : Icc a b) :
    TangentIsometry g g (c s) (c t) := by
  let C := leviCivitaConnectionValue g
  have hlinear := Geo0701.C0104.transport_linear C c s t
  have hinverse := Geo0701.C0104.transport_inverse C c s t
  let P : TangentSpace S (c s) ≃ₗ[ℝ] TangentSpace S (c t) :=
    { toFun := P202.ParallelData.transport C c s t
      invFun := P202.ParallelData.transport C c t s
      left_inv := hinverse.1
      right_inv := hinverse.2
      map_add' := hlinear.1
      map_smul' := hlinear.2 }
  exact ⟨P, fun X Y => Geo0701.C0104.transport_isometry C g
    (Classical.choose_spec (Geo0701.C0103.exists_unique g).exists).2 c s t X Y⟩

/-- Parallel transport on a segment, with time arguments in either order. -/
def segmentTransportValue (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnectionValue g) a b) (s t : Icc a b) :
    TangentIsometry g g (γ.phase s).1 (γ.phase t).1 :=
  (curveTransport g (segmentCurveValue γ) s t).reindex
    (segmentCurve_apply γ s) (segmentCurve_apply γ t)

/-- Parallel transport from the first point to the indicated break, computed
by composing the actual segment transports in traversal order. -/
def prefixTransportValue (g : RiemannianMetric S)
    (γ : Broken (leviCivitaConnectionValue g)) (j : Fin (γ.pieces + 1)) :
    TangentIsometry g g (γ.point 0) (γ.point j) :=
  Fin.induction (motive := fun i => TangentIsometry g g (γ.point 0) (γ.point i))
    (TangentIsometry.refl g (γ.point 0))
    (fun i P => P.trans ((segmentTransportValue g (γ.segment i)
      (γ.segment i).left (γ.segment i).right).reindex (γ.starts i) (γ.finishes i))) j

/-- The initial velocity of piece `i` expressed in the fiber at its marked break. -/
def breakVelocityValue {C : Connection (tangentBundle S)} (γ : Broken C)
    (i : Fin γ.pieces) : TangentSpace S (γ.point i.castSucc) :=
  fiberCastValue (γ.starts i) ((γ.segment i).phase (γ.segment i).left).2

variable {p : M} {q : N}

/-- The transported initial isometry, with reverse source transport applied first. -/
def transportedIsometryValue (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnectionValue g)) (δ : Broken (leviCivitaConnectionValue h))
    (hp : γ.point 0 = p) (hq : δ.point 0 = q)
    (i : Fin (γ.pieces + 1)) (j : Fin (δ.pieces + 1)) :
    TangentIsometry g h (γ.point i) (δ.point j) :=
  ((prefixTransportValue g γ i).symm.trans (I.reindex hp.symm hq.symm)).trans
    (prefixTransportValue h δ j)

/-- Partner paths start at the marked points, share every break time, and
match initial velocities through the isometry transported to each break. -/
structure IsGeodesicPartner (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnectionValue g)) (δ : Broken (leviCivitaConnectionValue h)) : Prop where
  source_start : γ.point 0 = p
  target_start : δ.point 0 = q
  pieces_eq : γ.pieces = δ.pieces
  nodes_eq : ∀ j, γ.node j = δ.node (j.cast (congrArg Nat.succ pieces_eq))
  velocities : ∀ i : Fin γ.pieces,
    let j := i.cast pieces_eq
    (transportedIsometryValue I γ δ source_start target_start i.castSucc j.castSucc).val
      (breakVelocityValue γ i) = breakVelocityValue δ j

/-- The pair `(y,A)` over `x` is the terminal data of a broken geodesic
from the marked point and its partner. Zero pieces are allowed. -/
def Attainable (I : TangentIsometry g h p q) (x : M) (y : N)
    (A : TangentIsometry g h x y) : Prop :=
  ∃ (γ : Broken (leviCivitaConnectionValue g)) (δ : Broken (leviCivitaConnectionValue h))
    (hpartner : IsGeodesicPartner I γ δ)
    (hx : γ.point (Fin.last γ.pieces) = x) (hy : δ.point (Fin.last δ.pieces) = y),
    (transportedIsometryValue I γ δ hpartner.source_start hpartner.target_start
      (Fin.last γ.pieces) (Fin.last δ.pieces)).reindex hx hy = A

/-- The curvature of the metric's Levi–Civita connection, in the shared sign convention. -/
def riemannianCurvatureValue (g : RiemannianMetric S) : CurvatureTensor S :=
  Classical.choose (Geo0701.C0201.curvature_and_commutators.{u}.2.1
    (leviCivitaConnectionValue g)).exists

/-- The endpoint curvature hypothesis in the Cartan–Ambrose–Hicks theorem. -/
def AttainableCurvatureAgreement (I : TangentIsometry g h p q) : Prop :=
  ∀ (x : M) (y : N) (A : TangentIsometry g h x y), Attainable I x y A →
    ∀ X Y Z : TangentSpace S x,
      A.val ((riemannianCurvatureValue g).val x X Y Z) =
        (riemannianCurvatureValue h).val y (A.val X) (A.val Y) (A.val Z)

def RiemannianCurvatureSpec : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S),
    RepresentsCurvature (leviCivitaConnectionValue g) (riemannianCurvatureValue g)

def AttainableInitial : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}
    (I : TangentIsometry g h p q), Attainable I p q I

def SegmentTransportApply : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnectionValue g) a b) (s t : Icc a b)
    (X : TangentSpace S (γ.phase s).1),
    (segmentTransportValue g γ s t).val X =
      fiberCastValue (segmentCurve_apply γ t)
        (P202.ParallelData.transport (leviCivitaConnectionValue g) (segmentCurveValue γ) s t
          (fiberCastValue (segmentCurve_apply γ s).symm X))

def TangentIsometryType := type_of% (@TangentIsometry.{u, v})
def TangentIsometryReflType := type_of% (@TangentIsometry.refl.{u})
def TangentIsometrySymmType := type_of% (@TangentIsometry.symm.{u, v})
def TangentIsometryTransType := type_of% (@TangentIsometry.trans)
def TangentIsometryReindexType := type_of% (@TangentIsometry.reindex.{u, v})
def SegmentCurveType := type_of% (@segmentCurveValue.{u})
def SegmentTransportType := type_of% (@segmentTransportValue.{u})
def PrefixTransportType := type_of% (@prefixTransportValue.{u})
def BreakVelocityType := type_of% (@breakVelocityValue.{u})
def TransportedIsometryType := type_of% (@transportedIsometryValue.{u, v})
abbrev isGeodesicPartnerValue := @IsGeodesicPartner
def IsGeodesicPartnerType := type_of% (@isGeodesicPartnerValue.{u, v})
def AttainableType := type_of% (@Attainable.{u, v})
def RiemannianCurvatureType := type_of% (@riemannianCurvatureValue.{u})
def AttainableCurvatureAgreementType := type_of% (@AttainableCurvatureAgreement.{u, v})

end Specs.Geo0702.Holonomy.PartnerData
