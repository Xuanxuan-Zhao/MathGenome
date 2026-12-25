import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_HyperbolicModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PoincareBall
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_UpperGeodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace JointGeometry.C05_04

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.LeviCivitaData P202.MetricData
open P202.HyperboloidData (spatialDot)
open P202.Geometry.ModelPolarDomains.MetricTransport
open SpaceFormSpecs Set
open C05_04Specs

private theorem isLocalIsometry {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} (d : MetricDiffeomorph g h) :
    IsLocalIsometry g h d.diffeomorph.toEquiv := by
  let e := d.diffeomorph.toEquiv
  refine ⟨⟨d.diffeomorph.contDiff_toFun, fun p =>
    ⟨e.symm, d.diffeomorph.contDiff_invFun (e p), e.symm_apply_apply p,
      Filter.Eventually.of_forall e.symm_apply_apply, Filter.Eventually.of_forall e.apply_symm_apply⟩⟩,
    d.linear, d.linear_spec, d.preserves⟩

private theorem geodesicLine_image {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {C : Connection (tangentBundle S)} {K : Connection (tangentBundle T)}
    (hC : IsLeviCivita g C) (hK : IsLeviCivita h K) (d : MetricDiffeomorph g h)
    {L : Set M} (hL : IsGeodesicLine g C L) :
    IsGeodesicLine h K (d.diffeomorph.toEquiv '' L) := by
  obtain ⟨q, hq, rfl⟩ := hL
  let e := d.diffeomorph.toEquiv
  let hi := isLocalIsometry d
  let E := SmoothManifolds.differential S T e hi.1.1
  have hE (p : M) : E p = d.linear p :=
    (SmoothManifolds.differential_exists S T e hi.1.1 p).unique
      (SmoothManifolds.differential_spec S T e hi.1.1 p) (d.linear_spec p)
  refine ⟨P202.Geometry.CompleteLocalIsometry.mapPhase g h e hi q, ⟨hK, ?_, ?_⟩, ?_⟩
  · exact P202.Geometry.CompleteLocalIsometry.localIsometry_geodesic g h e hi C K hC hK hq.2.1
  · intro t ht
    change pairing h (e (q t).1) (E (q t).1 (q t).2) (E (q t).1 (q t).2) = 1
    rw [hE, d.preserves]
    exact hq.2.2 t ht
  · exact (Set.range_comp' e (fun t => (q t).1)).symm

private theorem halfPlaneGeodesics
    {S : SmoothManifold 2 .euclidean (Hyperboloid 2)} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {H : P202.HalfSpaceData.HalfSpaceModel 1 1}
    (hc : P202.ModelPolarData.HasProjectionChart S) (hg : IsInducedHyperboloidMetric g)
    (hC : IsLeviCivita g C) (d : MetricDiffeomorph H.metric g)
    (hd : ∀ q, (d.diffeomorph.toEquiv q).val = UpperHalfSpaceSpecs.forward q.val) :
    HalfPlaneGeodesics H := by
  obtain ⟨K, hK, _⟩ := P202.Geometry.LeviCivita.exists_unique H.metric
  refine ⟨K, hK, fun L => ?_⟩
  let e := d.diffeomorph.toEquiv
  have hclass := UpperGeodesics.geodesicLine_image_iff hc hg hC e hd L
  refine ⟨fun h => hclass.mp (geodesicLine_image hK hC d h), fun h => ?_⟩
  have hrev := geodesicLine_image hC hK d.symm (hclass.mpr h)
  change IsGeodesicLine H.metric K (e.symm '' (e '' L)) at hrev
  simpa only [Set.image_image, Equiv.symm_apply_apply, Set.image_id'] using hrev

private theorem halfToBall_formula {m : ℕ} (q : P202.HalfSpaceData.HalfSpace m) :
    PoincareBallSpecs.fromHyperboloid (UpperHalfSpaceSpecs.forward q.val) = halfToBall q := by
  have hv : 0 < q.val.2 := q.property
  have hden : 0 < spatialDot q.val.1 q.val.1 + (q.val.2 + 1)^2 := by
    unfold spatialDot
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by positivity)
  have htime :
      (1 + spatialDot q.val.1 q.val.1 + q.val.2^2) / (2 * q.val.2) + 1 =
        (spatialDot q.val.1 q.val.1 + (q.val.2 + 1)^2) / (2 * q.val.2) := by
    field_simp [ne_of_gt hv]
    ring
  unfold PoincareBallSpecs.fromHyperboloid UpperHalfSpaceSpecs.forward halfToBall
  dsimp only
  rw [htime, inv_div]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  all_goals
    simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, Fin.snoc_castSucc]
    field_simp [ne_of_gt hv, ne_of_gt hden]

/-- The same induced hyperbolic metric realizes both model isometries. -/
theorem models : modelsType := by
  intro m hm
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨S, ⟨cH, hmem, hsource, htarget, hproj, _⟩, g, C, hg, hC, _, hpos,
    ⟨R, hR, hcurv, _⟩, _⟩ := HyperbolicModel.model_exists (m + 1) hn
  have hc : P202.ModelPolarData.HasProjectionChart S := ⟨cH, hmem, hsource, htarget, hproj⟩
  obtain ⟨B, b, c, hcmem, hcsource, hctarget, hcproj, A, hA, hb,
    db, hdb, hdbinv, Jb, hJb, hMb, _, hDb⟩ :=
    PoincareBall.intrinsicIsometry (m + 1) hn S g hc hg
  obtain ⟨H, dh, hdh, hdhinv, hH, ⟨Jh, hJh, hMh⟩, hDh⟩ :=
    UpperHalfSpace.intrinsicIsometry m hm S g hc hg
  refine ⟨S, g, C, hc, hg, hC, hpos, ⟨R, hR, hcurv⟩,
    LorentzDistance.geodesicLine_iff hc hg hC, LorentzDistance.distance_eq hc hg hC,
    B, b, c, hcmem, hcsource, hctarget, hcproj, A, hA, hb,
    db, hdb, hdbinv, ⟨Jb, hJb, hMb⟩, hDb,
    H, dh, hdh, hdhinv, hH, ⟨Jh, hJh, hMh⟩, hDh, ?_, ?_⟩
  · intro q
    rw [hdbinv, hdh]
    exact halfToBall_formula q
  · intro hm1
    subst m
    exact halfPlaneGeodesics hc hg hC ⟨dh, Jh, hJh, hMh⟩ hdh

end JointGeometry.C05_04
