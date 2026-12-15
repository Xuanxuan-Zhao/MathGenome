import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HEndpointSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HRayProduct

/-! The endpoint map's fibers form a closed relation on pairs of stopped paths. -/

namespace Geo05.EndpointSpace

open Set Metric
open SegmentSpec (ArcInterval)
open StoppedPathSpec (Time)
open StoppedPath (length curve toSegment)

universe u

variable {X : Type u} [MetricSpace X] {o : X} {τ : ℝ}

private theorem finite_length_eq {p q : StoppedPath.Finite o}
    (h : StoppedPath.endpoint p = StoppedPath.endpoint q) :
    length p.val = length q.val := by
  apply (ENNReal.toReal_eq_toReal_iff' p.property q.property).mp
  rw [← StoppedPath.dist_endpoint p, ← StoppedPath.dist_endpoint q, h]

private theorem finite_dist_le (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ)
    {p q : StoppedPath.Finite o} (he : StoppedPath.endpoint p = StoppedPath.endpoint q)
    (t : Time) : dist (curve p.val t) (curve q.val t) ≤ τ := by
  by_cases ht : t.val ≤ (length p.val).toReal
  · let s : ArcInterval o (StoppedPath.endpoint p) :=
      ⟨t.val, t.property, ht.trans_eq (StoppedPath.dist_endpoint p).symm⟩
    let r : ArcInterval o (StoppedPath.endpoint q) :=
      ⟨t.val, t.property, by rwa [← he, StoppedPath.dist_endpoint p]⟩
    have hprod : t.val ≤ gromovProduct o (StoppedPath.endpoint p) (StoppedPath.endpoint q) := by
      rwa [← he, gromovProduct_self, StoppedPath.dist_endpoint p]
    exact ((uniformTripodFiberBound_iff hG τ).mp hτ).2
      o (StoppedPath.endpoint p) (StoppedPath.endpoint q) (toSegment p) (toSegment q) s r rfl hprod
  · have hp := le_of_not_ge ht
    have hq := (congrArg ENNReal.toReal (finite_length_eq he)).symm.le.trans hp
    rw [StoppedPath.apply_eq_endpoint_of_le p t hp,
      StoppedPath.apply_eq_endpoint_of_le q t hq, he, dist_self]
    exact hτ.1

/-- Representatives have the same endpoint exactly when the three displayed
closed conditions on their lengths and evaluations hold. -/
theorem endpoint_eq_iff (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ)
    (p q : StoppedPath o) :
    endpoint p = endpoint q ↔
      p.length = q.length ∧
      (∀ t : Time, dist (p.curve t) (q.curve t) ≤ τ) ∧
      (∀ t : Time, ENNReal.ofReal t.val ≤ p.length ∨ p.curve t = q.curve t) := by
  by_cases hp : p.length = ⊤ <;> by_cases hq : q.length = ⊤
  · rw [endpoint_infinite (⟨p, hp⟩ : StoppedPath.Infinite o),
      endpoint_infinite (⟨q, hq⟩ : StoppedPath.Infinite o)]
    have hcompare := rayAsymptotic_iff_equalTime_dist_le hG hτ
      (StoppedPath.toRay ⟨p, hp⟩) (StoppedPath.toRay ⟨q, hq⟩)
    constructor
    · intro h
      have hr := (RayBoundary.ofRay_eq_iff _ _).mp
        (EndpointSpaceSpec.EndpointSpace.ofBoundary.inj h)
      exact ⟨hp.trans hq.symm, hcompare.mp hr, fun _ => Or.inl (hp.symm ▸ le_top)⟩
    · intro h
      exact congrArg ofBoundary ((RayBoundary.ofRay_eq_iff _ _).mpr (hcompare.mpr h.2.1))
  · rw [endpoint_infinite (⟨p, hp⟩ : StoppedPath.Infinite o),
      endpoint_finite (⟨q, hq⟩ : StoppedPath.Finite o)]
    constructor
    · intro h
      cases h
    · exact fun h => (hq (h.1.symm.trans hp)).elim
  · rw [endpoint_finite (⟨p, hp⟩ : StoppedPath.Finite o),
      endpoint_infinite (⟨q, hq⟩ : StoppedPath.Infinite o)]
    constructor
    · intro h
      cases h
    · exact fun h => (hp (h.1.trans hq)).elim
  · let a : StoppedPath.Finite o := ⟨p, hp⟩
    let b : StoppedPath.Finite o := ⟨q, hq⟩
    rw [endpoint_finite a, endpoint_finite b]
    simp only [ofPoint, EndpointSpaceSpec.EndpointSpace.ofPoint.injEq]
    constructor
    · intro he
      have hl : p.length = q.length := finite_length_eq he
      refine ⟨hl, finite_dist_le hG hτ he, fun t => Classical.or_iff_not_imp_left.mpr fun ht => ?_⟩
      have ht' : p.length.toReal ≤ t.val :=
        (ENNReal.le_ofReal_iff_toReal_le hp t.property).mp (le_of_not_ge ht)
      exact (StoppedPath.apply_eq_endpoint_of_le a t ht').trans
        (he.trans (StoppedPath.apply_eq_endpoint_of_le b t (hl ▸ ht')).symm)
    · rintro ⟨hl, _, he⟩
      let t : Time := ⟨p.length.toReal + 1, add_nonneg ENNReal.toReal_nonneg zero_le_one⟩
      have ht : p.length.toReal < t.val := lt_add_of_pos_right _ zero_lt_one
      have ht' : p.length < ENNReal.ofReal t.val := by
        rw [lt_iff_not_ge, ENNReal.ofReal_le_iff_le_toReal hp]
        exact not_le_of_gt ht
      exact (StoppedPath.apply_eq_endpoint_of_le a t ht.le).symm.trans
        (((he t).resolve_left (not_le_of_gt ht')).trans
          (StoppedPath.apply_eq_endpoint_of_le b t (hl ▸ ht.le)))

/-- Equality of endpoints is closed in the product of the stopped-path spaces. -/
theorem isClosed_endpointRelation (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ) :
    IsClosed {pq : StoppedPath o × StoppedPath o | endpoint pq.1 = endpoint pq.2} := by
  have hl : Continuous (StoppedPath.length (o := o)) :=
    continuous_fst.comp continuous_subtype_val
  have he (t : Time) : Continuous (fun p : StoppedPath o => p.curve t) :=
    (continuous_snd.comp continuous_subtype_val).eval_const t
  have hset :
      {pq : StoppedPath o × StoppedPath o | endpoint pq.1 = endpoint pq.2} =
        {pq | pq.1.length = pq.2.length} ∩
        (⋂ t : Time, {pq | dist (pq.1.curve t) (pq.2.curve t) ≤ τ}) ∩
        (⋂ t : Time, {pq | ENNReal.ofReal t.val ≤ pq.1.length} ∪
          {pq | pq.1.curve t = pq.2.curve t}) := by
    ext pq
    simp only [mem_ofPred_eq, endpoint_eq_iff hG hτ, mem_inter_iff, mem_iInter, mem_union]
    exact and_assoc.symm
  rw [hset]
  exact ((isClosed_eq (hl.comp continuous_fst) (hl.comp continuous_snd)).inter
    (isClosed_iInter fun t =>
      isClosed_le (((he t).comp continuous_fst).dist ((he t).comp continuous_snd))
        continuous_const)).inter
    (isClosed_iInter fun t =>
      (isClosed_le continuous_const (hl.comp continuous_fst)).union
        (isClosed_eq ((he t).comp continuous_fst) ((he t).comp continuous_snd)))

end Geo05.EndpointSpace
