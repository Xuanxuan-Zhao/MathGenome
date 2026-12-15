import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactEndpoint
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HOpenDense

/-! The original space is open and dense in the pointed compactification. -/

namespace Geo05.EndpointSpace

open Filter Set Topology TopologicalSpace
open StoppedPathSpec (Time zeroTime)

universe u

variable {X : Type u} [MetricSpace X] {o : X} {τ : ℝ}

theorem preimage_range_ofPoint (o : X) :
    endpoint ⁻¹' range (ofPoint (o := o)) =
      {p : StoppedPath o | p.length ≠ ⊤} := by
  ext p
  by_cases hp : p.length = ⊤
  · rw [mem_preimage, endpoint_infinite (⟨p, hp⟩ : StoppedPath.Infinite o)]
    simp [ofPoint, ofBoundary, hp]
  · rw [mem_preimage, endpoint_finite (⟨p, hp⟩ : StoppedPath.Finite o)]
    exact iff_of_true (mem_range_self _) hp

private theorem continuous_length : Continuous (StoppedPath.length (o := o)) :=
  continuous_fst.comp continuous_subtype_val

private theorem continuous_apply (t : Time) :
    Continuous (fun p : StoppedPath o => p.curve t) :=
  (continuous_snd.comp continuous_subtype_val).eval_const t

private theorem ofPoint_isOpenMap : IsOpenMap (ofPoint (o := o)) := by
  intro U hU
  apply endpoint_isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hpfin : p.length ≠ ⊤ := by
    have h : p ∈ endpoint ⁻¹' range (ofPoint (o := o)) :=
      image_subset_range _ _ hp
    rwa [preimage_range_ofPoint] at h
  let p' : StoppedPath.Finite o := ⟨p, hpfin⟩
  have hpend : StoppedPath.endpoint p' ∈ U := by
    obtain ⟨x, hx, he⟩ := hp
    rw [endpoint_finite p'] at he
    exact (EndpointSpaceSpec.EndpointSpace.ofPoint.inj he) ▸ hx
  let t : Time := ⟨p.length.toReal + 1, add_nonneg ENNReal.toReal_nonneg zero_le_one⟩
  have hpt : p.length < ENNReal.ofReal t.val :=
    (ENNReal.lt_ofReal_iff_toReal_lt hpfin).2 (lt_add_of_pos_right _ zero_lt_one)
  have hv : p.curve t ∈ U :=
    StoppedPath.apply_eq_endpoint_of_le p' t (le_of_lt (lt_add_of_pos_right _ zero_lt_one)) ▸ hpend
  filter_upwards [(isOpen_lt continuous_length continuous_const).mem_nhds hpt,
    (hU.preimage (continuous_apply t)).mem_nhds hv] with q hqt hqU
  have hqfin : q.length ≠ ⊤ := ne_top_of_lt hqt
  let q' : StoppedPath.Finite o := ⟨q, hqfin⟩
  have hqeq : q.curve t = StoppedPath.endpoint q' :=
    StoppedPath.apply_eq_endpoint_of_le q' t
      ((ENNReal.lt_ofReal_iff_toReal_lt hqfin).1 hqt).le
  exact ⟨StoppedPath.endpoint q', hqeq ▸ hqU, (endpoint_finite q').symm⟩

/-- Finite endpoints carry their original topology and form an open subset. -/
theorem ofPoint_isOpenEmbedding [ProperSpace X] {o : X} {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) : IsOpenEmbedding (ofPoint (o := o)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_
    (fun _ _ => EndpointSpaceSpec.EndpointSpace.ofPoint.inj) ofPoint_isOpenMap
  apply continuous_iff_seqContinuous.mpr
  intro x a hx
  classical
  let s (n : ℕ) := Classical.choice (hG o (x n))
  let p (n : ℕ) : StoppedPath o := (StoppedPath.ofSegment (s n)).val
  have hp (n : ℕ) : endpoint (p n) = ofPoint (x n) := endpoint_ofSegment (s n)
  apply (tendsto_iff_subsequence_endpoints hG hτ _ _ p hp).mpr
  intro φ q hφ hq
  have hd : Tendsto (fun n => dist o (x (φ n))) atTop (𝓝 (dist o a)) :=
    ((continuous_const.dist continuous_id).tendsto a).comp (hx.comp hφ.tendsto_atTop)
  have hl : Tendsto (fun n => ENNReal.ofReal (dist o (x (φ n)))) atTop
      (𝓝 (ENNReal.ofReal (dist o a))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hd
  have hqL : q.length = ENNReal.ofReal (dist o a) :=
    tendsto_nhds_unique ((continuous_length.tendsto q).comp hq) hl
  have hqfin : q.length ≠ ⊤ := hqL.trans_ne ENNReal.ofReal_ne_top
  let q' : StoppedPath.Finite o := ⟨q, hqfin⟩
  let t : Time := ⟨dist o a + 1, add_nonneg dist_nonneg zero_le_one⟩
  have ht : dist o a < t.val := lt_add_of_pos_right _ zero_lt_one
  have hqt : q.curve t = StoppedPath.endpoint q' := by
    apply StoppedPath.apply_eq_endpoint_of_le q' t
    change q.length.toReal ≤ t.val
    rw [hqL, ENNReal.toReal_ofReal dist_nonneg]
    exact ht.le
  have hev : Tendsto (fun n => (p (φ n)).curve t) atTop (𝓝 (q.curve t)) :=
    ((continuous_apply t).tendsto q).comp hq
  have heq : ∀ᶠ n in atTop, (p (φ n)).curve t = x (φ n) := by
    filter_upwards [hd.eventually (gt_mem_nhds ht)] with n hn
    rw [StoppedPath.apply_eq_endpoint_of_le (StoppedPath.ofSegment (s (φ n))) t,
      StoppedPath.endpoint_ofSegment]
    change (ENNReal.ofReal (dist o (x (φ n)))).toReal ≤ t.val
    rw [ENNReal.toReal_ofReal dist_nonneg]
    exact hn.le
  have he : q.curve t = a :=
    tendsto_nhds_unique hev ((hx.comp hφ.tendsto_atTop).congr' (heq.mono fun _ hn => hn.symm))
  rw [endpoint_finite q', ← hqt, he]

private theorem dist_ray (r : GeodesicRay o) (t : Time) :
    dist o (r.val t) = t.val := by
  calc
    dist o (r.val t) = dist (r.val zeroTime) (r.val t) :=
      congrArg (fun x => dist x (r.val t)) r.property.2.symm
    _ = dist zeroTime t := r.property.1.dist_eq _ _
    _ = t.val := by
      change |(0 : ℝ) - t.val| = t.val
      rw [zero_sub, abs_neg, abs_of_nonneg t.property]

private def raySegment (r : GeodesicRay o) (t : Time) : UnitSegment o (r.val t) := by
  refine ⟨fun s => r.val ⟨s.val, s.property.1⟩, ?_, r.property.2, ?_⟩
  · exact r.property.1.comp (isometry_iff_dist_eq.mpr fun _ _ => rfl)
  · exact congrArg r.val (Subtype.ext (dist_ray r t))

/-- As arclength tends to infinity, points on a ray converge to its class. -/
theorem tendsto_ofPoint_ray (r : GeodesicRay o) :
    Tendsto (fun t => ofPoint (r.val t)) atTop (𝓝 (ofBoundary (RayBoundary.ofRay r))) := by
  let p (t : Time) : StoppedPath o := (StoppedPath.ofSegment (raySegment r t)).val
  let q : StoppedPath o := (StoppedPath.ofRay r).val
  have h : Tendsto p atTop (𝓝 q) := by
    apply StoppedPath.tendsto_iff_uniformOn_bounded.mpr
    intro T V hV
    filter_upwards [eventually_ge_atTop T] with t ht s hs
    have he : (p t).curve s = q.curve s := by
      change r.val ⟨min s.val (dist o (r.val t)), _⟩ = r.val s
      have hst : s.val ≤ t.val := (mem_Iic.mp hs).trans ht
      exact congrArg r.val (Subtype.ext (min_eq_left (hst.trans_eq (dist_ray r t).symm)))
    rw [he]
    exact refl_mem_uniformity hV
  simpa only [Function.comp_def, p, q, endpoint_ofSegment, endpoint_ofRay] using
    (endpoint_isCoinducing.continuous.tendsto q).comp h

theorem ofPoint_denseRange (o : X) : DenseRange (ofPoint (o := o)) := by
  intro c
  cases c with
  | ofPoint x => exact subset_closure (mem_range_self x)
  | ofBoundary b =>
      refine Quotient.inductionOn (s := raySetoid o) b ?_
      intro r
      exact mem_closure_of_tendsto (tendsto_ofPoint_ray r)
        (.of_forall fun t => mem_range_self (r.val t))

/-- The ray boundary is a closed subspace of the compactification. -/
theorem boundary_compactHausdorffMetrizable [ProperSpace X] (o : X) {τ : ℝ}
    (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ) :
    CompactSpace (RayBoundary o) ∧ T2Space (RayBoundary o) ∧ MetrizableSpace (RayBoundary o) := by
  obtain ⟨hcompact, hhausdorff, hmetrizable⟩ := compactHausdorffMetrizable o hG hτ
  let := hcompact
  let := hhausdorff
  let := hmetrizable
  have hclosed : IsClosedEmbedding (ofBoundary (o := o)) := by
    refine ⟨ofBoundary_isEmbedding, ?_⟩
    have hrange : range (ofBoundary (o := o)) = (range (ofPoint (o := o)))ᶜ := by
      ext c
      cases c with
      | ofPoint x => simp [ofBoundary, ofPoint, mem_range]
      | ofBoundary b =>
          exact iff_of_true (mem_range_self b) (by simp [ofPoint, mem_range])
    rw [hrange]
    exact (ofPoint_isOpenEmbedding hG hτ).isOpen_range.isClosed_compl
  exact ⟨hclosed.compactSpace, ofBoundary_isEmbedding.t2Space,
    ofBoundary_isEmbedding.metrizableSpace⟩

end Geo05.EndpointSpace
