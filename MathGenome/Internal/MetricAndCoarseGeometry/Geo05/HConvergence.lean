import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactEndpoint
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HConvergence

/-! Sequential convergence at the ray boundary via extended Gromov products. -/

namespace Geo05.EndpointSpace

open Filter Metric Set TopologicalSpace
open StoppedPathSpec (Time clip_top clip_finite)
open SegmentSpec (ArcInterval arcEnd)
open scoped ENNReal Topology

universe u

variable {X : Type u} [MetricSpace X]

section

variable {o : X} {τ : ℝ}

/-- A stopped path specifies a finite endpoint or an actual ray before taking
the quotient by ray asymptoticity. -/
private noncomputable def pathRepresentative (p : StoppedPath o) : PointOrRay o :=
  if h : p.length = ⊤ then .inr (StoppedPath.toRay ⟨p, h⟩)
  else .inl (StoppedPath.endpoint ⟨p, h⟩)

private theorem continuous_length : Continuous (StoppedPath.length (o := o)) :=
  continuous_fst.comp continuous_subtype_val

private theorem continuous_eval (t : Time) : Continuous (fun p : StoppedPath o => p.curve t) :=
  (continuous_snd.comp continuous_subtype_val).eval_const t

private theorem clip_eq_time {p : StoppedPath o} {t : Time}
    (h : ENNReal.ofReal t.val ≤ p.length) : StoppedPathSpec.clip p.length t = t.val := by
  by_cases hp : p.length = ⊤
  · rw [hp, clip_top]
  · rw [clip_finite hp, min_eq_left ((ENNReal.ofReal_le_iff_le_toReal hp).mp h)]

/-- A large product forces the path to reach time `t` and gives fellow traveling there. -/
private theorem reaches_and_close (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ)
    (p : StoppedPath o) (r : GeodesicRay o) (t : Time)
    (h : ENNReal.ofReal t.val < extendedGromovProduct o (pathRepresentative p) (.inr r)) :
    ENNReal.ofReal t.val ≤ p.length ∧ dist (p.curve t) (r.val t) ≤ τ := by
  by_cases hp : p.length = ⊤
  · rw [pathRepresentative, dite_eq_left hp] at h
    exact ⟨hp.symm ▸ le_top, rays_close_of_lt_product hG hτ (StoppedPath.toRay ⟨p, hp⟩) r t h⟩
  · rw [pathRepresentative, dite_eq_right hp] at h
    let q : StoppedPath.Finite o := ⟨p, hp⟩
    obtain ⟨s, hs, hd⟩ := segment_ray_close_of_lt_product hG hτ (StoppedPath.toSegment q) r t h
    have hlen : t.val ≤ p.length.toReal := by
      rw [← hs, ← StoppedPath.dist_endpoint q]
      exact s.property.2
    have he : (StoppedPath.toSegment q).val s = p.curve t :=
      congrArg (fun u : Time => p.curve u) (Subtype.ext hs)
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hp).2 hlen, he ▸ hd⟩

private theorem product_lower_bound (p : StoppedPath o) (r : GeodesicRay o) (t : Time)
    (hlen : ENNReal.ofReal t.val ≤ p.length) (hd : dist (p.curve t) (r.val t) ≤ τ + 1) :
    ENNReal.ofReal (t.val - (τ + 1) / 2) ≤
      extendedGromovProduct o (pathRepresentative p) (.inr r) := by
  have hdist : dist o (p.curve t) = t.val := (p.dist_origin t).trans (clip_eq_time hlen)
  have hray : dist o (r.val t) = t.val :=
    (StoppedPath.dist_origin (StoppedPath.ofRay r).val t).trans (clip_top t)
  have hprod : t.val - (τ + 1) / 2 ≤ gromovProduct o (p.curve t) (r.val t) := by
    rw [gromovProduct_eq, hdist, hray]
    linarith
  refine (ENNReal.ofReal_le_ofReal hprod).trans ?_
  by_cases hp : p.length = ⊤
  · rw [pathRepresentative, dite_eq_left hp]
    exact sampleGromovProduct_le_extended o (.inr (StoppedPath.toRay ⟨p, hp⟩)) (.inr r) t t
  · rw [pathRepresentative, dite_eq_right hp]
    let q : StoppedPath.Finite o := ⟨p, hp⟩
    let s : ArcInterval o (StoppedPath.endpoint q) :=
      ⟨t.val, t.property, by
        rw [StoppedPath.dist_endpoint q]
        exact (ENNReal.ofReal_le_iff_le_toReal hp).mp hlen⟩
    have hs : s ≤ arcEnd o (StoppedPath.endpoint q) := s.property.2
    have hm := gromovProduct_unitSegment_monotone (StoppedPath.toSegment q) (r.val t) hs
    change gromovProduct o (p.curve t) (r.val t) ≤
      gromovProduct o ((StoppedPath.toSegment q).val (arcEnd o (StoppedPath.endpoint q)))
        (r.val t) at hm
    rw [(StoppedPath.toSegment q).property.2.2] at hm
    exact (ENNReal.ofReal_le_ofReal hm).trans
      (sampleGromovProduct_le_extended o (.inl (StoppedPath.endpoint q)) (.inr r) t t)

end

variable [ProperSpace X] {o : X} {τ : ℝ}

/-- If all subsequential limits lie in an open set, the representatives
eventually lie there by compactness. -/
private theorem eventually_in_open_of_subsequence (p : ℕ → StoppedPath o)
    {U : Set (StoppedPath o)} (hU : IsOpen U)
    (h : ∀ (φ : ℕ → ℕ) (q : StoppedPath o), StrictMono φ →
      Tendsto (p ∘ φ) atTop (𝓝 q) → q ∈ U) :
    ∀ᶠ n in atTop, p n ∈ U := by
  let _ : CompactSpace (StoppedPath o) := StoppedPath.compactSpace o
  let _ : MetrizableSpace (StoppedPath o) := StoppedPath.metrizableSpace o
  by_contra he
  have hf : ∃ᶠ n in atTop, p n ∈ Uᶜ := not_eventually.mp he
  obtain ⟨q, hqout, φ, hφ, hq⟩ := hU.isClosed_compl.isCompact.tendsto_subseq' hf
  exact hqout (h φ q hφ hq)

private theorem tendsto_endpoint_iff_path_product (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) (p : ℕ → StoppedPath o) (r : GeodesicRay o) :
    Tendsto (fun n => endpoint (p n)) atTop (𝓝 (ofBoundary (RayBoundary.ofRay r))) ↔
      Tendsto (fun n => extendedGromovProduct o (pathRepresentative (p n)) (.inr r)) atTop
        (𝓝 ⊤) := by
  let b := (StoppedPath.ofRay r).val
  rw [← endpoint_ofRay r, tendsto_iff_subsequence_endpoints hG hτ _ _ p (fun _ => rfl)]
  constructor
  · intro h
    apply ENNReal.tendsto_nhds_top_iff_nnreal.2
    intro R
    have hmargin : 0 ≤ (τ + 1) / 2 := div_nonneg (add_nonneg hτ.1 zero_le_one) zero_le_two
    let t : Time := ⟨(R : ℝ) + (τ + 1) / 2 + 1,
      add_nonneg (add_nonneg R.coe_nonneg hmargin) zero_le_one⟩
    let U : Set (StoppedPath o) :=
      {q | ENNReal.ofReal t.val < q.length ∧ dist (q.curve t) (r.val t) < τ + 1}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_length).inter
        (isOpen_lt ((continuous_eval t).dist continuous_const) continuous_const)
    have he := eventually_in_open_of_subsequence p hU fun φ q hφ hq => by
      have hEq : endpoint q = endpoint b := h φ q hφ hq
      obtain ⟨hl, hd, _⟩ := (endpoint_eq_iff hG hτ q b).mp hEq
      change q.length = ⊤ at hl
      exact ⟨hl.symm ▸ ENNReal.ofReal_lt_top, (hd t).trans_lt (by linarith)⟩
    filter_upwards [he] with n hn
    have hR : (R : ℝ) < t.val - (τ + 1) / 2 := by
      dsimp [t]
      linarith
    rw [ENNReal.coe_nnreal_eq]
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg R.coe_nonneg).2 hR).trans_le
      (product_lower_bound (p n) r t hn.1.le hn.2.le)
  · intro h φ q hφ hq
    have hlength := continuous_length.tendsto q |>.comp hq
    have htime (t : Time) :
        ENNReal.ofReal t.val ≤ q.length ∧ dist (q.curve t) (r.val t) ≤ τ := by
      have ht := (ENNReal.nhds_top_basis.tendsto_right_iff.mp (h.comp hφ.tendsto_atTop))
        (ENNReal.ofReal t.val) ENNReal.ofReal_lt_top
      have he : ∀ᶠ n in atTop,
          ENNReal.ofReal t.val ≤ (p (φ n)).length ∧
            dist ((p (φ n)).curve t) (r.val t) ≤ τ :=
        ht.mono fun n hn => reaches_and_close hG hτ (p (φ n)) r t hn
      exact ⟨ge_of_tendsto hlength (he.mono fun _ hn => hn.1),
        le_of_tendsto (((continuous_eval t).tendsto q).comp hq |>.dist tendsto_const_nhds)
          (he.mono fun _ hn => hn.2)⟩
    have hl : q.length = ⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro R
      rw [ENNReal.coe_nnreal_eq]
      exact (htime ⟨(R : ℝ), R.coe_nonneg⟩).1
    apply (endpoint_eq_iff hG hτ q b).mpr
    exact ⟨hl, fun t => (htime t).2, fun t => Or.inl (hl.symm ▸ le_top)⟩

/-- A sequence of points or ray classes converges to the class of `r` precisely
when the extended products with `r` tend to infinity, for any representatives. -/
theorem tendsto_boundary_iff_product (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ)
    (a : ℕ → PointOrRay o) (r : GeodesicRay o) :
    Tendsto (fun n => (a n).elim ofPoint (fun s => ofBoundary (RayBoundary.ofRay s)))
      atTop (𝓝 (ofBoundary (RayBoundary.ofRay r))) ↔
    Tendsto (fun n => extendedGromovProduct o (a n) (.inr r)) atTop (𝓝 ⊤) := by
  classical
  let lift (z : PointOrRay o) : StoppedPath o :=
    z.elim (fun x => (StoppedPath.ofSegment (Classical.choice (hG o x))).val)
      (fun s => (StoppedPath.ofRay s).val)
  have hlift (z : PointOrRay o) : pathRepresentative (lift z) = z := by
    cases z with
    | inl x =>
      let s := Classical.choice (hG o x)
      change pathRepresentative (StoppedPath.ofSegment s).val = .inl x
      rw [pathRepresentative, dite_eq_right (StoppedPath.ofSegment s).property,
        StoppedPath.endpoint_ofSegment s]
    | inr s =>
      change pathRepresentative (StoppedPath.ofRay s).val = .inr s
      rw [pathRepresentative, dite_eq_left (StoppedPath.ofRay s).property]
      rfl
  have hendpoint (z : PointOrRay o) :
      endpoint (lift z) = z.elim ofPoint (fun s => ofBoundary (RayBoundary.ofRay s)) := by
    cases z with
    | inl x => exact endpoint_ofSegment (Classical.choice (hG o x))
    | inr s => exact endpoint_ofRay s
  simpa only [hlift, hendpoint] using
    tendsto_endpoint_iff_path_product hG hτ (fun n => lift (a n)) r

end Geo05.EndpointSpace
