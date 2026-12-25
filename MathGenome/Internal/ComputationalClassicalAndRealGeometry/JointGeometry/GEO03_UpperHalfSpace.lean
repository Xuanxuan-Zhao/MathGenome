import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_UpperHalfSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LengthLaws

set_option autoImplicit false

noncomputable section

namespace JointGeometry.UpperHalfSpace

open P202.HyperboloidData P202.HalfSpaceData
open P202.MetricData P202.ConnectionData P202.CurveData P202.DistanceData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.Geometry.ModelPolarDomains.MetricTransport
open Set Filter
open scoped Topology

abbrev forward := @UpperHalfSpaceSpecs.forward
abbrev inverse := @UpperHalfSpaceSpecs.inverse
abbrev metric := @UpperHalfSpaceSpecs.metric

private def reflectSpatial {m : ℕ} (x : Spatial (m + 1)) : Spatial (m + 1) :=
  Fin.snoc (fun i => x i.castSucc) (-x (Fin.last m))

private theorem reflectSpatial_twice {m : ℕ} (x : Spatial (m + 1)) :
    reflectSpatial (reflectSpatial x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [reflectSpatial]
  · simp [reflectSpatial]

private def reflection (m : ℕ) : Ambient (m + 1) →L[ℝ] Ambient (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (reflectSpatial p.1, p.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [reflectSpatial, add_comm]
          · simp [reflectSpatial]
        · rfl
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [reflectSpatial, mul_neg]
          · simp [reflectSpatial]
        · rfl }

private theorem reflection_lorentz {m : ℕ} (p q : Ambient (m + 1)) :
    lorentz (reflection m p) (reflection m q) = lorentz p q := by
  change spatialDot (reflectSpatial p.1) (reflectSpatial q.1) - p.2 * q.2 = _
  unfold lorentz spatialDot
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [reflectSpatial]

private def reflected {m : ℕ} (p : Hyperboloid (m + 1) 1) : Hyperboloid (m + 1) 1 :=
  ⟨reflection m p.val, (reflection_lorentz p.val p.val).trans p.property.1, p.property.2⟩

private def reflectEquiv (m : ℕ) : Hyperboloid (m + 1) 1 ≃ Hyperboloid (m + 1) 1 :=
  { toFun := reflected
    invFun := reflected
    left_inv := fun p => Subtype.ext (Prod.ext (reflectSpatial_twice p.val.1) rfl)
    right_inv := fun p => Subtype.ext (Prod.ext (reflectSpatial_twice p.val.1) rfl) }

private theorem forward_reflection {m : ℕ} :
    (forward : Coordinates m → Ambient (m + 1)) =
      fun q => reflection m (toHyperboloid 1 q) := by
  funext q
  apply Prod.ext
  · change (forward q).1 = reflectSpatial (toHyperboloid 1 q).1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [UpperHalfSpaceSpecs.forward, reflectSpatial, toHyperboloid, Fin.snoc_last,
        one_mul, Fin.snoc_castSucc]
      by_cases hz : q.2 = 0
      · simp [hz]
      · field_simp
        ring
    · simp [UpperHalfSpaceSpecs.forward, reflectSpatial, toHyperboloid]
  · change (forward q).2 = (toHyperboloid 1 q).2
    simp only [UpperHalfSpaceSpecs.forward, toHyperboloid, one_mul]
    by_cases hz : q.2 = 0
    · simp [hz]
    · field_simp
      ring

private theorem inverse_reflection {m : ℕ} :
    (inverse : Ambient (m + 1) → Coordinates m) =
      fun p => fromHyperboloid 1 (reflection m p) := by
  funext p
  have hu : nullU (reflection m p) = nullV p := by
    change p.2 - (reflectSpatial p.1) (Fin.last m) = _
    simp [reflectSpatial, nullV]
  apply Prod.ext
  · funext i
    change (nullV p)⁻¹ * p.1 i.castSucc =
      (reflectSpatial p.1) i.castSucc / nullU (reflection m p)
    rw [hu]
    simp [reflectSpatial, div_eq_mul_inv, mul_comm]
  · change (nullV p)⁻¹ = 1 / nullU (reflection m p)
    rw [hu, one_div]

private theorem metric_eq {m : ℕ} (q v w : Coordinates m) :
    halfMetric 1 q v w = metric q v w := by
  change (1 ^ 2 / q.2 ^ 2) * (spatialDot v.1 w.1 + v.2 * w.2) =
    (spatialDot v.1 w.1 + v.2 * w.2) / q.2 ^ 2
  simp [div_eq_mul_inv, mul_comm]

theorem coordinateIsometry : UpperHalfSpaceSpecs.Expected.coordinateIsometryType := by
  intro m _
  let h := P202.Geometry.HyperbolicHalfSpace.halfSpaceIsometry (m := m) (a := 1) zero_lt_one
  refine ⟨h.equiv.trans (reflectEquiv m), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change reflection m (h.equiv q).val = forward q.val
    rw [h.forward, forward_reflection]
  · intro p
    change (h.equiv.symm (reflected p)).val = inverse p.val
    rw [h.inverse, inverse_reflection]
    rfl
  · intro p
    have hp := h.positive_null (reflected p)
    change 0 < p.val.2 - reflectSpatial p.val.1 (Fin.last m) at hp
    simpa [reflectSpatial] using hp
  · change ContDiffOn ℝ (⊤ : ℕ∞) forward (domain m)
    rw [forward_reflection]
    exact (reflection m).contDiff.contDiffOn.comp h.smooth_forward (mapsTo_univ _ _)
  · change ContDiffOn ℝ (⊤ : ℕ∞) inverse {p : Ambient (m + 1) | 0 < nullV p}
    rw [inverse_reflection]
    apply h.smooth_inverse.comp (reflection m).contDiff.contDiffOn
    intro p hp
    change 0 < p.2 - reflectSpatial p.1 (Fin.last m)
    simpa [reflectSpatial, nullV] using hp
  · intro q v w
    change lorentz (fderiv ℝ forward q.val v) (fderiv ℝ forward q.val w) = _
    rw [forward_reflection]
    have hd := (P202.Geometry.HyperbolicHalfSpace.toHyperboloid_contDiffAt 1 q.val (ne_of_gt q.property)).differentiableAt
      (by simp)
    have hd' : HasFDerivAt (fun z => reflection m (toHyperboloid 1 z))
        ((reflection m).comp (fderiv ℝ (toHyperboloid 1) q.val)) q.val :=
      (reflection m).hasFDerivAt.comp q.val hd.hasFDerivAt
    rw [hd'.fderiv]
    change lorentz (reflection m (fderiv ℝ (toHyperboloid 1) q.val v))
      (reflection m (fderiv ℝ (toHyperboloid 1) q.val w)) = _
    rw [reflection_lorentz, h.metric_pullback, metric_eq]

private theorem reflect_smooth {m : ℕ}
    (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1) 1))
    (c : ModelChart (m + 1) .euclidean (Hyperboloid (m + 1) 1))
    (hc : c ∈ S.smoothStructure.val) (hs : c.source = univ)
    (hproj : ∀ p, (c p).val = p.val.1) :
    IsSmoothMap S S (reflectEquiv m) := by
  have hcont : Continuous (reflectEquiv m : Hyperboloid (m + 1) 1 → Hyperboloid (m + 1) 1) :=
    ((reflection m).continuous.comp continuous_subtype_val).subtype_mk _
  intro p
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 S.smoothStructure.property.1 _ p).mpr
  refine ⟨hcont.continuousAt, c, hc, c, hc, hs ▸ mem_univ _, hs ▸ mem_univ _, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, reflectSpatial, ?_, ?_⟩
  · have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : Spatial (m + 1) => (x, (0 : ℝ))) := by
      fun_prop
    exact ((reflection m).contDiff.comp hf).fst.contDiffOn
  · exact Eventually.of_forall (fun r => by
      change reflectSpatial (c r).val = (c ((reflectEquiv m) r)).val
      rw [hproj, hproj]
      rfl)

private theorem reflect_differential {m : ℕ}
    (S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1) 1))
    (c : ModelChart (m + 1) .euclidean (Hyperboloid (m + 1) 1))
    (hc : c ∈ S.smoothStructure.val) (hs : c.source = univ)
    (hproj : ∀ p, (c p).val = p.val.1)
    (p : Hyperboloid (m + 1) 1) (v : TangentSpace S p) :
    ambientDifferential S (reflectEquiv m p)
      (SmoothManifolds.differential S S (reflectEquiv m)
        (reflect_smooth S c hc hs hproj) p v) = reflection m (ambientDifferential S p v) := by
  let hf := reflect_smooth S c hc hs hproj
  have hi := P202.Geometry.HyperboloidModel.inclusion_smoothAt zero_lt_one S c hc hs hproj
    (reflectEquiv m p)
  apply Prod.ext
  · funext i
    change scalarDerivative S (fun q => q.val.1 i) _ _ =
      reflectSpatial (ambientDifferential S p v).1 i
    rw [← P202.Geometry.PullbackConnections.scalar_chain_local (reflectEquiv m) hf
      (fun q => q.val.1 i) p
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (hi.postcomp ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Spatial (m + 1)) ℝ)).contDiff)) v]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [reflectSpatial, Fin.snoc_last]
      have hlast : (fun z : Hyperboloid (m + 1) 1 => (reflectEquiv m z).val.1 (Fin.last m)) =
          (fun q => -q.val.1 (Fin.last m)) := by
        funext q
        change reflectSpatial q.val.1 (Fin.last m) = _
        simp [reflectSpatial]
      rw [hlast]
      change scalarDerivative S (fun q => -q.val.1 (Fin.last m)) p v =
        -scalarDerivative S (fun q => q.val.1 (Fin.last m)) p v
      let F : Spatial (m + 1) → ℝ := fun x => x (Fin.last m)
      have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_apply ℝ _ _
      have hD := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (m + 1) => ℝ)
        (Fin.last m) (c p).val
      rw [P202.Geometry.HyperboloidModel.scalarDerivative_chart S c hc p
        (hs ▸ mem_univ p) _ (fun x => -F x) hF.neg (fun q => by simp [F, hproj]),
        P202.Geometry.HyperboloidModel.scalarDerivative_chart S c hc p
        (hs ▸ mem_univ p) _ F hF (fun q => by simp [F, hproj])]
      change fderiv ℝ (fun x => -x (Fin.last m)) (c p).val _ =
        -fderiv ℝ (fun x => x (Fin.last m)) (c p).val _
      have hn : HasFDerivAt (fun x : Spatial (m + 1) => -x (Fin.last m))
          (-(ContinuousLinearMap.proj (R := ℝ) (Fin.last m))) (c p).val := hD.neg
      rw [hn.fderiv, hD.fderiv]
      rfl
    · change scalarDerivative S (fun q => (reflectSpatial q.val.1) j.castSucc) p v =
        reflectSpatial (fun k => scalarDerivative S (fun q => q.val.1 k) p v) j.castSucc
      simp [reflectSpatial]
  · change scalarDerivative S (fun q => q.val.2) _ _ = scalarDerivative S (fun q => q.val.2) p v
    rw [← P202.Geometry.PullbackConnections.scalar_chain_local (reflectEquiv m) hf
      (fun q => q.val.2) p
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (hi.postcomp (ContinuousLinearMap.snd ℝ (Spatial (m + 1)) ℝ).contDiff)) v]
    rfl

private def reflectionIsometry {m : ℕ}
    {S : SmoothManifold (m + 1) .euclidean (Hyperboloid (m + 1) 1)}
    (g : RiemannianMetric S) (hg : IsInduced g)
    (c : ModelChart (m + 1) .euclidean (Hyperboloid (m + 1) 1))
    (hc : c ∈ S.smoothStructure.val) (hs : c.source = univ)
    (hproj : ∀ p, (c p).val = p.val.1) : MetricDiffeomorph g g := by
  let hf := reflect_smooth S c hc hs hproj
  refine ⟨⟨reflectEquiv m, hf, hf⟩, SmoothManifolds.differential S S (reflectEquiv m) hf,
    SmoothManifolds.differential_spec S S (reflectEquiv m) hf, ?_⟩
  intro p v w
  change pairing g (reflectEquiv m p)
    (SmoothManifolds.differential S S (reflectEquiv m) hf p v)
    (SmoothManifolds.differential S S (reflectEquiv m) hf p w) = pairing g p v w
  rw [hg, hg, reflect_differential S c hc hs hproj, reflect_differential S c hc hs hproj,
    reflection_lorentz]

private theorem pathLengths_subset {n k : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (d : MetricDiffeomorph g h) (p q : M) :
    pathLengths g p q ⊆ pathLengths h (d.diffeomorph.toEquiv p) (d.diffeomorph.toEquiv q) := by
  rintro r ⟨a, b, c, ha, hb, rfl⟩
  let f := d.diffeomorph.toEquiv
  let hf := d.diffeomorph.contDiff_toFun
  refine ⟨a, b, P202.Geometry.PiecewiseCurves.postcompose f hf c, ?_, ?_, ?_⟩
  · exact congrArg f ha
  · exact congrArg f hb
  · exact (P202.Geometry.LengthLaws.metricPreserving_length g h f hf d.linear
      d.linear_spec d.preserves c).symm

private theorem distance_eq {n k : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (d : MetricDiffeomorph g h) (p q : M) :
    SpaceForms.lengthDistance h (d.diffeomorph.toEquiv p) (d.diffeomorph.toEquiv q) =
      SpaceForms.lengthDistance g p q := by
  change sInf (pathLengths h _ _) = sInf (pathLengths g p q)
  congr 1
  apply Subset.antisymm _ (pathLengths_subset d p q)
  have hrev := pathLengths_subset d.symm (d.diffeomorph.toEquiv p) (d.diffeomorph.toEquiv q)
  change pathLengths h _ _ ⊆ pathLengths g
    (d.diffeomorph.toEquiv.symm (d.diffeomorph.toEquiv p))
    (d.diffeomorph.toEquiv.symm (d.diffeomorph.toEquiv q)) at hrev
  simpa only [Equiv.symm_apply_apply] using hrev

theorem intrinsicIsometry : UpperHalfSpaceSpecs.Expected.intrinsicIsometryType := by
  intro m hm S g hc hg
  obtain ⟨H, d, hforward, hinverse, L, hL, hmetric⟩ :=
    P202.Geometry.HyperbolicHalfSpace.intrinsic_isometry m hm 1 zero_lt_one S g hc hg
  obtain ⟨c, hc, hs, _, hproj⟩ := hc
  let d₁ : MetricDiffeomorph H.metric g := ⟨d, L, hL, hmetric⟩
  let d₂ := reflectionIsometry g hg c hc hs hproj
  let e := d₁.trans d₂
  refine ⟨H, e.diffeomorph, ?_, ?_, ?_, ⟨e.linear, e.linear_spec, e.preserves⟩, distance_eq e⟩
  · intro q
    change reflection m (d.toEquiv q).val = forward q.val
    rw [hforward, forward_reflection]
  · intro p
    change (d.toEquiv.symm (reflected p)).val = inverse p.val
    rw [hinverse, inverse_reflection]
    rfl
  · intro q v w
    exact (H.metric_standard q v w).trans (metric_eq _ _ _)

theorem modelIsometry : UpperHalfSpaceSpecs.Expected.modelIsometryType := by
  intro m hm
  obtain ⟨S, ⟨c, hc, hs, ht, hp, _⟩, g, hg, _⟩ :=
    P202.Geometry.HyperboloidModel.induced_metric (m + 1) 1 zero_lt_one
  exact ⟨S, g, ⟨c, hc, hs, ht, hp⟩, hg, intrinsicIsometry m hm S g ⟨c, hc, hs, ht, hp⟩ hg⟩

end JointGeometry.UpperHalfSpace
