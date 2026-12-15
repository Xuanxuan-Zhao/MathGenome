import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSequenceSurjection
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HConvergence
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HOpenDense
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HChangeOrigin

/-! The change of origin in the ray compactification. -/

namespace Geo05.EndpointSpace

open Filter Metric Topology
open ChangeOriginSpec (Matches)
open scoped ENNReal

universe u

variable {X : Type u} [MetricSpace X] {o p q : X} {κ τ : ℝ}

private theorem sample_dist_le (hκ : ProductInequality o κ)
    {a : PointOrRay o} {b : PointOrRay p} (h : Matches a b) (t : Set.Ici (0 : ℝ)) :
    dist (a.sample t) (b.sample t) ≤ 3 * dist o p + 4 * κ := by
  rcases a with x | r <;> rcases b with y | s
  · change x = y at h
    subst y
    change dist x x ≤ _
    rw [dist_self]
    linarith [dist_nonneg (x := o) (y := p), hκ.1]
  · exact False.elim h
  · exact False.elim h
  · exact raySamples_dist_le hκ r s h t

private theorem product_le_add_dist (o p x y x' y' : X) :
    gromovProduct o x y ≤
      gromovProduct p x' y' + (dist o p + dist x x' + dist y y') := by
  have horigin := (abs_le.mp (abs_gromovProduct_sub_le o p x y)).2
  have hx := dist_triangle p x' x
  have hy := dist_triangle p y' y
  have hxy := dist_triangle4 x' x y y'
  rw [dist_comm x' x] at hx hxy
  rw [dist_comm y' y] at hy
  simp only [gromovProduct_eq] at *
  linarith

private theorem extendedProduct_le_add
    (a r : PointOrRay o) (b s : PointOrRay p) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ t, dist (a.sample t) (b.sample t) ≤ D)
    (hr : ∀ t, dist (r.sample t) (s.sample t) ≤ D) :
    extendedGromovProduct o a r ≤
      extendedGromovProduct p b s + ENNReal.ofReal (dist o p + 2 * D) := by
  unfold Geo05.extendedGromovProduct HMixedProductsSpec.extendedGromovProduct
  refine iSup_le fun t => iSup_le fun u => ?_
  have hreal : gromovProduct o (a.sample t) (r.sample u) ≤
      gromovProduct p (b.sample t) (s.sample u) + (dist o p + 2 * D) := by
    linarith [product_le_add_dist o p (a.sample t) (r.sample u) (b.sample t) (s.sample u),
      ha t, hr u]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_add (gromovProduct_nonneg p (b.sample t) (s.sample u))
    (by linarith [dist_nonneg (x := o) (y := p)])]
  exact add_le_add_left (sampleGromovProduct_le_extended p b s t u) _

private theorem tendsto_top_of_le_add {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ n, a n ≤ b n + C) (ha : Tendsto a atTop (𝓝 ⊤)) :
    Tendsto b atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
  intro R
  have hR : (R : ℝ≥0∞) + C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, hC⟩
  filter_upwards [(tendsto_order.mp ha).1 _ hR] with n hn
  exact lt_of_not_ge fun hle => hn.not_ge ((h n).trans (add_le_add_left hle C))

theorem extendedProduct_tendsto_iff (hκ : ProductInequality o κ)
    (a : ℕ → PointOrRay o) (b : ℕ → PointOrRay p)
    (r : GeodesicRay o) (s : GeodesicRay p)
    (hab : ∀ n, Matches (a n) (b n)) (hrs : Matches (.inr r) (.inr s)) :
    Tendsto (fun n => extendedGromovProduct o (a n) (.inr r)) atTop (𝓝 ⊤) ↔
      Tendsto (fun n => extendedGromovProduct p (b n) (.inr s)) atTop (𝓝 ⊤) := by
  have hD : 0 ≤ 3 * dist o p + 4 * κ := by
    linarith [dist_nonneg (x := o) (y := p), hκ.1]
  exact ⟨tendsto_top_of_le_add ENNReal.ofReal_lt_top (fun n =>
      extendedProduct_le_add _ _ _ _ hD (sample_dist_le hκ (hab n)) (sample_dist_le hκ hrs)),
    tendsto_top_of_le_add ENNReal.ofReal_lt_top (fun n =>
      extendedProduct_le_add _ _ _ _ hD
        (fun t => by rw [dist_comm]; exact sample_dist_le hκ (hab n) t)
        (fun t => by rw [dist_comm]; exact sample_dist_le hκ hrs t))⟩

variable [ProperSpace X]

private noncomputable def raySequenceEquiv (hG : Geodesic X) (hκ : ProductInequality o κ) :
    RayBoundary o ≃ SequenceBoundary o :=
  Equiv.ofBijective _ (RayBoundary.toSequenceBoundary_bijective hG hκ)

/-- Translate ray classes by keeping the class of their sampled sequence. -/
noncomputable def _root_.Geo05.RayBoundary.originEquiv (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ) :
    RayBoundary o ≃ RayBoundary p :=
  (raySequenceEquiv hG ho).trans
    ((SequenceBoundary.changeOrigin o p).trans (raySequenceEquiv hG hp).symm)

theorem originEquiv_ofRay_eq_iff (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ)
    (r : GeodesicRay o) (s : GeodesicRay p) :
    RayBoundary.originEquiv hG ho hp (RayBoundary.ofRay r) = RayBoundary.ofRay s ↔
      MixedProductsDiverge o (raySamples r) (raySamples s) := by
  change (raySequenceEquiv hG hp).symm
      (SequenceBoundary.changeOrigin o p (RayBoundary.toSequenceBoundary ho
        (RayBoundary.ofRay r))) = RayBoundary.ofRay s ↔ _
  rw [Equiv.symm_apply_eq]
  change SequenceBoundary.changeOrigin o p (RayBoundary.toSequenceBoundary ho
    (RayBoundary.ofRay r)) = RayBoundary.toSequenceBoundary hp (RayBoundary.ofRay s) ↔ _
  rw [RayBoundary.toSequenceBoundary_ofRay, RayBoundary.toSequenceBoundary_ofRay]
  change SequenceBoundary.ofSequence (rayGromovSequence p r) =
    SequenceBoundary.ofSequence (rayGromovSequence p s) ↔ _
  rw [SequenceBoundary.ofSequence_eq_iff hp]
  exact (mixedProductsDiverge_basepoint_iff o p _ _).symm

private def toSum (o : X) : EndpointSpace o ≃ X ⊕ RayBoundary o where
  toFun x := match x with
    | .ofPoint x => .inl x
    | .ofBoundary r => .inr r
  invFun x := x.elim ofPoint ofBoundary
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private noncomputable def endpointEquiv (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ) :
    EndpointSpace o ≃ EndpointSpace p :=
  (toSum o).trans
    ((Equiv.sumCongr (Equiv.refl X) (RayBoundary.originEquiv hG ho hp)).trans (toSum p).symm)

private def representedEndpoint (a : PointOrRay o) : EndpointSpace o :=
  a.elim ofPoint (fun r => ofBoundary (RayBoundary.ofRay r))

private theorem exists_matched_representatives (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ) (z : EndpointSpace o) :
    ∃ (a : PointOrRay o) (b : PointOrRay p),
      representedEndpoint a = z ∧ representedEndpoint b = endpointEquiv hG ho hp z ∧
        Matches a b := by
  cases z with
  | ofPoint x => exact ⟨.inl x, .inl x, rfl, rfl, rfl⟩
  | ofBoundary c =>
    obtain ⟨r, rfl⟩ : ∃ r : GeodesicRay o, RayBoundary.ofRay r = c :=
      Quot.exists_rep c
    obtain ⟨s, hs⟩ : ∃ s : GeodesicRay p,
        RayBoundary.ofRay s = RayBoundary.originEquiv hG ho hp (RayBoundary.ofRay r) :=
      Quot.exists_rep _
    exact ⟨.inr r, .inr s, rfl, congrArg ofBoundary hs,
      (originEquiv_ofRay_eq_iff hG ho hp r s).mp hs.symm⟩

private theorem continuous_endpointEquiv (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ)
    (hτ : UniformTripodFiberBound X τ) : Continuous (endpointEquiv hG ho hp) := by
  let : TopologicalSpace.MetrizableSpace (EndpointSpace o) :=
    (compactHausdorffMetrizable o hG hτ).2.2
  apply continuous_iff_seqContinuous.mpr
  intro z y hy
  cases y with
  | ofPoint x =>
    have hcont : ContinuousAt (endpointEquiv hG ho hp ∘ ofPoint) x :=
      (ofPoint_isOpenEmbedding hG hτ (o := p)).continuous.continuousAt
    exact ((ofPoint_isOpenEmbedding hG hτ (o := o)).continuousAt_iff.mp hcont).tendsto.comp hy
  | ofBoundary c =>
    classical
    obtain ⟨r, rfl⟩ : ∃ r : GeodesicRay o, RayBoundary.ofRay r = c := Quot.exists_rep c
    obtain ⟨s, hs⟩ : ∃ s : GeodesicRay p,
        RayBoundary.ofRay s = RayBoundary.originEquiv hG ho hp (RayBoundary.ofRay r) :=
      Quot.exists_rep _
    choose a b ha hb hab using fun n => exists_matched_representatives hG ho hp (z n)
    have hprod := (tendsto_boundary_iff_product hG hτ a r).mp
      (show Tendsto (fun n => representedEndpoint (a n)) atTop
        (𝓝 (ofBoundary (RayBoundary.ofRay r))) by simpa only [ha] using hy)
    have hprod' := (extendedProduct_tendsto_iff ho a b r s hab
      ((originEquiv_ofRay_eq_iff hG ho hp r s).mp hs.symm)).mp hprod
    have ht : Tendsto (fun n => representedEndpoint (b n)) atTop
        (𝓝 (ofBoundary (RayBoundary.ofRay s))) :=
      (tendsto_boundary_iff_product hG hτ b s).mpr hprod'
    change Tendsto (fun n => endpointEquiv hG ho hp (z n)) atTop
      (𝓝 (ofBoundary (RayBoundary.originEquiv hG ho hp (RayBoundary.ofRay r))))
    simpa only [hb, hs] using ht

/-- The canonical change of origin on the compactification. -/
noncomputable def changeOrigin (hG : Geodesic X) (ho : ProductInequality o κ)
    (hp : ProductInequality p κ) (hτ : UniformTripodFiberBound X τ) :
    EndpointSpace o ≃ₜ EndpointSpace p := by
  letI : CompactSpace (EndpointSpace o) := (compactHausdorffMetrizable o hG hτ).1
  letI : T2Space (EndpointSpace p) := (compactHausdorffMetrizable p hG hτ).2.1
  have h := continuous_endpointEquiv hG ho hp hτ
  exact (endpointEquiv hG ho hp).toHomeomorphOfContinuousClosed h h.isClosedMap

@[simp] theorem changeOrigin_ofPoint (hG : Geodesic X) (ho : ProductInequality o κ)
    (hp : ProductInequality p κ) (hτ : UniformTripodFiberBound X τ) (x : X) :
    changeOrigin hG ho hp hτ (ofPoint x) = ofPoint x := rfl

@[simp] theorem changeOrigin_ofBoundary (hG : Geodesic X) (ho : ProductInequality o κ)
    (hp : ProductInequality p κ) (hτ : UniformTripodFiberBound X τ) (c : RayBoundary o) :
    changeOrigin hG ho hp hτ (ofBoundary c) = ofBoundary (RayBoundary.originEquiv hG ho hp c) := rfl

/-- The restriction of the compactification homeomorphism to the ray classes. -/
noncomputable def _root_.Geo05.RayBoundary.changeOrigin (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ) (hτ : UniformTripodFiberBound X τ) :
    RayBoundary o ≃ₜ RayBoundary p where
  toEquiv := RayBoundary.originEquiv hG ho hp
  continuous_toFun := by
    apply (ofBoundary_isEmbedding (o := p)).isInducing.continuous_iff.mpr
    change Continuous (EndpointSpace.changeOrigin hG ho hp hτ ∘ ofBoundary (o := o))
    exact (EndpointSpace.changeOrigin hG ho hp hτ).continuous.comp
      (ofBoundary_isEmbedding (o := o)).continuous
  continuous_invFun := by
    apply (ofBoundary_isEmbedding (o := o)).isInducing.continuous_iff.mpr
    change Continuous ((EndpointSpace.changeOrigin hG ho hp hτ).symm ∘ ofBoundary (o := p))
    exact (EndpointSpace.changeOrigin hG ho hp hτ).symm.continuous.comp
      (ofBoundary_isEmbedding (o := p)).continuous

theorem exists_changeOrigin : ChangeOriginSpec.exists_changeOrigin := by
  intro X _ _ o p κ τ hG ho hp hτ
  refine ⟨changeOrigin hG ho hp hτ, RayBoundary.changeOrigin hG ho hp hτ,
    changeOrigin_ofPoint hG ho hp hτ, changeOrigin_ofBoundary hG ho hp hτ, ?_⟩
  intro r s
  have h := originEquiv_ofRay_eq_iff hG ho hp r s
  exact ⟨h, h.trans (raySamples_mixedProductsDiverge_iff ho r s),
    fun he => raySamples_dist_le ho r s (h.mp he)⟩

theorem changeOrigin_unique {Y : Type u} [MetricSpace Y] [ProperSpace Y]
    {a b : Y} {δ : ℝ} (hG : Geodesic Y) (hτ : UniformTripodFiberBound Y δ)
    (e f : EndpointSpace a ≃ₜ EndpointSpace b)
    (he : ∀ x : Y, e (ofPoint x) = ofPoint x) (hf : ∀ x : Y, f (ofPoint x) = ofPoint x) :
    e = f := by
  let : T2Space (EndpointSpace b) := (compactHausdorffMetrizable b hG hτ).2.1
  have h := (ofPoint_denseRange a).equalizer e.continuous f.continuous
    (funext fun x => (he x).trans (hf x).symm)
  exact Homeomorph.ext (congr_fun h)

theorem changeOrigin_trans {Y : Type u} [MetricSpace Y] [ProperSpace Y]
    {a b c : Y} {δ : ℝ} (hG : Geodesic Y) (hτ : UniformTripodFiberBound Y δ)
    (e : EndpointSpace a ≃ₜ EndpointSpace b) (f : EndpointSpace b ≃ₜ EndpointSpace c)
    (g : EndpointSpace a ≃ₜ EndpointSpace c)
    (he : ∀ x : Y, e (ofPoint x) = ofPoint x) (hf : ∀ x : Y, f (ofPoint x) = ofPoint x)
    (hg : ∀ x : Y, g (ofPoint x) = ofPoint x) : e.trans f = g :=
  changeOrigin_unique hG hτ _ _ (fun x => by rw [Homeomorph.trans_apply, he, hf]) hg

theorem _root_.Geo05.RayBoundary.changeOrigin_trans (hG : Geodesic X)
    (ho : ProductInequality o κ) (hp : ProductInequality p κ) (hq : ProductInequality q κ)
    (hτ : UniformTripodFiberBound X τ) :
    (RayBoundary.changeOrigin hG ho hp hτ).trans (RayBoundary.changeOrigin hG hp hq hτ) =
      RayBoundary.changeOrigin hG ho hq hτ := by
  have h : (EndpointSpace.changeOrigin hG ho hp hτ).trans
      (EndpointSpace.changeOrigin hG hp hq hτ) = EndpointSpace.changeOrigin hG ho hq hτ :=
    EndpointSpace.changeOrigin_trans hG hτ _ _ _
      (changeOrigin_ofPoint hG ho hp hτ) (changeOrigin_ofPoint hG hp hq hτ)
      (changeOrigin_ofPoint hG ho hq hτ)
  apply Homeomorph.ext
  intro c
  exact (ofBoundary_isEmbedding (o := q)).injective
    (congrArg (fun e : EndpointSpace o ≃ₜ EndpointSpace q => e (ofBoundary c)) h)

end Geo05.EndpointSpace
