import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBoundaryMap
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HChangeOrigin
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HExtension

/-! Continuity of the extension at the boundary of a proper hyperbolic space. -/

namespace Geo05

open EndpointSpace (ofPoint ofBoundary)
open SegmentSpec (ArcInterval arcStart arcEnd arcParameter)
open BoundaryMapSpec (IsBoundaryMap IsRayRebase)
open Filter Metric Set Topology unitInterval
open scoped ENNReal Topology

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

abbrev extendToEndpoints : ExtensionSpec.extendToEndpointsType.{u, v} :=
  @ExtensionSpec.extendToEndpoints.{u, v}

private def represented {o : X} (a : PointOrRay o) : EndpointSpace o :=
  a.elim ofPoint (fun r => ofBoundary (RayBoundary.ofRay r))

private theorem exists_representative {o : X} (x : EndpointSpace o) :
    ∃ a : PointOrRay o, represented a = x := by
  cases x with
  | ofPoint x => exact ⟨.inl x, rfl⟩
  | ofBoundary b =>
    obtain ⟨r, rfl⟩ : ∃ r : GeodesicRay o, RayBoundary.ofRay r = b := Quot.exists_rep b
    exact ⟨.inr r, rfl⟩

private theorem segment_dist_origin {o x : X} (a : UnitSegment o x) (s : ArcInterval o x) :
    dist o (a.val s) = (s : ℝ) := by
  calc
    dist o (a.val s) = dist (a.val (arcStart o x)) (a.val s) :=
      congrArg (fun y => dist y (a.val s)) a.property.2.1.symm
    _ = (s : ℝ) := by
      rw [a.property.1.dist_eq]
      change |0 - (s : ℝ)| = (s : ℝ)
      rw [zero_sub, abs_neg, abs_of_nonneg s.property.1]

private theorem ray_dist_origin {o : X} (a : GeodesicRay o) (s : Ici (0 : ℝ)) :
    dist o (a.val s) = (s : ℝ) := by
  calc
    dist o (a.val s) = dist (a.val ⟨0, by simp⟩) (a.val s) :=
      congrArg (fun y => dist y (a.val s)) a.property.2.symm
    _ = (s : ℝ) := by
      rw [a.property.1.dist_eq]
      change |0 - (s : ℝ)| = (s : ℝ)
      rw [zero_sub, abs_neg, abs_of_nonneg s.property]

private theorem image_segment_near {f : X → Y} {lam ε M : ℝ}
    (hf : Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f)
    (hmorse : ∀ {a b : ℝ} (hab : a ≤ b) (q : Icc a b → Y),
      Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε q →
      ∀ γ : GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩),
        hausdorffEDist (range q) (range (fun s : I => γ.val s)) ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) {o x : X} (a : UnitSegment o x) (c : UnitSegment (f o) (f x))
    (s : ArcInterval o x) :
    ∃ r : ArcInterval (f o) (f x), dist (f (a.val s)) (c.val r) ≤ M + 1 := by
  let q : Icc 0 (dist o x) → Y := f ∘ a.val
  have hq : Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε q :=
    ⟨hf.1, hf.2.1, fun i j => by
      simpa only [q, Function.comp_apply, a.property.1.dist_eq] using hf.2.2 (a.val i) (a.val j)⟩
  have hq₀ : q (arcStart o x) = f o := congrArg f a.property.2.1
  have hq₁ : q (arcEnd o x) = f x := congrArg f a.property.2.2
  have hchord :
      hausdorffEDist (range q) (range (fun z : I => c.normalize.val z)) ≤
        ENNReal.ofReal M := by
    let γ : GeodesicSegment (q (arcStart o x)) (q (arcEnd o x)) :=
      ⟨c.normalize.val.cast hq₀ hq₁, by
        intro i j
        change dist (c.normalize.val i) (c.normalize.val j) = _
        rw [hq₀, hq₁]
        exact c.normalize.property i j⟩
    exact hmorse (a := 0) (b := dist o x) dist_nonneg q hq γ
  have hmargin : 0 < M + 1 := by positivity
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
    (mem_range_self s) (hchord.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hmargin).2 (lt_add_one M)))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hmargin] at hz
  exact ⟨arcParameter (f o) (f x) z, hz.le⟩

private theorem ray_sample_le_product {p : Y} (r : GeodesicRay p) (s : Ici (0 : ℝ))
    (q : PointOrRay p) :
    extendedGromovProduct p (.inl (r.val s)) q ≤ extendedGromovProduct p (.inr r) q := by
  refine iSup₂_le fun t u => ?_
  exact sampleGromovProduct_le_extended p (.inr r) q s u

private theorem image_product_lower_bound {f : X → Y} {lam ε : ℝ}
    (hf : Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f)
    (o a b : X) {t τ A B : ℝ} {c d : Y}
    (ha : dist o a = t) (hb : dist o b = t) (hab : dist a b ≤ τ)
    (hc : dist (f a) c ≤ A) (hd : dist (f b) d ≤ B) :
    lam⁻¹ * t - (2 * ε + A + B + lam * τ / 2) ≤ gromovProduct (f o) c d := by
  have h₁ := (hf.2.2 o a).1
  have h₂ := (hf.2.2 o b).1
  rw [ha] at h₁
  rw [hb] at h₂
  have hlam : 0 ≤ lam := zero_le_one.trans hf.1
  have h₃ : dist (f a) (f b) ≤ lam * τ + ε := (hf.2.2 a b).2.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hab hlam) ε)
  have h₄ := dist_triangle (f o) c (f a)
  rw [dist_comm c (f a)] at h₄
  have h₅ := dist_triangle (f o) d (f b)
  rw [dist_comm d (f b)] at h₅
  have h₆ := dist_triangle4 c (f a) (f b) d
  rw [dist_comm c (f a)] at h₆
  rw [gromovProduct_eq]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hc, hd, hf.2.1]

private theorem continuousAt_boundary_based [ProperSpace X] [ProperSpace Y]
    {f : X → Y} {o : X} {F : RayBoundary o → RayBoundary (f o)}
    (hX : Hyperbolic X) (hY : Hyperbolic Y) (hf : IsQuasiIsometricEmbedding f)
    (hF : IsBoundaryMap f F) (b : RayBoundary o) :
    ContinuousAt (extendToEndpoints f F) (ofBoundary b) := by
  classical
  obtain ⟨hGX, δX, hδX⟩ := hX
  obtain ⟨hGY, δY, hδY⟩ := hY
  have hτX := uniformTripodFiberBound_of_uniformlySlim hGX δX hδX
  have hτY := uniformTripodFiberBound_of_uniformlySlim hGY δY hδY
  let : TopologicalSpace.MetrizableSpace (EndpointSpace o) :=
    (EndpointSpace.compactHausdorffMetrizable o hGX hτX).2.2
  obtain ⟨lam, ε, hq⟩ := hf
  obtain ⟨M, hM, hmorse⟩ := morse_stability.{v} δY lam ε hδY.1 hq.1 hq.2.1
  obtain ⟨R, hR, himage⟩ := image_ray.{u, v} δY lam ε hδY.1 hq.1 hq.2.1
  choose β hnear hfar hHaus using fun a : GeodesicRay o => himage hGY hδY f hq a
  have hclass (a : GeodesicRay o) : F (RayBoundary.ofRay a) = RayBoundary.ofRay (β a) :=
    (hF a (β a)).2 ((hHaus a).trans_lt ENNReal.ofReal_lt_top)
  let imageRep : PointOrRay o → PointOrRay (f o) :=
    fun a => a.elim (fun x => .inl (f x)) (fun s => .inr (β s))
  have himageRep (a : PointOrRay o) :
      represented (imageRep a) = extendToEndpoints f F (represented a) := by
    cases a with
    | inl x => rfl
    | inr s => exact congrArg ofBoundary (hclass s).symm
  obtain ⟨α, rfl⟩ : ∃ α : GeodesicRay o, RayBoundary.ofRay α = b := Quot.exists_rep b
  apply tendsto_iff_seq_tendsto.2
  intro z hz
  choose a ha using fun n => exists_representative (z n)
  have hprod := (EndpointSpace.tendsto_boundary_iff_product hGX hτX a α).1
    (show Tendsto (fun n => represented (a n)) atTop (𝓝 (ofBoundary (RayBoundary.ofRay α))) by
      simpa only [ha] using hz)
  suffices htarget : Tendsto (fun n => extendedGromovProduct (f o) (imageRep (a n)) (.inr (β α)))
      atTop (𝓝 ⊤) by
    have ht := (EndpointSpace.tendsto_boundary_iff_product hGY hτY
      (fun n => imageRep (a n)) (β α)).2 htarget
    change Tendsto (fun n => represented (imageRep (a n))) atTop
      (𝓝 (ofBoundary (RayBoundary.ofRay (β α)))) at ht
    change Tendsto (fun n => extendToEndpoints f F (z n)) atTop
      (𝓝 (ofBoundary (F (RayBoundary.ofRay α))))
    simpa only [himageRep, ha, ← hclass α] using ht
  apply ENNReal.tendsto_nhds_top_iff_nnreal.2
  intro L
  let C := 2 * ε + (M + 1 + R) + R + lam * (6 * δX) / 2
  have hlam : 0 < lam := zero_lt_one.trans_le hq.1
  let t : Ici (0 : ℝ) := ⟨lam * (max 0 (L.val + C + 1)), by
    exact mul_nonneg hlam.le (le_max_left _ _)⟩
  have hlarge : (L : ℝ) < lam⁻¹ * (t : ℝ) - C := by
    change (L : ℝ) < lam⁻¹ * (lam * max 0 ((L : ℝ) + C + 1)) - C
    rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    linarith [le_max_right (0 : ℝ) ((L : ℝ) + C + 1)]
  have hevent := ENNReal.nhds_top_basis.tendsto_right_iff.mp hprod
    (ENNReal.ofReal (t : ℝ)) ENNReal.ofReal_lt_top
  change ∀ᶠ n in atTop,
    ENNReal.ofReal (t : ℝ) < extendedGromovProduct o (a n) (.inr α) at hevent
  obtain ⟨s, hs⟩ := hnear α t
  have bound (A : PointOrRay o)
      (hA : ENNReal.ofReal (t : ℝ) < extendedGromovProduct o A (.inr α)) :
      ∃ x : X, ∃ y : Y,
        dist o x = (t : ℝ) ∧ dist x (α.val t) ≤ 6 * δX ∧
        dist (f x) y ≤ M + 1 + R ∧
        ∀ q : PointOrRay (f o), extendedGromovProduct (f o) (.inl y) q ≤
          extendedGromovProduct (f o) (imageRep A) q := by
    cases A with
    | inl x =>
      obtain ⟨a₀⟩ := hGX o x
      obtain ⟨c₀⟩ := hGY (f o) (f x)
      obtain ⟨r, hr, hclose⟩ := segment_ray_close_of_lt_product hGX hτX a₀ α t hA
      obtain ⟨v, hv⟩ := image_segment_near hq (hmorse hGY hδY) hM a₀ c₀ r
      refine ⟨a₀.val r, c₀.val v, (segment_dist_origin a₀ r).trans hr, hclose,
        hv.trans (le_add_of_nonneg_right hR), fun q => ?_⟩
      have h := extendedGromovProduct_mono_segment c₀ q
        (show v ≤ arcEnd (f o) (f x) from v.property.2)
      change extendedGromovProduct (f o) (.inl (c₀.val v)) q ≤
        extendedGromovProduct (f o) (.inl (f x)) q
      simpa only [c₀.property.2.2] using h
    | inr a₀ =>
      obtain ⟨v, hv⟩ := hnear a₀ t
      exact ⟨a₀.val t, (β a₀).val v, ray_dist_origin a₀ t,
        rays_close_of_lt_product hGX hτX a₀ α t hA,
        hv.trans (le_add_of_nonneg_left (by positivity)), ray_sample_le_product (β a₀) v⟩
  filter_upwards [hevent] with n hn
  obtain ⟨x, y, hx, hclose, hy, hmono⟩ := bound (a n) hn
  have hlower := image_product_lower_bound hq o x (α.val t) hx (ray_dist_origin α t)
    hclose hy hs
  have hreal := hlarge.trans_le hlower
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ((ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg L).trans_lt hreal)).2 hreal).trans_le ?_
  rw [← extendedGromovProduct_points]
  refine (hmono (.inl ((β α).val s))).trans ?_
  rw [extendedGromovProduct_comm (f o) (imageRep (a n)),
    extendedGromovProduct_comm (f o) (imageRep (a n))]
  exact ray_sample_le_product (β α) s _

/-- The extension is continuous at every ray class, with any target origin. -/
theorem continuousAt_boundary : ExtensionSpec.continuousAt_boundary.{u, v} := by
  intro X Y _ _ _ _ f o p F hX hY hf hF b
  let := EndpointSpaceSpec.boundaryTopology (f o)
  let := EndpointSpaceSpec.boundaryTopology p
  obtain ⟨F₀, hF₀, _⟩ := boundaryMap_existsUnique hX hY hf o (f o)
  obtain ⟨hG, δ, hδ⟩ := hY
  have hτ := uniformTripodFiberBound_of_uniformlySlim hG δ hδ
  have hκ := productInequality_of_uniformTripodFiberBound hG hτ
  obtain ⟨e, e', he, he', hrep⟩ := EndpointSpace.exists_changeOrigin
    (o := f o) (p := p) hG (hκ (f o)) (hκ p) hτ
  have hrebase : IsRayRebase e'.toEquiv := fun r s => (hrep r s).2.1
  have hid : IsRayRebase (Equiv.refl (RayBoundary o)) := by
    intro r s
    exact RayBoundary.ofRay_eq_iff r s
  have hcomp := boundaryMap_rebase hf hF₀ hF hid hrebase
  have hcomm : e ∘ extendToEndpoints f F₀ = extendToEndpoints f F := by
    funext z
    cases z with
    | ofPoint x => exact he (f x)
    | ofBoundary c =>
      exact (he' (F₀ c)).trans (congrArg ofBoundary (congrFun hcomp c))
  change ContinuousAt (extendToEndpoints f F) (ofBoundary b)
  rw [← hcomm]
  exact e.continuous.continuousAt.comp (continuousAt_boundary_based hX ⟨hG, δ, hδ⟩ hf hF₀ b)

/-- Compactness of the source boundary upgrades the continuous injective map to an embedding. -/
theorem boundaryMap_isEmbedding : ExtensionSpec.boundaryMap_isEmbedding.{u, v} := by
  intro X Y _ _ _ _ f o p F hX hY hf hF
  let := EndpointSpaceSpec.boundaryTopology o
  let := EndpointSpaceSpec.boundaryTopology p
  obtain ⟨hGX, δX, hδX⟩ := hX
  obtain ⟨hGY, δY, hδY⟩ := hY
  have hτX := uniformTripodFiberBound_of_uniformlySlim hGX δX hδX
  have hτY := uniformTripodFiberBound_of_uniformlySlim hGY δY hδY
  let : CompactSpace (RayClassSpec.RayBoundary o) := (EndpointSpace.boundary_compactHausdorffMetrizable o hGX hτX).1
  let : T2Space (RayClassSpec.RayBoundary p) := (EndpointSpace.boundary_compactHausdorffMetrizable p hGY hτY).2.1
  have hcont : Continuous F := by
    apply (EndpointSpace.ofBoundary_isEmbedding (o := p)).isInducing.continuous_iff.2
    apply continuous_iff_continuousAt.mpr
    intro c
    exact (continuousAt_boundary ⟨hGX, δX, hδX⟩ ⟨hGY, δY, hδY⟩ hf hF c).comp
      (EndpointSpace.ofBoundary_isEmbedding (o := o)).continuous.continuousAt
  exact (hcont.isClosedEmbedding (boundaryMap_injective hf hF)).isEmbedding

end Geo05
