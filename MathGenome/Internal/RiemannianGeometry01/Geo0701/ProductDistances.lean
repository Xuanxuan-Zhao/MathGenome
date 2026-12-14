import MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProduct
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductDistances
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanLineDistance
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701.ProductDistances

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.PartitionData SmoothManifolds.ProductData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.CurveData P202.DistanceData
  P202.CompleteExponentialData P202.CompletenessData
open P202.Geometry
open P202.Geometry.KillingHopf (cross_postcompose)
open P202.Geometry.KillingHopf.Transport
open Set Filter
open scoped Topology

universe u v

variable {m : ℕ} {N : Type u} [TopologicalSpace N]
  {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
  {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P}

theorem connected_factor : Geo0701Specs.ProductDistances.connected_factor.{u} := by
  intro m N _ _ S g P h _
  exact (show Function.Surjective (Prod.snd : ℝ × N → N) from
    fun y => ⟨(0, y), rfl⟩).connectedSpace continuous_snd

private theorem scalarDerivative_comp {n k : ℕ} {M : Type u} {Q : Type v}
    [TopologicalSpace M] [TopologicalSpace Q]
    {A : SmoothManifold n .euclidean M} {B : SmoothManifold k .euclidean Q}
    {f : M → Q} (hf : IsSmoothMap A B f) {r : Q → ℝ} (p : M)
    (hr : ScalarContDiffAt (⊤ : ℕ∞) B.smoothStructure.val r (f p))
    (v : TangentSpace A p) :
    scalarDerivative B r (f p) (tangentPush A B f hf p v) =
      scalarDerivative A (r ∘ f) p v := by
  classical
  have hrs := scalar_comp_at (hf p) hr
  apply tangentPush_spec A B f hf p v
    (scalarGerm B r (f p)) (scalarGerm A (r ∘ f) p) r
  · simp [scalarGerm, hr]
  · simp [scalarGerm, hrs]

private theorem standard_coordinate_smooth {L : SmoothManifold 1 .euclidean ℝ}
    {gL : RiemannianMetric L} (hL : IsStandardRealLine L gL) (x : ℝ) :
    ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val (fun y : ℝ => y) x := by
  obtain ⟨e, he, hsource, _, hcoord⟩ := hL.1
  exact SmoothManifolds.scalarContDiffAt_of_chart L.smoothStructure.property.1 he
    (by simp [hsource])
    (show ∃ U, IsOpen U ∧ (e x).val ∈ U ∧
        ∃ F : Euclidean 1 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
          (fun y => F (e y).val) =ᶠ[𝓝 x] (fun y : ℝ => y) from
      ⟨univ, isOpen_univ, mem_univ _, (fun z => z 0),
        (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,
        Eventually.of_forall hcoord⟩)

private theorem pairing_projections {L : SmoothManifold 1 .euclidean ℝ}
    {gL : RiemannianMetric L} (hL : IsStandardRealLine L gL)
    (hf : IsSmoothMap P L Prod.fst) (hs : IsSmoothMap P S Prod.snd)
    (hm : ∀ p v w, pairing h p v w =
      (Geo0701Specs.RealProduct.tangentProjections S P hs p v).1 *
        (Geo0701Specs.RealProduct.tangentProjections S P hs p w).1 +
      pairing g p.2 (Geo0701Specs.RealProduct.tangentProjections S P hs p v).2
        (Geo0701Specs.RealProduct.tangentProjections S P hs p w).2)
    (p : ℝ × N) (v w : TangentSpace P p) :
    pairing h p v w =
      pairing gL p.1 (tangentPush P L Prod.fst hf p v)
        (tangentPush P L Prod.fst hf p w) +
      pairing g p.2 (tangentPush P S Prod.snd hs p v)
        (tangentPush P S Prod.snd hs p w) := by
  rw [hL.2, scalarDerivative_comp hf p (standard_coordinate_smooth hL p.1),
    scalarDerivative_comp hf p (standard_coordinate_smooth hL p.1)]
  have he := crossDifferential_unique P S Prod.snd hs p _ _
    (tangentPush_spec P S Prod.snd hs p) (SmoothManifolds.differential_spec P S Prod.snd hs p)
  rw [he]
  exact hm p v w

section Comparison

variable {n k : ℕ} {M : Type u} {Q : Type v} [TopologicalSpace M] [TopologicalSpace Q]
  {A : SmoothManifold n .euclidean M} {B : SmoothManifold k .euclidean Q}
  {gA : RiemannianMetric A} {gB : RiemannianMetric B}

private theorem length_postcompose_le {f : M → Q} (hf : IsSmoothMap A B f)
    (hnorm : ∀ (p : M) (v : TangentSpace A p),
      tangentNorm gB (f p) (tangentPush A B f hf p v) ≤ tangentNorm gA p v)
    {a b : ℝ} (c : PiecewiseC1Curve A a b) :
    length gB (cross_postcompose f hf c) ≤ length gA c := by
  let d := cross_postcompose f hf c
  unfold length
  apply intervalIntegral.integral_mono_ae_restrict c.ordered
    (PiecewiseCurves.speed_integrable gB d) (PiecewiseCurves.speed_integrable gA c)
  change ∀ᵐ t ∂MeasureTheory.volume.restrict (Icc a b), speed gB d t ≤ speed gA c t
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(breakpoints c).finite_toSet.countable.ae_notMem MeasureTheory.volume]
    with t hcorner ht
  change tangentNorm gB ((f ∘ c.toFun) t) (velocity B (f ∘ c.toFun) t) ≤
    tangentNorm gA (c t) (velocity A c t)
  rw [PiecewiseCurves.velocity_eq (cross_hasVelocityAt_postcomp hf
    (PiecewiseCurves.hasVelocityAt_off_breakpoints c ht hcorner)
    _ (tangentPush_spec A B f hf (c t)))]
  exact hnorm _ _

private theorem distance_postcompose_le [PreconnectedSpace M] {f : M → Q}
    (hf : IsSmoothMap A B f)
    (hle : ∀ {a b : ℝ} (c : PiecewiseC1Curve A a b),
      length gB (cross_postcompose f hf c) ≤ length gA c)
    (p q : M) : lengthDistance gB (f p) (f q) ≤ lengthDistance gA p q := by
  have hne : (pathLengths gA p q).Nonempty :=
    (LengthDistance.pathLengths_nonempty_iff gA p q).mpr ((LengthDistance.path_exists A p q).mpr
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _))
  apply le_csInf hne
  rintro l ⟨a, b, c, rfl, rfl, rfl⟩
  exact (CompleteExponentialMinimizers.lengthDistance_le_length gB
    (cross_postcompose f hf c)).trans (hle c)

end Comparison

theorem projection_distances : Geo0701Specs.ProductDistances.projection_distances.{u} := by
  intro m N _ _ S g P h hp p q
  obtain ⟨L, gL, C, hL, hatlas, hf, hs, _, hm⟩ := hp
  have hpair := pairing_projections hL hf hs hm
  have hreal := (EuclideanLineDistance.euclidean_line_distance L gL hL.1 hL.2).1
  rw [← hreal]
  constructor
  · refine distance_postcompose_le hf (fun c => length_postcompose_le (gA := h) (gB := gL) hf ?_ c) p q
    intro x v
    apply Real.sqrt_le_sqrt
    rw [hpair]
    exact le_add_of_nonneg_right (SmoothMetrics.pairing_self_nonneg g _ _)
  · refine distance_postcompose_le hs (fun c => length_postcompose_le (gA := h) (gB := g) hs ?_ c) p q
    intro x v
    apply Real.sqrt_le_sqrt
    rw [hpair]
    exact le_add_of_nonneg_left (SmoothMetrics.pairing_self_nonneg gL _ _)

private theorem smooth_slices {L : SmoothManifold 1 .euclidean ℝ}
    (C : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (hatlas : P.smoothStructure.val =
      maximalExtension ⊤ (productAtlas C L.smoothStructure.val S.smoothStructure.val)) :
    (∀ y : N, IsSmoothMap L P (fun t : ℝ => (t, y))) ∧
    (∀ t : ℝ, IsSmoothMap S P (fun y : N => (t, y))) := by
  have hchart (e : ModelChart 1 .euclidean ℝ) (he : e ∈ L.smoothStructure.val)
      (d : ModelChart m .euclidean N) (hd : d ∈ S.smoothStructure.val) :
      productChart C e d ∈ P.smoothStructure.val := by
    rw [hatlas]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.productAtlas_isContDiffAtlas C ⊤ _ _
        L.smoothStructure.property.1 S.smoothStructure.property.1) ⟨e, he, d, hd, rfl⟩
  constructor
  · intro y t
    obtain ⟨e, he, ht⟩ := L.smoothStructure.property.1.1 t
    obtain ⟨d, hd, hy⟩ := S.smoothStructure.property.1.1 y
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      L.smoothStructure.property.1 P.smoothStructure.property.1 (fun x => (x, y)) t).mpr
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt,
      e, he, productChart C e d, hchart e he d hd, ht, ?_, ?_⟩
    · simpa only [SmoothManifolds.productChart_source] using
        (show (t, y) ∈ e.source ×ˢ d.source from ⟨ht, hy⟩)
    · refine ⟨univ, isOpen_univ, mem_univ _,
        fun z => C.linearEquiv (z, (d y).val), ?_, EventuallyEq.rfl⟩
      exact (C.linearEquiv.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  · intro t y
    obtain ⟨e, he, ht⟩ := L.smoothStructure.property.1.1 t
    obtain ⟨d, hd, hy⟩ := S.smoothStructure.property.1.1 y
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 P.smoothStructure.property.1 (fun z => (t, z)) y).mpr
    refine ⟨(continuous_const.prodMk continuous_id).continuousAt,
      d, hd, productChart C e d, hchart e he d hd, hy, ?_, ?_⟩
    · simpa only [SmoothManifolds.productChart_source] using
        (show (t, y) ∈ e.source ×ˢ d.source from ⟨ht, hy⟩)
    · refine ⟨univ, isOpen_univ, mem_univ _,
        fun z => C.linearEquiv ((e t).val, z), ?_, EventuallyEq.rfl⟩
      exact (C.linearEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn

private theorem differential_id_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : SmoothManifold n .euclidean M} {p : M}
    {D : TangentSpace A p →ₗ[ℝ] TangentSpace A p}
    (hD : CrossDifferential A A id p D) (w : TangentSpace A p) : D w = w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro s
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff A p s.val).mp s.property
  exact hD w s s r hr.symm hr.symm

private theorem differential_const_apply {n k : ℕ} {M : Type u} {Q : Type v}
    [TopologicalSpace M] [TopologicalSpace Q]
    {A : SmoothManifold n .euclidean M} {B : SmoothManifold k .euclidean Q}
    {p : M} {q : Q} {D : TangentSpace A p →ₗ[ℝ] TangentSpace B q}
    (hD : CrossDifferential A B (fun _ => q) p D) (w : TangentSpace A p) : D w = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro s
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff B q s.val).mp s.property
  change (D w).val s = 0
  rw [hD w s (algebraMap ℝ (SmoothGerm A p) (r q)) r hr.symm rfl]
  exact SmoothManifolds.derivation_kills_constants (germEvaluation A p) w (r q)

theorem slice_distances : Geo0701Specs.ProductDistances.slice_distances.{u} := by
  intro m N _ _ S g P h hp
  have hle := projection_distances hp
  obtain ⟨L, gL, C, hL, hatlas, hf, hs, _, hm⟩ := hp
  have hpair := pairing_projections hL hf hs hm
  have hreal := (EuclideanLineDistance.euclidean_line_distance L gL hL.1 hL.2).1
  obtain ⟨hleft, hright⟩ := smooth_slices C hatlas
  constructor
  · intro y s t
    apply le_antisymm _ ((hle (s, y) (t, y)).1)
    rw [← hreal]
    let f : ℝ → ℝ × N := fun x => (x, y)
    have hi := hleft y
    change lengthDistance h (f s) (f t) ≤ lengthDistance gL s t
    refine distance_postcompose_le hi (fun c => (KillingHopf.cross_metricPreserving_length
      gL h f hi (tangentPush L P f hi) (tangentPush_spec L P f hi) ?_ c).le) s t
    intro x v w
    rw [hpair]
    have hfst := crossDifferential_comp L P L f Prod.fst hi hf x _ _
      (tangentPush_spec L P f hi x) (tangentPush_spec P L Prod.fst hf (f x))
    have hsnd := crossDifferential_comp L P S f Prod.snd hi hs x _ _
      (tangentPush_spec L P f hi x) (tangentPush_spec P S Prod.snd hs (f x))
    have heF (a : TangentSpace L x) := differential_id_apply hfst a
    have heS (a : TangentSpace L x) := differential_const_apply hsnd a
    simp only [LinearMap.comp_apply] at heF heS
    rw [heF v, heF w, heS v, heS w, SmoothMetrics.pairing_self_zero, add_zero]
  · intro t y z
    apply le_antisymm _ ((hle (t, y) (t, z)).2)
    let f : N → ℝ × N := fun x => (t, x)
    have hi := hright t
    change lengthDistance h (f y) (f z) ≤ lengthDistance g y z
    refine distance_postcompose_le hi (fun c => (KillingHopf.cross_metricPreserving_length
      g h f hi (tangentPush S P f hi) (tangentPush_spec S P f hi) ?_ c).le) y z
    intro x v w
    rw [hpair]
    have hfst := crossDifferential_comp S P L f Prod.fst hi hf x _ _
      (tangentPush_spec S P f hi x) (tangentPush_spec P L Prod.fst hf (f x))
    have hsnd := crossDifferential_comp S P S f Prod.snd hi hs x _ _
      (tangentPush_spec S P f hi x) (tangentPush_spec P S Prod.snd hs (f x))
    have heF (a : TangentSpace S x) := differential_const_apply hfst a
    have heS (a : TangentSpace S x) := differential_id_apply hsnd a
    simp only [LinearMap.comp_apply] at heF heS
    rw [heF v, heF w, heS v, heS w, SmoothMetrics.pairing_self_zero, zero_add]

theorem complete_factor : Geo0701Specs.ProductDistances.complete_factor.{u} := by
  intro m N tN _ S g P h hp hc
  let : ConnectedSpace N := connected_factor hp
  have hs := (slice_distances hp).2 0
  obtain ⟨dN, htN, hdN⟩ := C0101.lengthDistance_metric g
  obtain ⟨dP, htP, hdP, hcP⟩ := hc
  refine ⟨dN, htN, hdN, ?_⟩
  let i : N → ℝ × N := fun y => (0, y)
  have hi : @Isometry _ _ dN.toPseudoEMetricSpace dP.toPseudoEMetricSpace i := by
    apply @Isometry.of_dist_eq _ _ dN.toPseudoMetricSpace dP.toPseudoMetricSpace i
    intro y z
    change @dist _ dP.toDist (0, y) (0, z) = @dist _ dN.toDist y z
    exact (hdP _ _).trans ((hs y z).trans (hdN y z).symm)
  have hrange : range i = Prod.fst ⁻¹' ({0} : Set ℝ) := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨z, hz⟩
      exact (congrArg Prod.fst hz).symm
    · intro ht
      exact ⟨y, Prod.ext ht.symm rfl⟩
  have hclosed : @IsClosed (ℝ × N) dP.toUniformSpace.toTopologicalSpace (range i) := by
    rw [htP, hrange]
    exact isClosed_singleton.preimage continuous_fst
  exact @IsUniformInducing.completeSpace _ _ dN.toUniformSpace dP.toUniformSpace i
    (@Isometry.isUniformInducing _ _ dN.toPseudoEMetricSpace dP.toPseudoEMetricSpace i hi)
    (@IsClosed.isComplete _ dP.toUniformSpace hcP _ hclosed)

end Geo0701.ProductDistances
