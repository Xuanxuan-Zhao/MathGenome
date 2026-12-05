import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
namespace Geo06.TangentBundleRealization

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.ProductData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Set Filter OpenPartialHomeomorph
open scoped Topology ContDiff

open private chart_germ_of_compatible compatible_of_chart_germs
  coordinateExtension_comp coordinateExtension_precomp
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

universe u v

noncomputable section

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} (TB : SmoothManifolds.TangentBundleData.TangentBundleStructure S)

private abbrev BundleTotal (S : SmoothManifold n a M) :=
  Bundle.TotalSpace (Euclidean n) (TangentSpace S)

private def totalEquiv : BundleTotal S ≃ SmoothManifolds.TangentBundleData.TotalSpace S where
  toFun z := ⟨z.proj, z.snd⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv := by rintro ⟨p, v⟩; rfl
  right_inv := by rintro ⟨p, v⟩; rfl

private abbrev bundleTopology : TopologicalSpace (BundleTotal S) :=
  TopologicalSpace.induced totalEquiv TB.topology

local macro "with_topologies " tb:term:max " in " t:term : term =>
  `(letI := bundleTopology $tb
    letI := SmoothManifolds.TangentBundleData.TangentBundleStructure.topology $tb
    $t)

private def totalHomeomorph :
    with_topologies TB in BundleTotal S ≃ₜ SmoothManifolds.TangentBundleData.TotalSpace S :=
  with_topologies TB in
  { toEquiv := totalEquiv
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr (by
      change Continuous
        (totalEquiv ∘ totalEquiv.symm : SmoothManifolds.TangentBundleData.TotalSpace S → _)
      rw [Equiv.self_comp_symm]
      exact continuous_id) }

private theorem product_modelSet :
    modelSet (n + n) (productKind n a n .euclidean) = modelSet (n + n) a := by
  cases a <;> cases n <;> simp [productKind, modelSet, halfSpaceSet]

private def bundleCoordinates :
    ProductCoordinates n a n .euclidean (productKind n a n .euclidean) where
  linearEquiv := TB.productCoordinates.linearEquiv
  mem_model z := by rw [product_modelSet]; exact TB.productCoordinates.mem_model z

private abbrev TangentChart :=
  @ModelChart (n+n) a (SmoothManifolds.TangentBundleData.TotalSpace S) TB.topology

private def transportedChart (d : TangentChart TB) :
    with_topologies TB in ModelChart (n+n) (productKind n a n .euclidean) (BundleTotal S) :=
  with_topologies TB in
  ((totalHomeomorph TB).toOpenPartialHomeomorph.trans d).transHomeomorph
    (Homeomorph.setCongr product_modelSet.symm)

@[simp] private theorem transportedChart_source
    (d : TangentChart TB) (z : BundleTotal S) :
    z ∈ (transportedChart TB d).source ↔ totalHomeomorph TB z ∈ d.source := by
  simp [transportedChart, transHomeomorph_eq_trans]

@[simp] private theorem transportedChart_val
    (d : TangentChart TB) (z : BundleTotal S) :
    ((transportedChart TB d) z).val = (d (totalHomeomorph TB z)).val := rfl

private def transportedAtlas :
    with_topologies TB in Set (ModelChart (n+n) (productKind n a n .euclidean) (BundleTotal S)) :=
  transportedChart TB '' TB.smoothAtlas

private theorem transportedAtlas_isContDiffAtlas :
    with_topologies TB in IsContDiffAtlas (⊤ : ℕ∞) (transportedAtlas TB) :=
  with_topologies TB in by
  constructor
  · intro z
    obtain ⟨d, hd, hz⟩ := TB.manifold.smoothStructure.property.1.1 (totalHomeomorph TB z)
    exact ⟨transportedChart TB d, ⟨d, hd, rfl⟩, (transportedChart_source TB d z).mpr hz⟩
  · have transition (d e : TangentChart TB)
        (hd : d ∈ TB.smoothAtlas) (he : e ∈ TB.smoothAtlas) (z : BundleTotal S)
        (hdz : z ∈ (transportedChart TB d).source)
        (hez : z ∈ (transportedChart TB e).source) :
        ChartContDiffAt (⊤ : ℕ∞) (transportedChart TB d) (transportedChart TB e) id z :=
      coordinateExtension_precomp (totalHomeomorph TB) (totalHomeomorph TB).continuous.continuousAt
        (chart_germ_of_compatible (TB.manifold.smoothStructure.property.1.2 d hd e he)
          ((transportedChart_source TB d z).mp hdz) ((transportedChart_source TB e z).mp hez))
    rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
    exact compatible_of_chart_germs (transition d e hd he) (transition e d he hd)

private def bundleManifold :
    with_topologies TB in SmoothManifold (n+n) (productKind n a n .euclidean) (BundleTotal S) :=
  with_topologies TB in
  { topologicalManifold :=
      { hausdorff := @Topology.IsEmbedding.t2Space _ _ _ _
          TB.manifold.topologicalManifold.hausdorff _ (totalHomeomorph TB).isEmbedding
        secondCountable := @Homeomorph.secondCountableTopology _ _ _ _
          TB.manifold.topologicalManifold.secondCountable (totalHomeomorph TB)
        atlas := transportedAtlas TB
        covers := (transportedAtlas_isContDiffAtlas TB).1 }
    smoothStructure := ⟨maximalExtension (⊤ : ℕ∞) (transportedAtlas TB),
      Geo06.SmoothAtlases.maximalExtension_isMaximal (transportedAtlas_isContDiffAtlas TB)⟩ }

private theorem transportedChart_mem
    (d : TangentChart TB) (hd : d ∈ TB.smoothAtlas) :
    with_topologies TB in transportedChart TB d ∈ (bundleManifold TB).smoothStructure.val :=
  with_topologies TB in
  Geo06.SmoothAtlases.subset_maximalExtension (transportedAtlas_isContDiffAtlas TB)
    ⟨d, hd, rfl⟩

private theorem smooth_to_tangent :
    with_topologies TB in IsSmoothMap (bundleManifold TB) TB.manifold (totalHomeomorph TB) :=
  with_topologies TB in by
  intro z
  obtain ⟨d, hd, hz⟩ := TB.manifold.smoothStructure.property.1.1 (totalHomeomorph TB z)
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    (bundleManifold TB).smoothStructure.property.1 TB.manifold.smoothStructure.property.1 _ z).mpr
  exact ⟨(totalHomeomorph TB).continuous.continuousAt, _, transportedChart_mem TB d hd,
    d, hd, (transportedChart_source TB d z).mpr hz, hz,
    univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, Eventually.of_forall (fun _ => rfl)⟩

private theorem smooth_from_tangent :
    with_topologies TB in IsSmoothMap TB.manifold (bundleManifold TB) (totalHomeomorph TB).symm :=
  with_topologies TB in by
  intro z
  obtain ⟨d, hd, hz⟩ := TB.manifold.smoothStructure.property.1.1 z
  have hs : (totalHomeomorph TB).symm z ∈ (transportedChart TB d).source := by
    simp [hz]
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    TB.manifold.smoothStructure.property.1 (bundleManifold TB).smoothStructure.property.1 _ z).mpr
  exact ⟨(totalHomeomorph TB).symm.continuous.continuousAt, d, hd,
    _, transportedChart_mem TB d hd, hz, hs,
    univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn,
    Eventually.of_forall (fun y => by simp)⟩

private theorem productChart_source_eq {k : ModelKind}
    (C : ProductCoordinates n a n .euclidean k) (c : ModelChart n a M) :
    (productChart C c (fiberChart n)).source = c.source ×ˢ (univ : Set (Euclidean n)) := by
  simp only [productChart, ← transHomeomorph_eq_trans, transHomeomorph_source]
  rfl

private theorem productChart_target_eq {k : ModelKind}
    (C : ProductCoordinates n a n .euclidean k) (c : ModelChart n a M) :
    (productChart C c (fiberChart n)).target =
      C.homeomorph '' (c.target ×ˢ (univ : Set (ModelSpace n .euclidean))) := by
  rw [productChart, OpenPartialHomeomorph.trans_target'']
  simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter]
  rfl

private def trivializationChart (i : TangentIndex S) :
    with_topologies TB in OpenPartialHomeomorph (BundleTotal S) (M × Euclidean n) :=
  with_topologies TB in
  ((totalHomeomorph TB).toOpenPartialHomeomorph.trans (TB.chart i.val i.property)).trans
    (productChart TB.productCoordinates i.val (fiberChart n)).symm

private theorem trivializationChart_source (i : TangentIndex S) :
    with_topologies TB in
    (trivializationChart TB i).source = Bundle.TotalSpace.proj ⁻¹' i.val.source :=
  with_topologies TB in by
  let d := TB.chart i.val i.property
  let P := productChart TB.productCoordinates i.val (fiberChart n)
  have ht : d.target = P.target := by
    rw [productChart_target_eq, TB.chart_target]
  ext z
  change (z ∈ (totalHomeomorph TB).toOpenPartialHomeomorph.source ∩
    (totalHomeomorph TB).toOpenPartialHomeomorph ⁻¹' d.source ∧
    d (totalHomeomorph TB z) ∈ P.target) ↔ z.proj ∈ i.val.source
  rw [← ht]
  constructor
  · rintro ⟨⟨_, hz⟩, _⟩
    change totalHomeomorph TB z ∈ d.source at hz
    rw [show d.source = SmoothManifolds.TangentBundleData.projection S ⁻¹' i.val.source
      from TB.chart_source i.val i.property] at hz
    exact hz
  · intro hz
    have hzd : totalHomeomorph TB z ∈ d.source := by
      rw [show d.source = SmoothManifolds.TangentBundleData.projection S ⁻¹' i.val.source
        from TB.chart_source i.val i.property]
      exact hz
    exact ⟨⟨mem_univ _, hzd⟩, d.map_source hzd⟩

private theorem trivializationChart_target (i : TangentIndex S) :
    with_topologies TB in
    (trivializationChart TB i).target = i.val.source ×ˢ (univ : Set (Euclidean n)) :=
  with_topologies TB in by
  let d := TB.chart i.val i.property
  let P := productChart TB.productCoordinates i.val (fiberChart n)
  have ht : d.target = P.target := by
    rw [productChart_target_eq, TB.chart_target]
  change (((totalHomeomorph TB).toOpenPartialHomeomorph.trans d).trans P.symm).target = _
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
  simp only [Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_symm, ht]
  calc
    _ = P.source := inter_eq_left.mpr (fun z hz => P.map_source hz)
    _ = _ := productChart_source_eq _ _

private theorem trivializationChart_apply (i : TangentIndex S) (z : BundleTotal S)
    (hz : z.proj ∈ i.val.source) :
    (trivializationChart TB i) z =
      (z.proj, TB.fiberCoordinates.equiv i.val i.property z.proj hz z.snd) :=
  with_topologies TB in by
  let v := TB.fiberCoordinates.equiv i.val i.property z.proj hz z.snd
  let P := productChart TB.productCoordinates i.val (fiberChart n)
  have heq : TB.chart i.val i.property (totalHomeomorph TB z) = P (z.proj, v) :=
    Subtype.ext (TB.chart_apply i.val i.property (totalHomeomorph TB z) hz)
  change P.symm (TB.chart i.val i.property (totalHomeomorph TB z)) = (z.proj, v)
  rw [heq, P.left_inv (by rw [productChart_source_eq]; exact ⟨hz, mem_univ _⟩)]

private def trivialization (i : TangentIndex S) :
    with_topologies TB in Bundle.Trivialization (Euclidean n)
      (Bundle.TotalSpace.proj : BundleTotal S → M) :=
  with_topologies TB in
  { toOpenPartialHomeomorph := trivializationChart TB i
    baseSet := i.val.source
    open_baseSet := i.val.open_source
    source_eq := trivializationChart_source TB i
    target_eq := trivializationChart_target TB i
    proj_toFun := by
      intro z hz
      change z ∈ (trivializationChart TB i).source at hz
      rw [trivializationChart_source] at hz
      exact congrArg Prod.fst (trivializationChart_apply TB i z hz) }

private theorem trivialization_coordinates (i : TangentIndex S) (p : M)
    (hp : p ∈ i.val.source) (v : TangentSpace S p) :
    ((trivialization TB i) ⟨p, v⟩).2 = TB.fiberCoordinates.equiv i.val i.property p hp v :=
  congrArg Prod.snd (trivializationChart_apply TB i ⟨p, v⟩ hp)

private theorem trivialization_linear (i : TangentIndex S) :
    with_topologies TB in (trivialization TB i).IsLinear ℝ :=
  with_topologies TB in
  { linear := fun p hp => by
      change IsLinearMap ℝ (fun v : TangentSpace S p =>
        ((trivialization TB i) ⟨p, v⟩).2)
      simp only [trivialization_coordinates TB i p hp]
      exact (TB.fiberCoordinates.equiv i.val i.property p hp).toLinearMap.isLinear }

attribute [local instance] trivialization_linear

private theorem originalChart_mem (i : TangentIndex S) :
    TB.chart i.val i.property ∈ TB.smoothAtlas :=
  with_topologies TB in by
  have hA := TB.manifold.smoothStructure.property
  have hmax := hA.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hA.1)
    (Geo06.SmoothAtlases.subset_maximalExtension hA.1)
  change TB.chart i.val i.property ∈ TB.manifold.smoothStructure.val
  rw [← hmax]
  intro d hd
  rw [TB.maximalAtlas] at hd
  exact Geo06.SmoothAtlases.contDiffCompatible_symm
    (hd _ ⟨i.val, i.property, rfl⟩)

private theorem bundleChart_mem_source (i : TangentIndex S) (c : ModelChart n a M)
    (z : BundleTotal S) :
    with_topologies TB in
    z ∈ (bundleChart (bundleCoordinates TB) (trivialization TB i) c).source ↔
      z.proj ∈ i.val.source ∧ z.proj ∈ c.source :=
  with_topologies TB in by
  change (z ∈ (trivializationChart TB i).source ∧
    (trivializationChart TB i) z ∈
      (productChart (bundleCoordinates TB) c (fiberChart n)).source) ↔ _
  rw [trivializationChart_source, productChart_source_eq]
  change (z.proj ∈ i.val.source ∧
    ((trivializationChart TB i) z).1 ∈ c.source ∧
    ((trivializationChart TB i) z).2 ∈ (univ : Set (Euclidean n))) ↔ _
  constructor
  · rintro ⟨hi, hc, _⟩
    rw [trivializationChart_apply TB i z hi] at hc
    exact ⟨hi, hc⟩
  · rintro ⟨hi, hc⟩
    exact ⟨hi, by rw [trivializationChart_apply TB i z hi]; exact hc, mem_univ _⟩

private theorem bundleChart_apply (i : TangentIndex S) (c : ModelChart n a M)
    (z : BundleTotal S) (hz : z.proj ∈ i.val.source) :
    with_topologies TB in
    (bundleChart (bundleCoordinates TB) (trivialization TB i) c z).val =
      (bundleCoordinates TB).linearEquiv ((c z.proj).val, ((trivialization TB i) z).2) :=
  with_topologies TB in by
  change (bundleCoordinates TB).linearEquiv
    ((c ((trivialization TB i) z).1).val, ((trivialization TB i) z).2) = _
  rw [(trivialization TB i).coe_fst' hz]

private theorem change_baseCoordinates {X : Type v} [TopologicalSpace X]
    (C : ProductCoordinates n a n .euclidean (productKind n a n .euclidean))
    (p : X → M) (v : X → Euclidean n) (z : X) (hp : ContinuousAt p z)
    {c d : ModelChart n a M} (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (hcz : p z ∈ c.source) (hdz : p z ∈ d.source)
    {f g : X → Euclidean (n+n)}
    (hf : f =ᶠ[𝓝 z] (fun y => C.linearEquiv ((c (p y)).val, v y)))
    (hg : g =ᶠ[𝓝 z] (fun y => C.linearEquiv ((d (p y)).val, v y))) :
    LocalCoordinateExtension (⊤ : ℕ∞) f g z := by
  obtain ⟨U, hU, hzU, G, hG, hEq⟩ := chart_germ_of_compatible
    (S.smoothStructure.property.1.2 c hc d hd) hcz hdz
  let F : Euclidean (n+n) → Euclidean n := fun w => (C.linearEquiv.symm w).1
  let V : Euclidean (n+n) → Euclidean n := fun w => (C.linearEquiv.symm w).2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := C.linearEquiv.symm.contDiff.fst
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := C.linearEquiv.symm.contDiff.snd
  refine ⟨F ⁻¹' U, hU.preimage hF.continuous, ?_,
    fun w => C.linearEquiv (G (F w), V w),
    C.linearEquiv.contDiff.comp_contDiffOn ((hG.comp hF.contDiffOn
      (fun _ hy => hy)).prodMk hV.contDiffOn), ?_⟩
  · change F (f z) ∈ U
    simpa only [hf.eq_of_nhds, F, ContinuousLinearEquiv.symm_apply_apply] using hzU
  · filter_upwards [hf, hg, hEq.comp_tendsto hp] with y hyf hyg hyG
    change G (c (p y)).val = (d (p y)).val at hyG
    simp only [hyf, hyg, F, V, ContinuousLinearEquiv.symm_apply_apply, hyG]

private theorem bundleChart_mem (i : TangentIndex S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val)
    (hproj : with_topologies TB in Continuous (Bundle.TotalSpace.proj : BundleTotal S → M)) :
    with_topologies TB in
    bundleChart (bundleCoordinates TB) (trivialization TB i) c ∈
      (bundleManifold TB).smoothStructure.val :=
  with_topologies TB in by
  let e := bundleChart (bundleCoordinates TB) (trivialization TB i) c
  let t := transportedChart TB (TB.chart i.val i.property)
  have ht := transportedChart_mem TB _ (originalChart_mem TB i)
  have ht_value (y : BundleTotal S) (hy : y.proj ∈ i.val.source) :
      (t y).val = (bundleCoordinates TB).linearEquiv
        ((i.val y.proj).val, ((trivialization TB i) y).2) := by
    change ((transportedChart TB (TB.chart i.val i.property)) y).val = _
    rw [transportedChart_val, TB.chart_apply i.val i.property (totalHomeomorph TB y) hy]
    have hcoord := congrArg Prod.snd (trivializationChart_apply TB i y hy)
    exact congrArg (fun v => TB.productCoordinates.linearEquiv ((i.val y.proj).val, v))
      hcoord.symm
  have ht_source (z : BundleTotal S) : z ∈ t.source ↔ z.proj ∈ i.val.source := by
    change z ∈ (transportedChart TB (TB.chart i.val i.property)).source ↔ _
    rw [transportedChart_source, TB.chart_source]
    rfl
  change e ∈ maximalExtension (⊤ : ℕ∞) (transportedAtlas TB)
  rintro d ⟨d₀, hd₀, rfl⟩
  have hd := transportedChart_mem TB d₀ hd₀
  apply compatible_of_chart_germs
  · intro z hez hdz
    obtain ⟨hi, hcz⟩ := (bundleChart_mem_source TB i c z).mp hez
    have htz := (ht_source z).mpr hi
    have hchange := chart_germ_of_compatible
      ((bundleManifold TB).smoothStructure.property.1.2 t ht _ hd) htz hdz
    apply coordinateExtension_comp hchange
    apply change_baseCoordinates (bundleCoordinates TB) Bundle.TotalSpace.proj
      (fun y => ((trivialization TB i) y).2) z hproj.continuousAt
      hc i.property hcz hi
    · filter_upwards [hproj.continuousAt.preimage_mem_nhds (i.val.open_source.mem_nhds hi)]
        with y hy
      exact bundleChart_apply TB i c y hy
    · filter_upwards [hproj.continuousAt.preimage_mem_nhds (i.val.open_source.mem_nhds hi)]
        with y hy
      exact ht_value y hy
  · intro z hdz hez
    obtain ⟨hi, hcz⟩ := (bundleChart_mem_source TB i c z).mp hez
    have htz := (ht_source z).mpr hi
    have hchange := chart_germ_of_compatible
      ((bundleManifold TB).smoothStructure.property.1.2 _ hd t ht) hdz htz
    refine coordinateExtension_comp ?_ hchange
    apply change_baseCoordinates (bundleCoordinates TB) Bundle.TotalSpace.proj
      (fun y => ((trivialization TB i) y).2) z hproj.continuousAt
      i.property hc hi hcz
    · filter_upwards [hproj.continuousAt.preimage_mem_nhds (i.val.open_source.mem_nhds hi)]
        with y hy
      exact ht_value y hy
    · filter_upwards [hproj.continuousAt.preimage_mem_nhds (i.val.open_source.mem_nhds hi)]
        with y hy
      exact bundleChart_apply TB i c y hy

/-- Inverse bundle coordinates admit smooth parametrizations on the chart domain. -/
private theorem parametrized_smooth {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : TangentIndex S) (h : V → Euclidean n) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (f : M × V → BundleTotal S)
    (hf : with_topologies TB in ∀ q : M × V, q.1 ∈ i.val.source →
      f q = ⟨q.1, (trivialization TB i).symm q.1 (h q.2)⟩)
    (hproj : with_topologies TB in Continuous (Bundle.TotalSpace.proj : BundleTotal S → M)) :
    with_topologies TB in SmoothWithParameters S (bundleManifold TB) f i.val.source :=
  with_topologies TB in by
  let e := trivialization TB i
  intro q hq
  have hqbase : q.1 ∈ e.baseSet := hq
  have hnear : ∀ᶠ y : M × V in 𝓝 q, y.1 ∈ i.val.source :=
    continuous_fst.continuousAt.preimage_mem_nhds (i.val.open_source.mem_nhds hq)
  have hsame : (fun y : M × V => e.toOpenPartialHomeomorph.symm (y.1, h y.2))
      =ᶠ[𝓝 q] f := by
    filter_upwards [hnear] with y hy
    rw [hf y hy, e.mk_symm (show y.1 ∈ e.baseSet from hy)]
  have hcont : ContinuousAt f q :=
    ((e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hqbase)).comp
      (continuous_fst.continuousAt.prodMk
        (hh.continuous.continuousAt.comp continuous_snd.continuousAt))).congr hsame
  refine ⟨hcont, fun c hc d hd hqc hqd => ?_⟩
  let t := bundleChart (bundleCoordinates TB) e c
  have ht := bundleChart_mem TB i c hc hproj
  have hqt : f q ∈ t.source := by
    apply (bundleChart_mem_source TB i c (f q)).mpr
    rw [hf q hq]
    exact ⟨hq, hqc⟩
  obtain ⟨U, hU, hpoint, G, hG, hgerm⟩ :=
    coordinateExtension_precomp f hcont
      (chart_germ_of_compatible
        ((bundleManifold TB).smoothStructure.property.1.2 t ht d hd) hqt hqd)
  let F : Euclidean n × V → Euclidean (n+n) :=
    fun y => (bundleCoordinates TB).linearEquiv (y.1, h y.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (bundleCoordinates TB).linearEquiv.contDiff.comp
      (contDiff_fst.prodMk (hh.comp contDiff_snd))
  have hformula (y : M × V) (hy : y.1 ∈ i.val.source) :
      (t (f y)).val = F ((c y.1).val, y.2) := by
    rw [hf y hy, bundleChart_apply TB i c _ hy]
    change (bundleCoordinates TB).linearEquiv
      ((c y.1).val, (e ⟨y.1, e.symm y.1 (h y.2)⟩).2) = _
    rw [e.apply_mk_symm (show y.1 ∈ e.baseSet from hy)]
  refine ⟨F ⁻¹' U, hU.preimage hF.continuous, ?_, G ∘ F,
    hG.comp hF.contDiffOn (fun _ hy => hy), ?_⟩
  · change F ((c q.1).val, q.2) ∈ U
    rw [← hformula q hq]
    exact hpoint
  · filter_upwards [hnear, hgerm] with y hy hGy
    change G (F ((c y.1).val, y.2)) = (d (f y)).val
    rw [← hformula y hy]
    exact hGy

private theorem projection_smooth
    (hp : with_topologies TB in IsSmoothMap TB.manifold S
      (SmoothManifolds.TangentBundleData.projection S)) :
    with_topologies TB in IsSmoothMap (bundleManifold TB) S
      (Bundle.TotalSpace.proj : BundleTotal S → M) :=
  with_topologies TB in
  Geo06.ManifoldMaps.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    TB.manifold.smoothStructure.property.1.1
    (totalHomeomorph TB) (SmoothManifolds.TangentBundleData.projection S)
    (smooth_to_tangent TB) hp

private theorem zero_smooth
    (hz : with_topologies TB in IsSmoothMap S TB.manifold
      (SmoothManifolds.TangentBundleData.zeroSection S)) :
    with_topologies TB in IsSmoothMap S (bundleManifold TB)
      (fun p => (⟨p, 0⟩ : BundleTotal S)) :=
  with_topologies TB in
  Geo06.ManifoldMaps.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    TB.manifold.smoothStructure.property.1.1
    (SmoothManifolds.TangentBundleData.zeroSection S) (totalHomeomorph TB).symm
    hz (smooth_from_tangent TB)

private def smoothBundle
    (hp : with_topologies TB in IsSmoothMap TB.manifold S
      (SmoothManifolds.TangentBundleData.projection S))
    (hz : with_topologies TB in IsSmoothMap S TB.manifold
      (SmoothManifolds.TangentBundleData.zeroSection S)) :
    with_topologies TB in
    SmoothVectorBundle S n (TangentIndex S) (TangentSpace S) :=
  with_topologies TB in by
  have hs := projection_smooth TB hp
  have hproj : Continuous (Bundle.TotalSpace.proj : BundleTotal S → M) :=
    continuous_iff_continuousAt.mpr fun z => (hs z).1
  refine {
    baseSet := fun i => i.val.source
    covers := ?_
    trivialization := trivialization TB
    trivialization_baseSet := fun _ => rfl
    linear := trivialization_linear TB
    coordinates := bundleCoordinates TB
    totalManifold := bundleManifold TB
    chart_mem := fun i c hc => bundleChart_mem TB i c hc hproj
    projection_smooth := hs
    zero_smooth := zero_smooth TB hz
    add_smooth := ?_
    smul_smooth := ?_ }
  · intro p
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    exact ⟨⟨c, hc⟩, hp⟩
  · intro i
    let e := trivialization TB i
    apply parametrized_smooth TB i (fun v => v.1 + v.2)
      (contDiff_fst.add contDiff_snd) _ _ hproj
    intro q hq
    have he : q.1 ∈ e.baseSet := hq
    apply congrArg (Bundle.TotalSpace.mk (F := Euclidean n) q.1)
    simpa only [Bundle.Trivialization.symmₗ_apply e (R := ℝ) he] using
      ((e.symmₗ ℝ q.1).map_add q.2.1 q.2.2).symm
  · intro i
    let e := trivialization TB i
    apply parametrized_smooth TB i (fun v => v.1 • v.2)
      (contDiff_fst.smul contDiff_snd) _ _ hproj
    intro q hq
    have he : q.1 ∈ e.baseSet := hq
    apply congrArg (Bundle.TotalSpace.mk (F := Euclidean n) q.1)
    simpa only [Bundle.Trivialization.symmₗ_apply e (R := ℝ) he] using
      ((e.symmₗ ℝ q.1).map_smul q.2.1 q.2.2).symm

/-- The derivation tangent bundle, realized on the same fibers and with the
transported canonical topology and smooth structure. -/
theorem exists_tangentRealization_conditional.{base}
    (hp : Specs.Geo06.TangentBundleStructure.projection_smoothType.{base})
    (hz : Specs.Geo06.TangentBundleStructure.zero_smoothType.{base}) :
    Specs.Geo06.TangentBundleRealization.exists_tangentRealizationType.{base} := by
  intro n a M _ S TB
  exact ⟨{
    space := ⟨bundleTopology TB, smoothBundle TB (hp S TB) (hz S TB)⟩
    baseSet := fun _ => rfl
    coordinates := trivialization_coordinates TB
    smooth_to_original := smooth_to_tangent TB
    smooth_from_original := smooth_from_tangent TB }⟩

end

end Geo06.TangentBundleRealization

universe v8_closure_3811bdf43d624e2f_u0
theorem _root_.«Geo06».«TangentBundleRealization».«exists_tangentRealization» : _root_.«Specs».«Geo06».«TangentBundleRealization».«exists_tangentRealizationType».{v8_closure_3811bdf43d624e2f_u0} :=
  @_root_.«Geo06».«TangentBundleRealization».«exists_tangentRealization_conditional».{v8_closure_3811bdf43d624e2f_u0} (@_root_.«Geo06».«TangentBundleStructure».«projection_smooth».{v8_closure_3811bdf43d624e2f_u0}) (@_root_.«Geo06».«TangentBundleStructure».«zero_smooth».{v8_closure_3811bdf43d624e2f_u0})
