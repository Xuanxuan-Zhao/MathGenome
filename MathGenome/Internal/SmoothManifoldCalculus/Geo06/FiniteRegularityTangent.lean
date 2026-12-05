import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity

namespace Geo06.FiniteRegularityTangent

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData
open _root_.SmoothManifolds.TangentBundleData (TangentBundleStructure)
open _root_.SmoothManifolds.FiniteRegularity
  (coordinateDerivative_eq chartDerivative_exists chartDerivative_id chartDerivative_comp
    fiber_coordinates_change fiber_coordinates_class_self tangentMap_local_regular
    exists_smooth_chart_coordinates smooth_jacobian_coordinateDerivative)
open Specs.Geo06.FiniteRegularityTangentBundle (Bundle TotalSpace projection)
open Specs.Geo06.FiniteRegularityTangent
open Set Filter
open scoped Topology ContDiff

set_option linter.style.haveILetI false

universe u v w

theorem tangentClass_eq_iff_conditional : tangentClass_eq_iffType.{u} :=
  _root_.SmoothManifolds.FiniteRegularity.tangentClass_eq_iff

theorem fiberModel_exists_conditional : fiberModel_existsType.{u} :=
  _root_.SmoothManifolds.FiniteRegularity.fiberModel_exists

section Maps
variable {n m l : ℕ} {a b c : ModelKind}
  {M : Type u} {N : Type v} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)}

private theorem atlas_mono {r s : ℕ∞} (hA : IsContDiffAtlas r A) (hs : s ≤ r) :
    IsContDiffAtlas s A := by
  refine ⟨hA.1, fun e he d hd => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨U, hU, hxu, F, hF, heq⟩ := (hA.2 e he d hd).1 x hx
    exact ⟨U, hU, hxu, F, hF.of_le (by exact_mod_cast hs), heq⟩
  · intro x hx
    obtain ⟨U, hU, hxu, F, hF, heq⟩ := (hA.2 e he d hd).2 x hx
    exact ⟨U, hU, hxu, F, hF.of_le (by exact_mod_cast hs), heq⟩

private theorem mapAt_mono {r s : ℕ∞} {f : M → N} {p : M}
    (hf : ManifoldContDiffAt r A B f p) (hs : s ≤ r) :
    ManifoldContDiffAt s A B f p := by
  refine ⟨hf.1, ?_⟩
  intro e he d hd hp hfp
  obtain ⟨U, hU, hpu, F, hF, heq⟩ := hf.2 e he d hd hp hfp
  exact ⟨U, hU, hpu, F, hF.of_le (by exact_mod_cast hs), heq⟩

private theorem jacobian_change_charts (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (f : M → N) (p : M) (hf : ManifoldContDiffAt 1 A B f p)
    (e e' : ModelChart n a M) (d d' : ModelChart m b N)
    (he : e ∈ A) (he' : e' ∈ A) (hd : d ∈ B) (hd' : d' ∈ B)
    (hp : p ∈ e.source) (hp' : p ∈ e'.source)
    (hfp : f p ∈ d.source) (hfp' : f p ∈ d'.source) :
    chartDerivative e d f p = (chartDerivative d' d id (f p)).comp
      ((chartDerivative e' d' f p).comp (chartDerivative e e' id p)) := by
  have h₁ := chartDerivative_comp 1 le_rfl e d' d f id p hp hf.1
    (hf.2 e he d' hd' hp hfp')
    (_root_.SmoothManifolds.chartContDiffAt_of_compatible (hB.2 d' hd' d hd) hfp' hfp)
  have h₂ := chartDerivative_comp 1 le_rfl e e' d' id f p hp continuousAt_id
    (_root_.SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he e' he') hp hp')
    (hf.2 e' he' d' hd' hp' hfp')
  change chartDerivative e d f p = _ at h₁
  change chartDerivative e d' f p = _ at h₂
  rw [h₁, h₂]
  rfl

theorem coordinateDifferential_spec_conditional : coordinateDifferential_specType.{u,v} := by
  intro n m a b M N _ _ A B hA hB f p hf S T
  let := S.group
  let := S.module
  let := T.group
  let := T.module
  let e₀ := (hA.1 p).choose
  let d₀ := (hB.1 (f p)).choose
  have he₀ : e₀ ∈ A := (hA.1 p).choose_spec.1
  have hd₀ : d₀ ∈ B := (hB.1 (f p)).choose_spec.1
  have hp₀ : p ∈ e₀.source := (hA.1 p).choose_spec.2
  have hfp₀ : f p ∈ d₀.source := (hB.1 (f p)).choose_spec.2
  let E := S.coordinates e₀ he₀ hp₀
  let D := T.coordinates d₀ hd₀ hfp₀
  let L := coordinateDifferential hA.1 hB.1 f p S T
  have hbase (z) : D (L z) = chartDerivative e₀ d₀ f p (E z) := D.apply_symm_apply _
  have hL : IsCoordinateDifferential f p S T L := by
    intro e d he hd hp hfp z
    rw [fiber_coordinates_change 1 le_rfl B (f p) T d₀ d hd₀ hd hfp₀ hfp]
    change chartDerivative d₀ d id (f p) (D (L z)) = _
    rw [hbase]
    have hsrc := fiber_coordinates_change 1 le_rfl A p S e e₀ he he₀ hp hp₀ z
    change E z = _ at hsrc
    rw [hsrc, jacobian_change_charts hA hB f p hf e e₀ d d₀ he he₀ hd hd₀ hp hp₀ hfp hfp₀]
    rfl
  refine ⟨hL, fun K hK => LinearMap.ext fun z => D.injective ?_⟩
  exact (hK e₀ d₀ he₀ hd₀ hp₀ hfp₀ z).trans (hL e₀ d₀ he₀ hd₀ hp₀ hfp₀ z).symm

theorem coordinateDifferential_id_conditional : coordinateDifferential_idType.{u} := by
  intro n a M _ A hA p S
  let := S.group
  let := S.module
  exact ((coordinateDifferential_spec_conditional hA hA id p
    (_root_.SmoothManifolds.manifoldContDiff_id 1 A hA p) S S).2 LinearMap.id
    (_root_.SmoothManifolds.FiniteRegularity.coordinateDifferential_id 1 le_rfl A hA p S)).symm

theorem coordinateDifferential_comp_conditional : coordinateDifferential_compType.{u,v,w} := by
  intro n m l a b c M N P _ _ _ A B C hA hB hC f g p hf hg S T U
  let := S.group
  let := S.module
  let := T.group
  let := T.module
  let := U.group
  let := U.module
  have hgf := _root_.SmoothManifolds.manifoldContDiffAt_comp hB.1 hf hg
  apply ((coordinateDifferential_spec_conditional hA hC (g ∘ f) p hgf S U).2 _ ?_).symm
  intro e k he hk hp hgp z
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  have hL := (coordinateDifferential_spec_conditional hA hB f p hf S T).1
  have hK := (coordinateDifferential_spec_conditional hB hC g (f p) hg T U).1
  change U.coordinates k hk hgp
    (coordinateDifferential hB.1 hC.1 g (f p) T U (coordinateDifferential hA.1 hB.1 f p S T z)) = _
  rw [hK d k hd hk hfp hgp, hL e d he hd hp hfp,
    chartDerivative_comp 1 le_rfl e d k f g p hp hf.1
      (hf.2 e he d hd hp hfp) (hg.2 d hd k hk hfp hgp)]
  rfl

theorem coordinateDifferential_germ_conditional : coordinateDifferential_germType.{u,v} := by
  intro n m a b M N _ _ A B hA hB f g p h hf S T z
  have hpg := h.eq_of_nhds
  have hg := _root_.SmoothManifolds.manifoldContDiffAt_congr hf h
  obtain ⟨e, he, hp⟩ := hA.1 p
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  have hgp : g p ∈ d.source := hpg ▸ hfp
  have hderiv : chartDerivative e d f p = chartDerivative e d g p := by
    obtain ⟨F, hF, heF⟩ :=
      chartDerivative_exists 1 le_rfl e d f p (hf.2 e he d hd hp hfp)
    exact (coordinateDerivative_eq e _ p hp _
      ⟨F, hF, heF.trans (h.fun_comp fun q => (d q).val)⟩).symm
  let zf := coordinateDifferential hA.1 hB.1 f p S (T (f p)) z
  let zg := coordinateDifferential hA.1 hB.1 g p S (T (g p)) z
  have heq : (T (f p)).coordinates d hd hfp zf = (T (g p)).coordinates d hd hgp zg :=
    ((coordinateDifferential_spec_conditional hA hB f p hf S (T (f p))).1 e d he hd hp hfp z).trans
      ((congrArg (fun L : Euclidean n →L[ℝ] Euclidean m => L (S.coordinates e he hp z))
        hderiv).trans
        ((coordinateDifferential_spec_conditional hA hB g p hg S (T (g p))).1
          e d he hd hp hgp z).symm)
  have eq_in_chart (q q' : N) (hq : q = q') (hqd : q ∈ d.source) (hq'd : q' ∈ d.source)
      (x : CoordinateTangent B q) (y : CoordinateTangent B q')
      (hxy : (T q).coordinates d hd hqd x = (T q').coordinates d hd hq'd y) :
      (⟨q, x⟩ : TotalSpace B) = ⟨q', y⟩ := by
    subst q'
    let := (T q).group
    let := (T q).module
    exact congrArg (Sigma.mk q) ((T q).coordinates d hd hqd |>.injective hxy)
  exact eq_in_chart (f p) (g p) hpg hfp hgp zf zg heq

theorem coordinateDifferential_restrict_conditional : coordinateDifferential_restrictType.{u,v} := by
  intro n m a b M N _ _ A B hA hB s hs f p hf S S' T
  let := S.group
  let := S.module
  let := S'.group
  let := S'.module
  let := T.group
  let := T.module
  have hAs : IsContDiffAtlas 1 (openSubsetAtlas A s hs) :=
    _root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas 1 A hA s hs
  let j : s → M := Subtype.val
  obtain ⟨e, he, hp⟩ := hA.1 p.val
  let e' := e.subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩
  have he' : e' ∈ openSubsetAtlas A s hs := ⟨⟨p⟩, e, he, rfl⟩
  have hp' : p ∈ e'.source := by
    simpa only [e', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  have hj : ManifoldContDiffAt 1 (openSubsetAtlas A s hs) A j p := by
    apply (_root_.SmoothManifolds.manifoldContDiffAt_iff_oneChart 1 _ _ hAs hA j p).mpr
    exact ⟨continuousAt_subtype_val, e', he', e, he, hp', hp,
      univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, EventuallyEq.rfl⟩
  let K := coordinateDifferential hAs.1 hA.1 j p S' S
  have hK := (coordinateDifferential_spec_conditional hAs hA j p hj S' S).1
  have hId : chartDerivative e' e j p = ContinuousLinearMap.id ℝ (Euclidean n) :=
    coordinateDerivative_eq e' _ p hp' _ ⟨id, hasFDerivAt_id _, EventuallyEq.rfl⟩
  let E := (S'.coordinates e' he' hp').trans (S.coordinates e he hp).symm
  have hEK : E.toLinearMap = K := by
    apply LinearMap.ext
    intro z
    apply (S.coordinates e he hp).injective
    change (S.coordinates e he hp) ((S.coordinates e he hp).symm
      (S'.coordinates e' he' hp' z)) = (S.coordinates e he hp) (K z)
    rw [LinearEquiv.apply_symm_apply, hK e' e he' he hp' hp, hId]
    rfl
  refine ⟨hAs, E, _root_.SmoothManifolds.manifoldContDiffAt_comp hA.1 hj hf,
    hEK.symm ▸ hK, ?_⟩
  rw [hEK]
  exact coordinateDifferential_comp_conditional hAs hA hB j f p hj hf S' S T

theorem tangentMap_covers_conditional : tangentMap_coversType.{u,v} := by
  intro n m a b M N _ _ A B D E hA hB f
  rfl

private theorem chart_apply (D : Bundle A) (e : ModelChart n a M) (he : e ∈ A)
    (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    ((D.chart e he) z).val =
      D.coordinates.linearEquiv ((e z.1).val, (D.fibers z.1).coordinates e he hz z.2) :=
  D.chart_apply e he z hz

private theorem chart_source (D : Bundle A) (e : ModelChart n a M) (he : e ∈ A) :
    (D.chart e he).source = projection A ⁻¹' e.source :=
  D.chart_source e he

theorem tangentMap_chart_conditional : tangentMap_chartType.{u,v} := by
  intro n m a b M N _ _ A B hA hB D E f z hf e d he hd hz hfz
  rw [chart_apply E d hd _ hfz]
  change E.coordinates.linearEquiv
    ((d (f z.1)).val, (E.fibers (f z.1)).coordinates d hd hfz
      (coordinateDifferential hA.1 hB.1 f z.1 (D.fibers z.1) (E.fibers (f z.1)) z.2)) = _
  rw [(coordinateDifferential_spec_conditional hA hB f z.1 hf _ _).1 e d he hd hz hfz z.2]

theorem tangentMap_id_conditional : tangentMap_idType.{u} := by
  intro n a M _ A hA D
  funext z
  change (⟨z.1, coordinateDifferential hA.1 hA.1 id z.1 (D.fibers z.1) (D.fibers z.1) z.2⟩ :
    TotalSpace A) = z
  rw [coordinateDifferential_id_conditional hA z.1 (D.fibers z.1)]
  rfl

theorem tangentMap_comp_conditional : tangentMap_compType.{u,v,w} := by
  intro n m l a b c M N P _ _ _ A B C hA hB hC D E H f g hf hg
  funext z
  simp only [tangentMap, Function.comp_apply]
  apply congrArg (Sigma.mk (g (f z.1)))
  exact DFunLike.congr_fun
    (coordinateDifferential_comp_conditional hA hB hC f g z.1 (hf z.1) (hg (f z.1))
      (D.fibers z.1) (E.fibers (f z.1)) (H.fibers (g (f z.1)))) z.2

private theorem continuousAt_of_chart_extension
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {e : ModelChart n a X} {d : ModelChart m b Y} {f : X → Y} {x : X} {r : ℕ∞}
    (hx : x ∈ e.source) (hsource : ∀ᶠ y in 𝓝 x, f y ∈ d.source)
    (h : ChartContDiffAt r e d f x) : ContinuousAt f x := by
  apply (d.continuousAt_iff_continuousAt_comp_left hsource).mpr
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := h
  have he : ContinuousAt (fun y : X => (e y).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
  have hFat : ContinuousAt F (e x).val :=
    hF.continuousOn.continuousAt (hU.mem_nhds hxU)
  have hcomp : ContinuousAt (fun y : X => F (e y).val) x :=
    hFat.comp' (f := fun y : X => (e y).val) he
  exact hcomp.congr heq

private theorem bundle_atlas_covers (D : Bundle A) (hA : IsAtlas A) :
    @IsAtlas _ _ _ D.topology D.atlas := by
  intro z
  obtain ⟨e, he, hz⟩ := hA z.1
  refine ⟨D.chart e he, ⟨e, he, rfl⟩, ?_⟩
  rwa [chart_source]

private theorem bundle_projection_continuousAt (D : Bundle A) (e : ModelChart n a M)
    (he : e ∈ A) (z : TotalSpace A) (hz : z.1 ∈ e.source) :
    @ContinuousAt _ _ D.topology _ (projection A) z := by
  letI := D.topology
  have hz' : z ∈ (D.chart e he).source := by rwa [chart_source]
  apply continuousAt_of_chart_extension hz' (by
    filter_upwards [(D.chart e he).open_source.mem_nhds hz'] with y hy
    rwa [chart_source] at hy) (r := ⊤)
  let L := D.coordinates.linearEquiv.symm
  refine ⟨univ, isOpen_univ, mem_univ _, fun x => (L x).1,
    (contDiff_fst.comp L.contDiff).contDiffOn, ?_⟩
  filter_upwards [(D.chart e he).open_source.mem_nhds hz'] with y hy
  have hye : y.1 ∈ e.source := by rwa [chart_source] at hy
  change (L ((D.chart e he) y).val).1 = _
  rw [chart_apply D e he y hye]
  exact congrArg Prod.fst (D.coordinates.linearEquiv.symm_apply_apply _)

private theorem bundle_chart_extension (D : Bundle A) (E : Bundle B)
    (e : ModelChart n a M) (d : ModelChart m b N) (he : e ∈ A) (hd : d ∈ B)
    {g : TotalSpace A → TotalSpace B} {z : TotalSpace A} {r : ℕ∞}
    {U : Set (Euclidean n)} {F : Euclidean n → Euclidean m}
    (hU : IsOpen U) (hF : ContDiffOn ℝ r (ambientTangentMap F) (U ×ˢ univ))
    (hrep : ∀ᶠ y in @nhds _ D.topology z,
      ∃ hy : y.1 ∈ e.source, (e y.1).val ∈ U ∧
        ((E.chart d hd) (g y)).val = E.coordinates.linearEquiv
          (ambientTangentMap F ((e y.1).val, (D.fibers y.1).coordinates e he hy y.2))) :
    @ChartContDiffAt _ _ _ _ _ _ D.topology E.topology r (D.chart e he) (E.chart d hd) g z := by
  letI := D.topology
  let L := D.coordinates.linearEquiv
  let K := E.coordinates.linearEquiv
  let V := L.symm ⁻¹' (U ×ˢ (univ : Set (Euclidean n)))
  have hV : IsOpen V := (hU.prod isOpen_univ).preimage L.symm.continuous
  have hpoint : ((D.chart e he) z).val ∈ V := by
    obtain ⟨hz, hzu, _⟩ := hrep.self_of_nhds
    change L.symm ((D.chart e he) z).val ∈ U ×ˢ (univ : Set (Euclidean n))
    rw [chart_apply D e he z hz, L.symm_apply_apply]
    exact ⟨hzu, mem_univ _⟩
  refine ⟨V, hV, hpoint, K ∘ ambientTangentMap F ∘ L.symm,
    K.contDiff.comp_contDiffOn (hF.comp L.symm.contDiff.contDiffOn (fun _ hy => hy)), ?_⟩
  filter_upwards [hrep] with y hy
  obtain ⟨hye, _, heq⟩ := hy
  change K (ambientTangentMap F (L.symm ((D.chart e he) y).val)) = _
  rw [chart_apply D e he y hye, L.symm_apply_apply]
  exact heq.symm

theorem tangentMap_regular_conditional : tangentMap_regularType.{u,v} := by
  intro n m a b M N _ _ A B r hr hA hB D E hD hE f hf z
  let g := tangentMap D E hA.1 hB.1 f
  letI := D.topology
  letI := E.topology
  obtain ⟨e, he, hz⟩ := hA.1 z.1
  obtain ⟨d, hd, hfz⟩ := hB.1 (f z.1)
  have hz' : z ∈ (D.chart e he).source := by rwa [chart_source]
  have hfz' : g z ∈ (E.chart d hd).source := by rwa [chart_source]
  have hπ := bundle_projection_continuousAt D e he z hz
  have hpre := ((hf z.1).1.comp hπ).preimage_mem_nhds (d.open_source.mem_nhds hfz)
  have h₁ : (1 : ℕ∞) ≤ r := by exact_mod_cast hr
  obtain ⟨U, F, hU, _, _, hF, hrep⟩ :=
    tangentMap_local_regular r hr e d f z.1 hz ((hf z.1).2 e he d hd hz hfz)
  have h := bundle_chart_extension D E e d he hd hU hF (g := g) (z := z) (by
    filter_upwards [(D.chart e he).open_source.mem_nhds hz', hpre,
      Filter.Tendsto.eventually hπ hrep] with y hye hyd hy
    have hy' : y.1 ∈ e.source := by rwa [chart_source] at hye
    simp only [projection] at hy
    refine ⟨hy', hy.1, ?_⟩
    rw [show ((E.chart d hd) (g y)).val = _ from
      tangentMap_chart_conditional (atlas_mono hA h₁) (atlas_mono hB h₁) D E f y
        (mapAt_mono (hf y.1) h₁) e d he hd hy' hyd, hy.2])
  have hc := continuousAt_of_chart_extension hz' (by
    filter_upwards [hpre] with y hy
    rwa [chart_source]) h
  exact (_root_.SmoothManifolds.manifoldContDiffAt_iff_oneChart (r - 1 : ℕ)
    D.atlas E.atlas hD hE g z).mpr
    ⟨hc, D.chart e he, ⟨e, he, rfl⟩, E.chart d hd, ⟨d, hd, rfl⟩, hz', hfz', h⟩

private theorem smooth_subatlas {S : SmoothManifold n a M} (hA : IsAtlas A)
    (hsub : A ⊆ S.smoothStructure.val) : IsContDiffAtlas (⊤ : ℕ∞) A :=
  ⟨hA, fun e he d hd => S.smoothStructure.property.1.2 e (hsub he) d (hsub hd)⟩

theorem smoothFiberComparison_exists_conditional : smoothFiberComparison_existsType.{u} := by
  intro n a M _ A S hA hsub p F
  let := F.group
  let := F.module
  obtain ⟨e, he, hp⟩ := hA p
  obtain ⟨J, hJ⟩ := exists_smooth_chart_coordinates S p e (hsub he) hp
  let E := (F.coordinates e he hp).trans J.symm
  have hJE (z) : J (E z) = F.coordinates e he hp z := J.apply_symm_apply _
  refine ⟨E, ?_, ?_⟩
  · intro d hd hpd K hK z
    have hId : IsSmoothMap S S id := _root_.SmoothManifolds.manifoldContDiff_id
      (⊤ : ℕ∞) _ S.smoothStructure.property.1
    have h := smooth_jacobian_coordinateDerivative S S id hId p LinearMap.id
      (_root_.SmoothManifolds.differential_id S p) e d (hsub he) (hsub hd) hp hpd J K hJ hK (E z)
    change K (E z) = _ at h
    rw [hJE] at h
    exact h.trans (fiber_coordinates_change 1 le_rfl A p F e d he hd hp hpd z).symm
  · intro K hK
    apply LinearEquiv.ext
    intro z
    apply J.injective
    exact (hK e he hp J hJ z).trans (hJE z).symm

private theorem smooth_ambient_tangent {U : Set (Euclidean n)}
    {F : Euclidean n → Euclidean m} (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientTangentMap F) (U ×ˢ univ) := by
  have hDF := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hF |>.2
  have hfst : ContDiffOn ℝ (⊤ : ℕ∞) Prod.fst (U ×ˢ (univ : Set (Euclidean n))) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) Prod.snd (U ×ˢ (univ : Set (Euclidean n))) :=
    contDiff_snd.contDiffOn
  exact (hF.comp hfst (fun _ hz => hz.1)).prodMk
    ((hDF.comp hfst (fun _ hz => hz.1)).clm_apply hsnd)

private theorem smooth_bundle_transition (hA : IsContDiffAtlas (⊤ : ℕ∞) A) (D : Bundle A)
    (e d : ModelChart n a M) (he : e ∈ A) (hd : d ∈ A)
    (z : TotalSpace A) (hz : z ∈ (D.chart e he).source) (hzd : z ∈ (D.chart d hd).source) :
    letI := D.topology
    ChartContDiffAt (⊤ : ℕ∞) (D.chart e he) (D.chart d hd) id z := by
  letI := D.topology
  have hp : z.1 ∈ e.source := by rwa [chart_source] at hz
  have hpd : z.1 ∈ d.source := by rwa [chart_source] at hzd
  have hπ := bundle_projection_continuousAt D e he z hp
  obtain ⟨U, hU, hpU, F, hF, heF⟩ :=
    _root_.SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he d hd) hp hpd
  have hUevent :
      ∀ᶠ y in 𝓝 z.1, (e y).val ∈ U ∧
        (fun q => F (e q).val) =ᶠ[𝓝 y] (fun q => (d q).val) := by
    have he' : ContinuousAt (fun y => (e y).val) z.1 :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
    have hV : ∀ᶠ y in 𝓝 z.1, (e y).val ∈ U := he'.preimage_mem_nhds (hU.mem_nhds hpU)
    exact hV.and heF.eventuallyEq_nhds
  refine bundle_chart_extension D D e d he hd hU (smooth_ambient_tangent hU hF) ?_
  filter_upwards [(D.chart e he).open_source.mem_nhds hz, (D.chart d hd).open_source.mem_nhds hzd,
    Filter.Tendsto.eventually hπ hUevent] with y hye hyd hy
  have hy' : y.1 ∈ e.source := by rwa [chart_source] at hye
  have hyd' : y.1 ∈ d.source := by rwa [chart_source] at hyd
  simp only [projection] at hy
  have hder : chartDerivative e d id y.1 = fderiv ℝ F (e y.1).val :=
    coordinateDerivative_eq e _ y.1 hy' _
      ⟨F, ((hF.contDiffAt (hU.mem_nhds hy.1)).differentiableAt (by simp)).hasFDerivAt, hy.2⟩
  refine ⟨hy', hy.1, ?_⟩
  rw [id_eq, chart_apply D d hd y hyd',
    fiber_coordinates_change 1 le_rfl A y.1 (D.fibers y.1) e d he hd hy' hyd',
    hder, ambientTangentMap, hy.2.eq_of_nhds]

private theorem smooth_bundle_atlas (hA : IsContDiffAtlas (⊤ : ℕ∞) A) (D : Bundle A) :
    @IsContDiffAtlas _ _ _ D.topology (⊤ : ℕ∞) D.atlas := by
  letI := D.topology
  refine ⟨bundle_atlas_covers D hA.1, ?_⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
  exact _root_.SmoothManifolds.contDiffCompatible_of_germs
    (smooth_bundle_transition hA D e d he hd) (smooth_bundle_transition hA D d e hd he)

private theorem linear_chart_germ
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ModelChart n a X) (d : ModelChart m b Y) (f : X → Y) (x : X)
    (hx : x ∈ e.source) (hl : MapsTo f e.source d.source)
    (L : Euclidean n ≃L[ℝ] Euclidean m)
    (hL : ∀ y ∈ e.source, L (e y).val = (d (f y)).val) :
    ContinuousAt f x ∧ ChartContDiffAt (⊤ : ℕ∞) e d f x := by
  have hs : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx
  have hext : ChartContDiffAt (⊤ : ℕ∞) e d f x :=
    ⟨univ, isOpen_univ, mem_univ _, L, L.contDiff.contDiffOn, hs.mono hL⟩
  exact ⟨continuousAt_of_chart_extension hx (hs.mono hl) hext, hext⟩

theorem smoothBundleComparison_conditional : smoothBundleComparisonType.{u} := by
  intro n a M _ A S hA hsub D G K hK
  letI := D.topology
  letI := G.topology
  let V := comparisonEquiv S D K
  have hD := smooth_bundle_atlas (smooth_subatlas hA hsub) D
  have hG : IsContDiffAtlas (⊤ : ℕ∞) G.smoothAtlas := G.manifold.smoothStructure.property.1
  refine ⟨hD, ⟨@ContDiffDiffeomorph.mk _ _ _ _ _ _ D.topology G.topology _
    D.atlas G.smoothAtlas V ?_ ?_, rfl⟩⟩
  · intro z
    obtain ⟨e, he, hp⟩ := hA z.1
    let t := D.chart e he
    let d := G.chart e (hsub he)
    have ht : z ∈ t.source := by rwa [chart_source]
    have hmap : MapsTo V t.source d.source := by
      intro y hy
      rw [chart_source] at hy
      rw [G.chart_source]
      exact hy
    have h := linear_chart_germ t d V z ht hmap
      (D.coordinates.linearEquiv.symm.trans G.productCoordinates.linearEquiv) (by
        intro y hy
        have hye : y.1 ∈ e.source := by rwa [chart_source] at hy
        rw [chart_apply D e he y hye, G.chart_apply e (hsub he) (V y) hye]
        change G.productCoordinates.linearEquiv (D.coordinates.linearEquiv.symm
          (D.coordinates.linearEquiv _)) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
        have hcoord := hK y.1 e he hye _ (G.fiberCoordinates.isCoordinates e (hsub he) y.1 hye) y.2
        exact congrArg (fun w => G.productCoordinates.linearEquiv ((e y.1).val, w)) hcoord.symm)
    exact (_root_.SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞)
      D.atlas G.smoothAtlas hD hG V z).mpr
      ⟨h.1, t, ⟨e, he, rfl⟩, d, Geo06.TangentBundleStructure.chart_mem S G e (hsub he),
        ht, hmap ht, h.2⟩
  · intro z
    obtain ⟨e, he, hp⟩ := hA z.1
    let t := D.chart e he
    let d := G.chart e (hsub he)
    have hd : z ∈ d.source := by rwa [G.chart_source]
    have hmap : MapsTo V.symm d.source t.source := by
      intro y hy
      rw [G.chart_source] at hy
      rw [chart_source]
      exact hy
    have h := linear_chart_germ d t V.symm z hd hmap
      (G.productCoordinates.linearEquiv.symm.trans D.coordinates.linearEquiv) (by
        intro y hy
        have hye : y.1 ∈ e.source := by rwa [G.chart_source] at hy
        rw [G.chart_apply e (hsub he) y hye, chart_apply D e he (V.symm y) hye]
        change D.coordinates.linearEquiv (G.productCoordinates.linearEquiv.symm
          (G.productCoordinates.linearEquiv _)) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
        let := (D.fibers y.1).group
        let := (D.fibers y.1).module
        have hcoord := hK y.1 e he hye _ (G.fiberCoordinates.isCoordinates e (hsub he) y.1 hye)
          ((K y.1).symm y.2)
        rw [LinearEquiv.apply_symm_apply] at hcoord
        exact congrArg (fun w => D.coordinates.linearEquiv ((e y.1).val, w)) hcoord)
    exact (_root_.SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞)
      G.smoothAtlas D.atlas hG hD V.symm z).mpr
      ⟨h.1, d, Geo06.TangentBundleStructure.chart_mem S G e (hsub he),
        t, ⟨e, he, rfl⟩, hd, hmap hd, h.2⟩

private theorem comparison_regular_at_order (S : SmoothManifold n a M) (hA : IsAtlas A)
    (hsub : A ⊆ S.smoothStructure.val) (D : Bundle A) (G : TangentBundleStructure S)
    (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
      CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
    (hK : ∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) (r : ℕ∞) :
    @ManifoldContDiff _ _ _ _ _ _ D.topology G.topology r D.atlas G.smoothAtlas
      (comparisonEquiv S D K) ∧
    @ManifoldContDiff _ _ _ _ _ _ G.topology D.topology r G.smoothAtlas D.atlas
      (comparisonEquiv S D K).symm := by
  letI := D.topology
  letI := G.topology
  obtain ⟨h, hh⟩ := (smoothBundleComparison_conditional S hA hsub D G K hK).2
  rw [← hh]
  exact ⟨fun z => mapAt_mono (h.contDiff_toFun z) le_top,
    fun z => mapAt_mono (h.contDiff_invFun z) le_top⟩

private theorem germTangentMap_eq_comp (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (D : Bundle A) (E : Bundle B) (hA : IsAtlas A) (hB : IsAtlas B) (f : M → N)
    (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
      CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
    (L : ∀ q, letI := (E.fibers q).group; letI := (E.fibers q).module
      CoordinateTangent B q ≃ₗ[ℝ] TangentSpace T q) :
    germTangentMap S T D E hA hB f K L =
      comparisonEquiv T E L ∘ tangentMap D E hA hB f ∘ (comparisonEquiv S D K).symm :=
  rfl

theorem germTangentMap_regular_conditional : germTangentMap_regularType.{u,v} := by
  intro n m a b M N _ _ A B r hr hA hB D E hD hE f hf
  letI := D.topology
  letI := E.topology
  have hmap := tangentMap_regular_conditional r hr hA hB D E hD hE f hf
  have hsource (S : SmoothManifold n a M) (G : TangentBundleStructure S)
      (K : ∀ p, letI := (D.fibers p).group; letI := (D.fibers p).module
        CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
      (hsub : A ⊆ S.smoothStructure.val)
      (hK : ∀ p, IsSmoothFiberComparison S p (D.fibers p) (K p)) :
      @ManifoldContDiff _ _ _ _ _ _ G.topology E.topology (r - 1 : ℕ) G.smoothAtlas E.atlas
        (tangentMap D E hA.1 hB.1 f ∘ (comparisonEquiv S D K).symm) := by
    letI := G.topology
    have hc := (comparison_regular_at_order S hA.1 hsub D G K hK (r - 1 : ℕ)).2
    exact _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _ hD.1 _ _ hc hmap
  refine ⟨hsource, ?_, ?_⟩
  · intro T J L hsub hL
    letI := J.topology
    have hc := (comparison_regular_at_order T hB.1 hsub E J L hL (r - 1 : ℕ)).1
    exact _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _ hE.1 _ _ hmap hc
  · intro S T G J K L hsubA hsubB hK hL
    letI := G.topology
    letI := J.topology
    have hc := (comparison_regular_at_order T hB.1 hsubB E J L hL (r - 1 : ℕ)).1
    exact _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _ hE.1 _ _
      (hsource S G K hsubA hK) hc

theorem germTangentMap_covers_conditional : germTangentMap_coversType.{u,v} := by
  intro n m a b M N _ _ A B S T D E hA hB f K L
  rfl

theorem germTangentMap_id_conditional : germTangentMap_idType.{u} := by
  intro n a M _ A S D hA K
  rw [germTangentMap_eq_comp, tangentMap_id_conditional hA D]
  funext z
  exact (comparisonEquiv S D K).apply_symm_apply z

theorem germTangentMap_comp_conditional : germTangentMap_compType.{u,v,w} := by
  intro n m l a b c M N P _ _ _ A B C S T U D E H hA hB hC f g hf hg K L R
  simp only [germTangentMap_eq_comp, tangentMap_comp_conditional hA hB hC D E H f g hf hg]
  funext z
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem germTangentMap_agrees_smooth_conditional : germTangentMap_agrees_smoothType.{u} := by
  intro n m a b M N _ _ S T A B hA hB hsubA hsubB D E f hf K L hK hL
  funext z
  obtain ⟨p, z⟩ := z
  let := (D.fibers p).group
  let := (D.fibers p).module
  let v := (K p).symm z
  let w := coordinateDifferential hA hB f p (D.fibers p) (E.fibers (f p)) v
  let dpf := Specs.Geo06.TangentDifferential.differentialValue S T f hf p
  change (⟨f p, L (f p) w⟩ : _root_.SmoothManifolds.TangentBundleData.TotalSpace T) =
    ⟨f p, dpf z⟩
  apply congrArg (Sigma.mk (f p))
  obtain ⟨e, he, hp⟩ := hA p
  obtain ⟨d, hd, hfp⟩ := hB (f p)
  obtain ⟨J, hJ⟩ := exists_smooth_chart_coordinates S p e (hsubA he) hp
  obtain ⟨G, hG⟩ := exists_smooth_chart_coordinates T (f p) d (hsubB hd) hfp
  apply G.injective
  have hf' : ManifoldContDiffAt (⊤ : ℕ∞) A B f p :=
    ⟨(hf p).1, fun e he d hd => (hf p).2 e (hsubA he) d (hsubB hd)⟩
  have hw :=
    (coordinateDifferential_spec_conditional (atlas_mono (smooth_subatlas hA hsubA) le_top)
      (atlas_mono (smooth_subatlas hB hsubB) le_top) f p (mapAt_mono hf' le_top)
        (D.fibers p) (E.fibers (f p))).1 e d he hd hp hfp v
  have hz := hK p e he hp J hJ v
  change J ((K p) ((K p).symm z)) = _ at hz
  rw [LinearEquiv.apply_symm_apply] at hz
  have hdf : IsDifferential S T f p dpf := _root_.SmoothManifolds.differential_spec S T f hf p
  rw [hL (f p) d hd hfp G hG w,
    smooth_jacobian_coordinateDerivative S T f hf p dpf hdf e d (hsubA he) (hsubB hd)
      hp hfp J G hJ hG z, hz]
  exact hw

end Maps

theorem tangentClass_eq_iff : tangentClass_eq_iffType.{u} :=
  tangentClass_eq_iff_conditional

theorem fiberModel_exists : fiberModel_existsType.{u} :=
  fiberModel_exists_conditional

noncomputable def coordinateDifferential : coordinateDifferentialType.{u,v} :=
  @Specs.Geo06.FiniteRegularityTangent.coordinateDifferential

theorem coordinateDifferential_spec : coordinateDifferential_specType.{u,v} :=
  coordinateDifferential_spec_conditional

theorem coordinateDifferential_id : coordinateDifferential_idType.{u} :=
  coordinateDifferential_id_conditional

theorem coordinateDifferential_comp : coordinateDifferential_compType.{u,v,w} :=
  coordinateDifferential_comp_conditional

theorem coordinateDifferential_germ : coordinateDifferential_germType.{u,v} :=
  coordinateDifferential_germ_conditional

theorem coordinateDifferential_restrict : coordinateDifferential_restrictType.{u,v} :=
  coordinateDifferential_restrict_conditional

noncomputable def tangentMap : tangentMapType.{u,v} :=
  @Specs.Geo06.FiniteRegularityTangent.tangentMap

theorem tangentMap_covers : tangentMap_coversType.{u,v} :=
  tangentMap_covers_conditional

theorem tangentMap_chart : tangentMap_chartType.{u,v} :=
  tangentMap_chart_conditional

theorem tangentMap_regular : tangentMap_regularType.{u,v} :=
  tangentMap_regular_conditional

theorem tangentMap_id : tangentMap_idType.{u} :=
  tangentMap_id_conditional

theorem tangentMap_comp : tangentMap_compType.{u,v,w} :=
  tangentMap_comp_conditional

theorem smoothFiberComparison_exists : smoothFiberComparison_existsType.{u} :=
  smoothFiberComparison_exists_conditional

def comparisonEquiv : comparisonEquivType.{u} :=
  @Specs.Geo06.FiniteRegularityTangent.comparisonEquiv

theorem smoothBundleComparison : smoothBundleComparisonType.{u} :=
  smoothBundleComparison_conditional

noncomputable def germDifferential : germDifferentialType.{u,v} :=
  @Specs.Geo06.FiniteRegularityTangent.germDifferential

noncomputable def germTangentMap : germTangentMapType.{u,v} :=
  @Specs.Geo06.FiniteRegularityTangent.germTangentMap

theorem germTangentMap_regular : germTangentMap_regularType.{u,v} :=
  germTangentMap_regular_conditional

theorem germTangentMap_covers : germTangentMap_coversType.{u,v} :=
  germTangentMap_covers_conditional

theorem germTangentMap_id : germTangentMap_idType.{u} :=
  germTangentMap_id_conditional

theorem germTangentMap_comp : germTangentMap_compType.{u,v,w} :=
  germTangentMap_comp_conditional

theorem germTangentMap_agrees_smooth : germTangentMap_agrees_smoothType.{u} :=
  germTangentMap_agrees_smooth_conditional

end Geo06.FiniteRegularityTangent
