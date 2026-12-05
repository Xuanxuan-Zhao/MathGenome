import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Geo06.ManifoldMaps

set_option autoImplicit false

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldMaps
open Specs.Geo06.SmoothAtlases (ModelTransitionContDiff MixedContDiffCompatible
  IsMixedContDiffAtlas chartToHalfSpace)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Set Filter
open scoped Topology ContDiff

universe u v w

section Germs

variable {X : Type u} [TopologicalSpace X] {n m l : ℕ} {r : ℕ∞}
  {a : X → Euclidean n} {b : X → Euclidean m} {c : X → Euclidean l} {x : X}

private theorem coordinateExtension_congr {b' : X → Euclidean m}
    (h : LocalCoordinateExtension r a b x) (hbb' : b =ᶠ[𝓝 x] b') :
    LocalCoordinateExtension r a b' x := by
  obtain ⟨U, hU, hx, F, hF, he⟩ := h
  exact ⟨U, hU, hx, F, hF, he.trans hbb'⟩

private theorem coordinateExtension_comp
    (hbc : LocalCoordinateExtension r b c x) (hab : LocalCoordinateExtension r a b x) :
    LocalCoordinateExtension r a c x := by
  obtain ⟨U, hU, hxU, F, hF, ha⟩ := hab
  obtain ⟨V, hV, hxV, G, hG, hb⟩ := hbc
  refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hxU, ?_⟩, G ∘ F, hG.comp (hF.mono inter_subset_left) (fun _ hy => hy.2),
    (ha.fun_comp G).trans hb⟩
  change F (a x) ∈ V
  simpa only [ha.eq_of_nhds] using hxV

private theorem coordinateExtension_precomp {Y : Type v} [TopologicalSpace Y]
    (h : Y → X) {y : Y} (hh : ContinuousAt h y)
    (e : LocalCoordinateExtension r a b (h y)) :
    LocalCoordinateExtension r (a ∘ h) (b ∘ h) y := by
  obtain ⟨U, hU, hxU, F, hF, he⟩ := e
  exact ⟨U, hU, hxU, F, hF, he.comp_tendsto hh⟩

private theorem coordinateExtension_eventually
    (h : LocalCoordinateExtension r a b x) (ha : ContinuousAt a x) :
    ∀ᶠ y in 𝓝 x, LocalCoordinateExtension r a b y := by
  obtain ⟨U, hU, hxU, F, hF, he⟩ := h
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp he
  filter_upwards [ha.preimage_mem_nhds (hU.mem_nhds hxU), hV.mem_nhds hxV] with y hyU hyV
  exact ⟨U, hU, hyU, F, hF, Filter.mem_of_superset (hV.mem_nhds hyV) hVsub⟩

end Germs

section Maps

variable {n m l : ℕ} {a b c a' b' : ModelKind}
  {M : Type u} {N : Type v} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

private theorem chart_germ_of_transition {r : ℕ∞} {e : ModelChart n a M}
    {d : ModelChart m b M} {x : M} (hx : x ∈ e.source) (hdx : x ∈ d.source)
    (h : ModelMapContDiffOn r (e.symm.trans d).source (fun y => (e.symm.trans d) y.val)) :
    ChartContDiffAt r e d id x := by
  have mem_transition {y : M} (hy : y ∈ e.source) (hdy : y ∈ d.source) :
      e y ∈ (e.symm.trans d).source :=
    ⟨e.map_source hy, by
      change e.symm (e y) ∈ d.source
      simpa only [e.left_inv hy] using hdy⟩
  obtain ⟨U, hU, hxU, F, hF, he⟩ := h ⟨e x, mem_transition hx hdx⟩
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx, d.open_source.mem_nhds hdx,
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds
      (hU.mem_nhds hxU)] with y hy hdy hyU
  simpa only [OpenPartialHomeomorph.trans_apply, e.left_inv hy, id_eq] using
    he ⟨e y, mem_transition hy hdy⟩ hyU

private theorem chart_germ_of_compatible {r : ℕ∞} {e d : ModelChart n a M}
    (h : ContDiffCompatible r e d) {x : M} (he : x ∈ e.source) (hd : x ∈ d.source) :
    ChartContDiffAt r e d id x := by
  apply chart_germ_of_transition he hd
  intro y
  obtain ⟨U, hU, hyU, F, hF, heq⟩ := h.1 y.val y.property
  exact ⟨U, hU, hyU, F, hF, fun z hz => heq z.val z.property hz⟩

private theorem chart_germ_change {r : ℕ∞} {e : ModelChart n a M} {e' : ModelChart n a' M}
    {d : ModelChart m b N} {d' : ModelChart m b' N} {f : M → N} {x : M}
    (hf : ContinuousAt f x) (he : ChartContDiffAt r e' e id x)
    (hd : ChartContDiffAt r d d' id (f x))
    (h : ChartContDiffAt r e d f x) : ChartContDiffAt r e' d' f x :=
  coordinateExtension_comp (coordinateExtension_precomp f hf hd)
    (coordinateExtension_comp h he)

theorem chartContDiffAt_iff_modelExtension :
    chartContDiffAt_iff_modelExtensionType.{u,v} := by
  intro n m a b M N _ _ r e d f x hx hfx hf
  constructor
  · rintro ⟨U, hU, hxU, F, hF, heq⟩
    obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp heq
    obtain ⟨W, hW, hWT⟩ := isOpen_induced_iff.mp (e.symm.isOpen_inter_preimage hV)
    have hxW : (e x).val ∈ W := by
      change e x ∈ Subtype.val ⁻¹' W
      rw [hWT]
      exact ⟨e.map_source hx, by change e.symm (e x) ∈ V; simpa only [e.left_inv hx] using hxV⟩
    refine ⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, F, hF.mono inter_subset_left, ?_⟩
    intro y hy _ hyUW
    have hyT : y ∈ e.symm.source ∩ e.symm ⁻¹' V := by
      rw [← hWT]
      exact hyUW.2
    have hh : F (e (e.symm y)).val = (d (f (e.symm y))).val := hVsub hyT.2
    simpa only [e.right_inv hy] using hh
  · rintro ⟨U, hU, hxU, F, hF, heq⟩
    refine ⟨U, hU, hxU, F, hF, ?_⟩
    filter_upwards [e.open_source.mem_nhds hx, hf.preimage_mem_nhds (d.open_source.mem_nhds hfx),
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds
        (hU.mem_nhds hxU)] with y hye hyd hyU
    simpa only [e.left_inv hye] using heq (e y) (e.map_source hye)
      (by rw [e.left_inv hye]; exact hyd) hyU

theorem manifoldContDiffAt_iff_oneChart : manifoldContDiffAt_iff_oneChartType.{u,v} := by
  intro n m a b M N _ _ r A B hA hB f x
  constructor
  · intro h
    obtain ⟨e, he, hxe⟩ := hA.1 x
    obtain ⟨d, hd, hxd⟩ := hB.1 (f x)
    exact ⟨h.1, e, he, d, hd, hxe, hxd, h.2 e he d hd hxe hxd⟩
  · rintro ⟨hf, e, he, d, hd, hx, hfx, h⟩
    refine ⟨hf, fun e' he' d' hd' hx' hfx' => ?_⟩
    exact chart_germ_change hf (chart_germ_of_compatible (hA.2 e' he' e he) hx' hx)
      (chart_germ_of_compatible (hB.2 d hd d' hd') hfx hfx') h

private theorem chart_test_neighborhood {r : ℕ∞} {e : ModelChart n a M} {d : ModelChart m b N}
    {f : M → N} {x : M} (hf : ContinuousAt f x) (hx : x ∈ e.source) (hfx : f x ∈ d.source)
    (h : ChartContDiffAt r e d f x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧ MapsTo f V d.source ∧
      ∀ y ∈ V, ChartContDiffAt r e d f y := by
  have hcoord : ∀ᶠ y in 𝓝 x, ChartContDiffAt r e d f y :=
    coordinateExtension_eventually h (continuous_subtype_val.continuousAt.comp (e.continuousAt hx))
  have hV : {y | y ∈ e.source ∧ f y ∈ d.source ∧ ChartContDiffAt r e d f y} ∈ 𝓝 x :=
    Filter.inter_mem (e.open_source.mem_nhds hx)
      (Filter.inter_mem (hf.preimage_mem_nhds (d.open_source.mem_nhds hfx)) hcoord)
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp hV
  exact ⟨V, hV, hxV, fun _ hy => (hVsub hy).1, fun _ hy => (hVsub hy).2.1,
    fun _ hy => (hVsub hy).2.2⟩

theorem manifoldContDiffOn_iff_localChartTest :
    manifoldContDiffOn_iff_localChartTestType.{u,v} := by
  intro n m a b M N _ _ r A B hA hB f s hs hf
  constructor
  · intro h x hx
    obtain ⟨he, e, heA, d, hdB, hxe, hxd, hcoord⟩ :=
      (manifoldContDiffAt_iff_oneChart r A B hA hB f x).mp (h x hx)
    exact ⟨e, heA, d, hdB, chart_test_neighborhood he hxe hxd hcoord⟩
  · intro h x hx
    obtain ⟨e, he, d, hd, V, _, hxV, hVe, hVd, hcoord⟩ := h x hx
    exact (manifoldContDiffAt_iff_oneChart r A B hA hB f x).mpr
      ⟨(hf x hx).continuousAt (hs.mem_nhds hx), e, he, d, hd,
        hVe hxV, hVd hxV, hcoord x hxV⟩

theorem manifoldContDiff_maximalExtension_iff :
    manifoldContDiff_maximalExtension_iffType.{u,v} := by
  let hsubsetM := @Geo06.SmoothAtlases.subset_maximalExtension.{u}
  let hsubsetN := @Geo06.SmoothAtlases.subset_maximalExtension.{v}
  let hmaxM := @Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas.{u}
  let hmaxN := @Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas.{v}
  intro n m a b M N _ _ r A B hA hB f
  constructor
  · intro h x
    exact ⟨(h x).1, fun e he d hd hx hxd =>
      (h x).2 e (hsubsetM hA he) d (hsubsetN hB hd) hx hxd⟩
  · intro h x
    apply (manifoldContDiffAt_iff_oneChart r _ _ (hmaxM hA) (hmaxN hB) f x).mpr
    obtain ⟨e, he, hx⟩ := hA.1 x
    obtain ⟨d, hd, hxd⟩ := hB.1 (f x)
    exact ⟨(h x).1, e, hsubsetM hA he, d, hsubsetN hB hd, hx, hxd, (h x).2 e he d hd hx hxd⟩

theorem manifoldContDiffOn_glue : manifoldContDiffOn_glueType.{u,v,w} := by
  intro n m a b M N _ _ r A B f s ι U _ hs h
  have hf : ManifoldContDiffOn r A B f s := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    exact h i x ⟨hx, hi⟩
  exact ⟨hf, fun x hx => (hf x hx).1.continuousWithinAt⟩

private theorem manifoldContDiffAt_congr {r : ℕ∞}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    {f g : M → N} {x : M} (hf : ManifoldContDiffAt r A B f x)
    (heq : f =ᶠ[𝓝 x] g) : ManifoldContDiffAt r A B g x := by
  refine ⟨hf.1.congr heq, fun e he d hd hxe hxd => ?_⟩
  exact coordinateExtension_congr
    (hf.2 e he d hd hxe (by simpa only [heq.eq_of_nhds] using hxd))
    (heq.fun_comp (fun z => (d z).val))

theorem manifoldContDiffOn_of_local_eq : manifoldContDiffOn_of_local_eqType.{u,v} := by
  intro n m a b M N _ _ r A B f s h
  have hf : ManifoldContDiffOn r A B f s := by
    intro x hx
    obtain ⟨U, hU, hxU, g, heq, hg⟩ := h x hx
    exact manifoldContDiffAt_congr (hg x hxU)
      (Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => (heq hy).symm))
  exact ⟨hf, fun x hx => (hf x hx).1.continuousWithinAt⟩

private theorem manifoldContDiffAt_comp {r : ℕ∞}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)} {C : Set (ModelChart l c P)}
    (hB : IsAtlas B) {f : M → N} {g : N → P} {x : M}
    (hf : ManifoldContDiffAt r A B f x) (hg : ManifoldContDiffAt r B C g (f x)) :
    ManifoldContDiffAt r A C (g ∘ f) x := by
  refine ⟨hg.1.comp hf.1, fun e he d hd hx hfx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hB (f x)
  exact coordinateExtension_comp (coordinateExtension_precomp f hf.1 (hg.2 j hj d hd hxj hfx))
    (hf.2 e he j hj hx hxj)

theorem manifoldContDiff_comp : manifoldContDiff_compType.{u,v,w} := by
  intro n m l a b c M N P _ _ _ r A B C hB f g hf hg x
  exact manifoldContDiffAt_comp hB (hf x) (hg (f x))

theorem manifoldContDiffOn_comp : manifoldContDiffOn_compType.{u,v,w} := by
  intro n m l a b c M N P _ _ _ r A B C hB f g s t _ _ hst hf hg x hx
  exact manifoldContDiffAt_comp hB (hf x hx) (hg (f x) (hst hx))

theorem manifoldContDiff_id : manifoldContDiff_idType.{u} := by
  intro n a M _ r A hA x
  exact ⟨continuousAt_id, fun e he d hd hx hxd =>
    chart_germ_of_compatible (hA.2 e he d hd) hx hxd⟩

private theorem coordinateExtension_open_subtype_iff {r : ℕ∞} {s : Set M} (hs : IsOpen s)
    (ι : M → Euclidean n) (f : M → Euclidean m) (x : s) :
    LocalCoordinateExtension r (ι ∘ Subtype.val) (f ∘ Subtype.val) x ↔
      LocalCoordinateExtension r ι f x.val := by
  refine ⟨?_, coordinateExtension_precomp Subtype.val continuousAt_subtype_val⟩
  rintro ⟨U, hU, hxU, F, hF, heq⟩
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  rw [← hs.isOpenEmbedding_subtypeVal.map_nhds_eq x]
  exact heq

theorem manifoldContDiff_restrict_open : manifoldContDiff_restrict_openType.{u,v} := by
  intro n m a b M N _ _ r A B f s hs
  dsimp only
  constructor
  · intro h x
    refine ⟨(h x.val x.property).1.comp continuousAt_subtype_val, ?_⟩
    rintro _ ⟨hne, e, he, rfl⟩ d hd hx hfx
    exact (coordinateExtension_open_subtype_iff hs (fun y => (e y).val)
      (fun y => (d (f y)).val) x).mpr
      ((h x.val x.property).2 e he d hd
        (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx) hfx)
  · intro h x hx
    let z : s := ⟨x, hx⟩
    refine ⟨hs.isOpenEmbedding_subtypeVal.continuousAt_iff.mp (h z).1, fun e he d hd hxe hfx => ?_⟩
    apply (coordinateExtension_open_subtype_iff hs (fun y => (e y).val) (fun y => (d (f y)).val) z).mp
    exact (h z).2 (e.subtypeRestr (s := ⟨s, hs⟩) ⟨z⟩)
      ⟨⟨z⟩, e, he, rfl⟩ d hd
      (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hxe) hfx

theorem exists_unique_manifoldContDiff_gluing :
    exists_unique_manifoldContDiff_gluingType.{u,v,w} := by
  intro n m a b M N _ _ r A B ι U hU hcover F hcompat hF
  classical
  let f : M → N := fun x => F (Classical.choose (hcover x)) ⟨x, Classical.choose_spec (hcover x)⟩
  have heq (i) (x : M) (hx : x ∈ U i) : f x = F i ⟨x, hx⟩ :=
    hcompat _ i x (Classical.choose_spec (hcover x)) hx
  have hf : ManifoldContDiff r A B f := by
    intro x
    obtain ⟨i, hxi⟩ := hcover x
    have hrestrict : (fun z : U i => f z.val) = F i := funext fun z => heq i z.val z.property
    have hi : ManifoldContDiff r (openSubsetAtlas A (U i) (hU i)) B (fun z : U i => f z.val) :=
      hrestrict ▸ hF i
    exact (manifoldContDiff_restrict_open r A B f (U i) (hU i)).mpr hi x hxi
  refine ⟨f, ⟨hf, continuous_iff_continuousAt.mpr (fun x => (hf x).1), heq⟩, ?_⟩
  rintro g ⟨_, _, hg⟩
  funext x
  obtain ⟨i, hi⟩ := hcover x
  exact (hg i x hi).trans (heq i x hi).symm

private theorem transition_of_chart_germs {r : ℕ∞} {e d : ModelChart n a M}
    (h : ∀ x, x ∈ e.source → x ∈ d.source → ChartContDiffAt r e d id x) :
    ContDiffOnModel r (e.symm.trans d) (e.symm.trans d).source := by
  intro y hy
  have hye : y ∈ e.target := hy.1
  have hx : e.symm y ∈ e.source := e.symm.map_source hye
  have hxd : e.symm y ∈ d.source := hy.2
  obtain ⟨U, hU, hyU, F, hF, heq⟩ :=
    (chartContDiffAt_iff_modelExtension r e d id _ hx hxd continuousAt_id).mp
      (h _ hx hxd)
  exact ⟨U, hU, by simpa only [e.right_inv hye] using hyU, F, hF,
    fun z hz hzU => heq z hz.1 hz.2 hzU⟩

private theorem compatible_of_chart_germs {r : ℕ∞} {e d : ModelChart n a M}
    (h : ∀ x, x ∈ e.source → x ∈ d.source → ChartContDiffAt r e d id x)
    (h' : ∀ x, x ∈ d.source → x ∈ e.source → ChartContDiffAt r d e id x) :
    ContDiffCompatible r e d := by
  refine ⟨transition_of_chart_germs h, ?_⟩
  have hsymm : (e.symm.trans d).symm = d.symm.trans e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  change ContDiffOnModel r (e.symm.trans d).symm (e.symm.trans d).symm.source
  rw [hsymm]
  exact transition_of_chart_germs h'

private theorem mem_transport_source (h : M ≃ₜ N) (e : ModelChart n a M) (y : N) :
    y ∈ (h.symm.toOpenPartialHomeomorph.trans e).source ↔ h.symm y ∈ e.source := by
  change (y ∈ univ ∧ h.symm y ∈ e.source) ↔ h.symm y ∈ e.source
  exact and_iff_right (mem_univ y)

theorem transportAtlas_isContDiffAtlas : transportAtlas_isContDiffAtlasType.{u,v} := by
  intro n a M N _ _ r A h hA
  constructor
  · intro y
    obtain ⟨e, he, hy⟩ := hA.1 (h.symm y)
    exact ⟨_, ⟨e, he, rfl⟩, (mem_transport_source h e y).mpr hy⟩
  · have hgerm (e : _) (he : e ∈ A) (d : _) (hd : d ∈ A) (y : N)
        (hye : y ∈ (h.symm.toOpenPartialHomeomorph.trans e).source)
        (hyd : y ∈ (h.symm.toOpenPartialHomeomorph.trans d).source) :
        ChartContDiffAt r (h.symm.toOpenPartialHomeomorph.trans e)
          (h.symm.toOpenPartialHomeomorph.trans d) id y :=
      coordinateExtension_precomp h.symm h.symm.continuous.continuousAt
        (chart_germ_of_compatible (hA.2 e he d hd)
          ((mem_transport_source h e y).mp hye) ((mem_transport_source h d y).mp hyd))
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    exact compatible_of_chart_germs (hgerm e he d hd) (hgerm d hd e he)

theorem transportAtlas_maps : transportAtlas_mapsType.{u,v} := by
  intro n a M N _ _ r A h hA
  constructor
  · intro x
    refine ⟨h.continuous.continuousAt, ?_⟩
    rintro e he _ ⟨d, hd, rfl⟩ hxe hxd
    have hxd' : x ∈ d.source := by
      simpa only [mem_transport_source, h.symm_apply_apply] using hxd
    apply coordinateExtension_congr (chart_germ_of_compatible (hA.2 e he d hd) hxe hxd')
    exact Eventually.of_forall (fun y => congrArg (fun z => (d z).val) (h.symm_apply_apply y).symm)
  · intro y
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    rintro _ ⟨e, he, rfl⟩ d hd hye hyd
    exact coordinateExtension_precomp h.symm h.symm.continuous.continuousAt
      (chart_germ_of_compatible (hA.2 e he d hd) ((mem_transport_source h e y).mp hye) hyd)

theorem diffeomorph_transport_charts : diffeomorph_transport_chartsType.{u,v} := by
  intro n m a b M N _ _ r A B h hf hg e he d hd y hye hyd
  refine ⟨?_, (hg y).2 d hd e he hyd hye⟩
  have hdy : h (h.symm y) ∈ d.source := by simpa only [h.apply_symm_apply] using hyd
  have ht : LocalCoordinateExtension r (fun z => (e (h.symm z)).val)
      (fun z => (d (h (h.symm z))).val) y :=
    coordinateExtension_precomp h.symm h.symm.continuous.continuousAt
      ((hf (h.symm y)).2 e he d hd hye hdy)
  exact coordinateExtension_congr ht
    (Eventually.of_forall (fun z => congrArg (fun z => (d z).val) (h.apply_symm_apply z)))

private theorem transport_subset_of_diffeomorph {r : ℕ∞}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart n a N)}
    (hmax : maximalExtension r B = B) (h : M ≃ₜ N)
    (hf : ManifoldContDiff r A B h) (hg : ManifoldContDiff r B A h.symm) :
    transportAtlas h A ⊆ B := by
  rintro _ ⟨e, he, rfl⟩
  suffices hmem : h.symm.toOpenPartialHomeomorph.trans e ∈ maximalExtension r B by
    rwa [hmax] at hmem
  intro d hd
  have hlocal (y : N) (hye : y ∈ (h.symm.toOpenPartialHomeomorph.trans e).source)
      (hyd : y ∈ d.source) :=
    diffeomorph_transport_charts r A B h hf hg e he d hd y
      ((mem_transport_source h e y).mp hye) hyd
  exact compatible_of_chart_germs (fun y hye hyd => (hlocal y hye hyd).1)
    (fun y hyd hye => (hlocal y hye hyd).2)

theorem contDiffDiffeomorph_transportAtlas :
    contDiffDiffeomorph_transportAtlasType.{u,v} := by
  intro n a M N _ _ r A B hA hB d
  let h := d.toHomeomorph
  have hmaxA := hA.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas.{u} hA.1)
    (Geo06.SmoothAtlases.subset_maximalExtension.{u} hA.1)
  have hmaxB := hB.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas.{v} hB.1)
    (Geo06.SmoothAtlases.subset_maximalExtension.{v} hB.1)
  apply Subset.antisymm (transport_subset_of_diffeomorph hmaxB h d.contDiff_toFun d.contDiff_invFun)
  intro e he
  have heA : h.toOpenPartialHomeomorph.trans e ∈ A :=
    transport_subset_of_diffeomorph hmaxA h.symm d.contDiff_invFun d.contDiff_toFun ⟨e, he, rfl⟩
  refine ⟨h.toOpenPartialHomeomorph.trans e, heA, ?_⟩
  apply OpenPartialHomeomorph.ext
  · intro y
    change e (h (h.symm y)) = e y
    rw [h.apply_symm_apply]
  · intro y
    change h (h.symm (e.symm y)) = e.symm y
    rw [h.apply_symm_apply]
  · ext y
    change (y ∈ univ ∧ (h.symm y ∈ univ ∧ h (h.symm y) ∈ e.source)) ↔ y ∈ e.source
    simp only [mem_univ, true_and, h.apply_symm_apply]

private theorem modelMap_germ {r : ℕ∞} {k : M → ModelSpace n a} {x : M}
    {s : Set (ModelSpace n a)} {g : ModelSpace n a → ModelSpace m b}
    (hk : ContinuousAt k x) (hs : IsOpen s) (hx : k x ∈ s)
    (hg : ModelMapContDiffOn r s (fun y => g y.val)) :
    LocalCoordinateExtension r (fun y => (k y).val) (fun y => (g (k y)).val) x := by
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := hg ⟨k x, hx⟩
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  filter_upwards [hk.preimage_mem_nhds (hs.mem_nhds hx),
    (continuous_subtype_val.continuousAt.comp hk).preimage_mem_nhds (hU.mem_nhds hxU)]
    with y hy hyU
  exact heq ⟨k y, hy⟩ hyU

private theorem converted_chart_source (q : OpenPartialHomeomorph
    (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (hq : q.source = univ) (e : MixedModelChartValue n M) :
    (chartToHalfSpace q e).source = e.2.source := by
  obtain ⟨kind, e⟩ := e
  cases kind with
  | halfSpace => rfl
  | euclidean =>
    change (e.trans q).source = e.source
    simp only [OpenPartialHomeomorph.trans_source, hq, preimage_univ, inter_univ]

private theorem converted_chart_germs {r : ℕ∞}
    {q : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (hq : q.source = univ) (hqdiff : ModelTransitionContDiff r q)
    (e : MixedModelChartValue n M) {x : M} (hx : x ∈ e.2.source) :
    ChartContDiffAt r e.2 (chartToHalfSpace q e) id x ∧
      ChartContDiffAt r (chartToHalfSpace q e) e.2 id x := by
  obtain ⟨kind, e⟩ := e
  cases kind with
  | halfSpace =>
    have hg : ChartContDiffAt r e e id x :=
      ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, Eventually.of_forall (fun _ => rfl)⟩
    exact ⟨hg, hg⟩
  | euclidean =>
    change ChartContDiffAt r e (e.trans q) id x ∧ ChartContDiffAt r (e.trans q) e id x
    have hxq (y : M) : e y ∈ q.source := by rw [hq]; exact mem_univ _
    have hxt : x ∈ (e.trans q).source := ⟨hx, hxq x⟩
    refine ⟨modelMap_germ (e.continuousAt hx) q.open_source (hxq x) hqdiff.1, ?_⟩
    exact coordinateExtension_congr
      (modelMap_germ ((e.trans q).continuousAt hxt) q.open_target (q.map_source (hxq x)) hqdiff.2)
      (Eventually.of_forall (fun y => congrArg Subtype.val (q.left_inv (hxq y))))

theorem mixedManifoldContDiffAt_iff_halfSpace :
    mixedManifoldContDiffAt_iff_halfSpaceType.{u,v} := by
  intro n m M N _ _ r A B q p hq hqr hp hpr f x
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ hx hfx
    rw [converted_chart_source q hq e] at hx
    rw [converted_chart_source p hp d] at hfx
    exact chart_germ_change h.1 (converted_chart_germs hq hqr e hx).2
      (converted_chart_germs hp hpr d hfx).1 (h.2 e he d hd hx hfx)
  · intro h
    refine ⟨h.1, fun e he d hd hx hfx => ?_⟩
    have hxq : x ∈ (chartToHalfSpace q e).source := by rwa [converted_chart_source q hq e]
    have hxp : f x ∈ (chartToHalfSpace p d).source := by rwa [converted_chart_source p hp d]
    exact chart_germ_change h.1 (converted_chart_germs hq hqr e hx).1
      (converted_chart_germs hp hpr d hfx).2
      (h.2 _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ hxq hxp)

private theorem mixed_chart_germ_of_compatible {r : ℕ∞} {e d : MixedModelChartValue n M}
    (h : MixedContDiffCompatible r e d) {x : M} (he : x ∈ e.2.source) (hd : x ∈ d.2.source) :
    ChartContDiffAt r e.2 d.2 id x :=
  chart_germ_of_transition he hd h.1

theorem mixedManifoldContDiffOn_iff_localChartTest :
    mixedManifoldContDiffOn_iff_localChartTestType.{u,v} := by
  intro n m M N _ _ r A B hA hB f s hs hf
  constructor
  · intro h x hx
    obtain ⟨e, he, hxe⟩ := hA.1 x
    obtain ⟨d, hd, hxd⟩ := hB.1 (f x)
    exact ⟨e, he, d, hd, chart_test_neighborhood (h x hx).1 hxe hxd ((h x hx).2 e he d hd hxe hxd)⟩
  · intro h x hx
    obtain ⟨e, he, d, hd, V, _, hxV, hVe, hVd, hcoord⟩ := h x hx
    have hfx := (hf x hx).continuousAt (hs.mem_nhds hx)
    refine ⟨hfx, fun e' he' d' hd' hxe' hxd' => ?_⟩
    exact chart_germ_change hfx (mixed_chart_germ_of_compatible (hA.2 e' he' e he) hxe' (hVe hxV))
      (mixed_chart_germ_of_compatible (hB.2 d hd d' hd') (hVd hxV) hxd') (hcoord x hxV)

theorem mixedManifoldContDiff_restrict_open :
    mixedManifoldContDiff_restrict_openType.{u,v} := by
  intro n m M N _ _ r A B f s hs
  constructor
  · intro h x
    refine ⟨(h x.val x.property).1.comp continuousAt_subtype_val, ?_⟩
    rintro _ ⟨hne, e, he, rfl⟩ d hd hx hfx
    have hxe : x.val ∈ e.2.source := by
      simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
    exact coordinateExtension_precomp Subtype.val continuousAt_subtype_val
      ((h x.val x.property).2 e he d hd hxe hfx)
  · intro h x hx
    let z : s := ⟨x, hx⟩
    refine ⟨hs.isOpenEmbedding_subtypeVal.continuousAt_iff.mp (h z).1, ?_⟩
    intro e he d hd hxe hfx
    let ez : MixedModelChartValue n s := ⟨e.1, e.2.subtypeRestr (s := ⟨s, hs⟩) ⟨z⟩⟩
    have hze : z ∈ ez.2.source := by
      simpa only [ez, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hxe
    exact (coordinateExtension_open_subtype_iff hs (fun y => (e.2 y).val)
      (fun y => (d.2 (f y)).val) z).mp
        ((h z).2 ez ⟨⟨z⟩, e, he, rfl⟩ d hd hze hfx)

theorem mixedManifoldContDiff_id : mixedManifoldContDiff_idType.{u} := by
  intro n M _ r A hA x
  exact ⟨continuousAt_id, fun e he d hd hxe hxd =>
    mixed_chart_germ_of_compatible (hA.2 e he d hd) hxe hxd⟩

theorem mixedManifoldContDiffOn_comp :
    mixedManifoldContDiffOn_compType.{u,v,w} := by
  intro n m l M N P _ _ _ r A B C hB f g s t hst hf hg x hx
  have hfx := hf x hx
  have hgfx := hg (f x) (hst hx)
  refine ⟨hgfx.1.comp hfx.1, fun e he d hd hxe hxd => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hB (f x)
  exact coordinateExtension_comp
    (coordinateExtension_precomp f hfx.1 (hgfx.2 j hj d hd hxj hxd))
    (hfx.2 e he j hj hxe hxj)

theorem exists_unique_mixedManifoldContDiff_gluing :
    exists_unique_mixedManifoldContDiff_gluingType.{u,v,w} := by
  intro n m M N _ _ r A B ι U hU hcover F hcompat hF
  classical
  let f : M → N := fun x => F (Classical.choose (hcover x)) ⟨x, Classical.choose_spec (hcover x)⟩
  have heq (i) (x : M) (hx : x ∈ U i) : f x = F i ⟨x, hx⟩ :=
    hcompat _ i x (Classical.choose_spec (hcover x)) hx
  have hf (x : M) : mixedManifoldContDiffAtValue r A B f x := by
    obtain ⟨i, hxi⟩ := hcover x
    have hrestrict : (fun z : U i => f z.val) = F i := funext fun z => heq i z.val z.property
    have hi (z : U i) : mixedManifoldContDiffAtValue r (mixedOpenSubsetAtlasValue A (U i) (hU i))
        B (fun z : U i => f z.val) z :=
      hrestrict ▸ hF i z
    exact (mixedManifoldContDiff_restrict_open r A B f (U i) (hU i)).mpr hi x hxi
  refine ⟨f, ⟨hf, continuous_iff_continuousAt.mpr (fun x => (hf x).1), heq⟩, ?_⟩
  rintro g ⟨_, _, hg⟩
  funext x
  obtain ⟨i, hi⟩ := hcover x
  exact (hg i x hi).trans (heq i x hi).symm

end Maps

/-- The smooth real cube is bijective, and its inverse is singular at zero. -/
theorem cubic_smooth_bijection : cubic_smooth_bijectionType := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ 3) := contDiff_id.pow 3
  have htop : Tendsto (fun x : ℝ => x ^ 3) atTop atTop := tendsto_pow_atTop (by decide)
  have hbot : Tendsto (fun x : ℝ => x ^ 3) atBot atBot := by
    have h := (tendsto_id.atBot_mul_atBot₀ tendsto_id :
      Tendsto (fun x : ℝ => x * x) atBot atTop).atTop_mul_atBot₀ tendsto_id
    simpa only [pow_succ, pow_zero, one_mul, id_eq] using h
  refine ⟨hs, ⟨(show Odd (3 : ℕ) by decide).pow_injective, hs.continuous.surjective htop hbot⟩, ?_⟩
  intro g hg hdiff
  have hpow : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 3
  have hg' : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by
    simpa using hdiff.hasDerivAt
  have hcomp : HasDerivAt (g ∘ (fun x : ℝ => x ^ 3)) 0 0 := by
    simpa using hg'.comp (h := fun x : ℝ => x ^ 3) 0 hpow
  rw [show (g ∘ (fun x : ℝ => x ^ 3)) = id from funext hg] at hcomp
  exact zero_ne_one (hcomp.unique (hasDerivAt_id (0 : ℝ)))

def LocalCoordinateExtension : LocalCoordinateExtensionType.{u} :=
  LocalCoordinateExtensionValue

def ChartContDiffAt : ChartContDiffAtType.{u,v} :=
  ChartContDiffAtValue

def ManifoldContDiffAt : ManifoldContDiffAtType.{u,v} :=
  ManifoldContDiffAtValue

def ManifoldContDiffOn : ManifoldContDiffOnType.{u,v} :=
  ManifoldContDiffOnValue

def ManifoldContDiff : ManifoldContDiffType.{u,v} :=
  ManifoldContDiffValue

def LocalChartTestOn : LocalChartTestOnType.{u,v} :=
  LocalChartTestOnValue

def ContDiffDiffeomorph : ContDiffDiffeomorphType.{u,v} :=
  ContDiffDiffeomorphValue

def toHomeomorph : toHomeomorphType.{u,v} :=
  toHomeomorphValue

noncomputable def openSubsetAtlas : openSubsetAtlasType.{u} :=
  openSubsetAtlasValue

def transportAtlas : transportAtlasType.{u,v} :=
  transportAtlasValue

/-- Smoothness at a point for atlases that allow both ordinary model kinds. -/
def mixedManifoldContDiffAt : mixedManifoldContDiffAtType.{u,v} :=
  fun {_ _ _ _} [_] [_] r A B f x =>
    ContinuousAt f x ∧ ∀ e ∈ A, ∀ d ∈ B,
      x ∈ e.2.source → f x ∈ d.2.source → _root_.SmoothManifolds.MapData.ChartContDiffAt r e.2 d.2 f x

noncomputable def mixedOpenSubsetAtlas : mixedOpenSubsetAtlasType.{u} :=
  @mixedOpenSubsetAtlasValue

end Geo06.ManifoldMaps
