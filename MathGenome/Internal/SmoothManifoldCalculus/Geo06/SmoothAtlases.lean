import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.HasGroupoid
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldModels

namespace Geo06.SmoothAtlases

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases
open Set OpenPartialHomeomorph
open scoped ContDiff

universe u

abbrev ContDiffOnModel := @_root_.SmoothManifolds.AtlasData.ContDiffOnModel

abbrev ContDiffCompatible := @_root_.SmoothManifolds.AtlasData.ContDiffCompatible

abbrev IsAtlas := @_root_.SmoothManifolds.AtlasData.IsAtlas

abbrev IsContDiffAtlas := @_root_.SmoothManifolds.AtlasData.IsContDiffAtlas

abbrev maximalExtension := @_root_.SmoothManifolds.AtlasData.maximalExtension

abbrev IsMaximalContDiffAtlas := @_root_.SmoothManifolds.AtlasData.IsMaximalContDiffAtlas

abbrev SmoothStructure := @_root_.SmoothManifolds.AtlasData.SmoothStructure

abbrev SmoothManifold := @_root_.SmoothManifolds.AtlasData.SmoothManifold

abbrev ModelTransitionContDiff := @Specs.Geo06.SmoothAtlases.ModelTransitionContDiff

abbrev MixedContDiffCompatible := @Specs.Geo06.SmoothAtlases.MixedContDiffCompatible

abbrev IsMixedAtlas := @Specs.Geo06.SmoothAtlases.IsMixedAtlas

abbrev IsMixedContDiffAtlas := @Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas

abbrev mixedMaximalExtension := @Specs.Geo06.SmoothAtlases.mixedMaximalExtension

abbrev IsMaximalMixedContDiffAtlas := @Specs.Geo06.SmoothAtlases.IsMaximalMixedContDiffAtlas

abbrev MixedSmoothStructure := @Specs.Geo06.SmoothAtlases.MixedSmoothStructure

abbrev MixedSmoothManifold := @Specs.Geo06.SmoothAtlases.MixedSmoothManifold

abbrev chartToHalfSpace := @Specs.Geo06.SmoothAtlases.chartToHalfSpace

private def AmbientContDiffOn {n : ℕ} {k l : ModelKind} (r : ℕ∞)
    (f : ModelSpace n k → ModelSpace n l) (s : Set (ModelSpace n k)) : Prop :=
  ∀ x ∈ s, ∃ U : Set (Euclidean n), IsOpen U ∧ x.val ∈ U ∧
    ∃ F : Euclidean n → Euclidean n, ContDiffOn ℝ r F U ∧
      ∀ y ∈ s, y.val ∈ U → F y.val = (f y).val

private theorem ambient_iff_modelMap {n : ℕ} {k l : ModelKind}
    {r : ℕ∞} {f : ModelSpace n k → ModelSpace n l} {s : Set (ModelSpace n k)} :
    AmbientContDiffOn r f s ↔ ModelMapContDiffOn r s (fun x => f x.val) := by
  constructor
  · intro h x
    obtain ⟨U, hU, hx, F, hF, hEq⟩ := h x.val x.property
    exact ⟨U, hU, hx, F, hF, fun y hy => hEq y.val y.property hy⟩
  · intro h x hx
    obtain ⟨U, hU, hxU, F, hF, hEq⟩ := h ⟨x, hx⟩
    exact ⟨U, hU, hxU, F, hF, fun y hy hyU => hEq ⟨y, hy⟩ hyU⟩

theorem contDiffOnModel_iff_modelMapContDiffOn :
    contDiffOnModel_iff_modelMapContDiffOnType := by
  intro n k r f s
  exact ambient_iff_modelMap

theorem contDiffOnModel_mono : contDiffOnModel_monoType := by
  intro n k r f s t h hst x hx
  obtain ⟨U, hU, hxU, F, hF, hEq⟩ := h x (hst hx)
  exact ⟨U, hU, hxU, F, hF, fun y hy hyU => hEq y (hst hy) hyU⟩

/-- At each point choose the extension of the first map on U and shrink U
by the inverse image of the open domain of the second extension. -/
private theorem ambient_comp {n : ℕ} {k l m : ModelKind} {r : ℕ∞}
    {f : ModelSpace n k → ModelSpace n l} {g : ModelSpace n l → ModelSpace n m}
    {s : Set (ModelSpace n k)} {t : Set (ModelSpace n l)}
    (hf : AmbientContDiffOn r f s) (hg : AmbientContDiffOn r g t) :
    AmbientContDiffOn r (g ∘ f) (s ∩ f ⁻¹' t) := by
  rintro x ⟨hxs, hxt⟩
  obtain ⟨U, hU, hxU, F, hF, hEqF⟩ := hf x hxs
  obtain ⟨V, hV, hxV, G, hG, hEqG⟩ := hg (f x) hxt
  have hW : IsOpen (U ∩ F ⁻¹' V) := hF.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨U ∩ F ⁻¹' V, hW, ⟨hxU, ?_⟩, G ∘ F,
    hG.comp (hF.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · show F x.val ∈ V
    rwa [hEqF x hxs hxU]
  · rintro y ⟨hys, hyt⟩ ⟨hyU, hyV⟩
    have heq := hEqF y hys hyU
    have hv : (f y).val ∈ V := heq ▸ (show F y.val ∈ V from hyV)
    exact (congrArg G heq).trans (hEqG (f y) hyt hv)

theorem contDiffOnModel_comp : contDiffOnModel_compType := by
  intro n k r f g s t hf hg
  exact ambient_comp hf hg

theorem contDiffOnModel_locality : contDiffOnModel_localityType := by
  intro n k r f s h x hx
  obtain ⟨v, hv, hxv, hf⟩ := h x hx
  obtain ⟨W, hW, hvW⟩ := isOpen_induced_iff.mp hv
  obtain ⟨U, hU, hxU, F, hF, hEq⟩ := hf x ⟨hx, hxv⟩
  refine ⟨U ∩ W, hU.inter hW, ⟨hxU, ?_⟩, F, hF.mono inter_subset_left, ?_⟩
  · rwa [← hvW] at hxv
  · rintro y hy ⟨hyU, hyW⟩
    exact hEq y ⟨hy, hvW ▸ (show y ∈ Subtype.val ⁻¹' W from hyW)⟩ hyU

private theorem ambient_congr {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    {f g : ModelSpace n k → ModelSpace n l} {s : Set (ModelSpace n k)}
    (h : AmbientContDiffOn r f s) (heq : EqOn f g s) : AmbientContDiffOn r g s := by
  intro x hx
  obtain ⟨U, hU, hxU, F, hF, hEq⟩ := h x hx
  exact ⟨U, hU, hxU, F, hF, fun y hy hyU => by rw [← heq hy]; exact hEq y hy hyU⟩

private theorem ambient_id (n : ℕ) (k : ModelKind) (r : ℕ∞) :
    AmbientContDiffOn r (id : ModelSpace n k → ModelSpace n k) univ :=
  fun x _ => ⟨univ, isOpen_univ, mem_univ x.val, id, contDiffOn_id, fun _ _ _ => rfl⟩

-- The groupoid's maximal atlas proof factors the transition locally through a covering chart.
private def ambientPregroupoid (n : ℕ) (k : ModelKind) (r : ℕ∞) :
    Pregroupoid (ModelSpace n k) where
  property := AmbientContDiffOn r
  comp := fun hf hg _ _ _ => ambient_comp hf hg
  id_mem := ambient_id n k r
  locality := fun _ h => contDiffOnModel_locality h
  congr := fun _ heq h => ambient_congr h (fun _ hx => (heq _ hx).symm)

private theorem compatible_iff_groupoid {n : ℕ} {k : ModelKind}
    {M : Type u} [TopologicalSpace M] (r : ℕ∞) (c d : ModelChart n k M) :
    ContDiffCompatible r c d ↔ c.symm.trans d ∈ (ambientPregroupoid n k r).groupoid :=
  Iff.rfl

theorem contDiffCompatible_symm : contDiffCompatible_symmType := by
  intro n k M _ r c d h
  have hg := (compatible_iff_groupoid r c d).mp h
  apply (compatible_iff_groupoid r d c).mpr
  simpa only [trans_symm_eq_symm_trans_symm, symm_symm] using
    (ambientPregroupoid n k r).groupoid.symm hg

theorem subset_maximalExtension : subset_maximalExtensionType := by
  intro n k M _ r A hA c hc d hd
  exact hA.2 c hc d hd

theorem atlas_subset_maximalExtension : atlas_subset_maximalExtensionType := by
  intro n k M _ r A B hB hAB c hc d hd
  exact hB.2 c hc d (hAB hd)

theorem maximalExtension_isContDiffAtlas : maximalExtension_isContDiffAtlasType := by
  intro n k M _ r A hA
  have hsub := subset_maximalExtension hA
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨c, hc, hp⟩ := hA.1 p
    exact ⟨c, hsub hc, hp⟩
  · intro c hc d hd
    classical
    let : ChartedSpace (ModelSpace n k) M :=
      { atlas := A
        chartAt := fun p => (hA.1 p).choose
        mem_chart_source := fun p => (hA.1 p).choose_spec.2
        chart_mem_atlas := fun p => (hA.1 p).choose_spec.1 }
    let G := (ambientPregroupoid n k r).groupoid
    have mem_max (f : ModelChart n k M) (hf : f ∈ maximalExtension r A) :
        f ∈ G.maximalAtlas M := by
      intro a ha
      have hfa : ContDiffCompatible r f a := hf a ha
      exact ⟨(compatible_iff_groupoid r f a).mp hfa,
        (compatible_iff_groupoid r a f).mp (contDiffCompatible_symm hfa)⟩
    exact (compatible_iff_groupoid r c d).mpr
      (G.compatible_of_mem_maximalAtlas (mem_max c hc) (mem_max d hd))

theorem maximalExtension_isMaximal : maximalExtension_isMaximalType := by
  intro n k M _ r A hA
  refine ⟨maximalExtension_isContDiffAtlas hA, fun B hB hAB => ?_⟩
  exact (atlas_subset_maximalExtension hB
    ((subset_maximalExtension hA).trans hAB)).antisymm hAB

theorem exists_unique_maximalExtension : exists_unique_maximalExtensionType := by
  intro n k M _ r A hA
  refine ⟨maximalExtension r A,
    ⟨maximalExtension_isMaximal hA, subset_maximalExtension hA⟩, ?_⟩
  rintro B ⟨hB, hAB⟩
  exact (hB.2 (maximalExtension r A) (maximalExtension_isContDiffAtlas hA)
    (atlas_subset_maximalExtension hB.1 hAB)).symm

private theorem transition_ambient {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l)} :
    ModelTransitionContDiff r e ↔
      AmbientContDiffOn r e e.source ∧ AmbientContDiffOn r e.symm e.target :=
  and_congr ambient_iff_modelMap.symm ambient_iff_modelMap.symm

private theorem transition_refl (n : ℕ) (k : ModelKind) (r : ℕ∞) :
    ModelTransitionContDiff r (OpenPartialHomeomorph.refl (ModelSpace n k)) :=
  transition_ambient.mpr ⟨ambient_id n k r, ambient_id n k r⟩

private theorem transition_symm {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l)}
    (h : ModelTransitionContDiff r e) : ModelTransitionContDiff r e.symm :=
  ⟨h.2, h.1⟩

private theorem transition_trans {n : ℕ} {k l m : ModelKind} {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l)}
    {f : OpenPartialHomeomorph (ModelSpace n l) (ModelSpace n m)}
    (he : ModelTransitionContDiff r e) (hf : ModelTransitionContDiff r f) :
    ModelTransitionContDiff r (e.trans f) :=
  transition_ambient.mpr
    ⟨ambient_comp (transition_ambient.mp he).1 (transition_ambient.mp hf).1,
      ambient_comp (transition_ambient.mp hf).2 (transition_ambient.mp he).2⟩

private theorem transition_congr {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    {e f : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l)}
    (h : ModelTransitionContDiff r e) (heq : e ≈ f) : ModelTransitionContDiff r f := by
  obtain ⟨hForward, hBackward⟩ := transition_ambient.mp h
  refine transition_ambient.mpr ⟨?_, ?_⟩
  · rw [← heq.source_eq]
    exact ambient_congr hForward heq.eqOn
  · rw [← heq.target_eq]
    exact ambient_congr hBackward heq.symm_eqOn_target

private theorem cancel_total_change {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : OpenPartialHomeomorph X Y) (ha : a.source = univ) :
    a.trans a.symm ≈ OpenPartialHomeomorph.refl X := by
  have heq : ofSet a.source a.open_source = OpenPartialHomeomorph.refl X :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) ha
  rw [← heq]
  exact a.self_trans_symm

/-- The chart changes conjugate the transition on its open domain. The
inverse calculation uses equality on the source, where the inverse laws hold. -/
private theorem transition_change {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    (a : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n .halfSpace))
    (b : OpenPartialHomeomorph (ModelSpace n l) (ModelSpace n .halfSpace))
    (t : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l))
    (ha : a.source = univ) (hb : b.source = univ)
    (hDA : ModelTransitionContDiff r a) (hDB : ModelTransitionContDiff r b) :
    ModelTransitionContDiff r t ↔ ModelTransitionContDiff r ((a.symm.trans t).trans b) := by
  refine ⟨fun ht => transition_trans (transition_trans (transition_symm hDA) ht) hDB, ?_⟩
  intro ht
  apply transition_congr (transition_trans (transition_trans hDA ht) (transition_symm hDB))
  calc
    (a.trans ((a.symm.trans t).trans b)).trans b.symm =
        (a.trans a.symm).trans (t.trans (b.trans b.symm)) := by simp only [trans_assoc]
    _ ≈ (OpenPartialHomeomorph.refl _).trans (t.trans (OpenPartialHomeomorph.refl _)) :=
      (cancel_total_change a ha).trans' ((Setoid.refl t).trans' (cancel_total_change b hb))
    _ = t := by simp

theorem exists_modelChange : exists_modelChangeType := by
  intro n
  cases n with
  | zero =>
    obtain ⟨e, hs, ht, hD⟩ := ManifoldModels.exists_euclideanHalfSpaceChart 0
    exact ⟨e, hs, hD, by simpa [halfSpaceSet] using ht⟩
  | succ k =>
    obtain ⟨e, hs, ht, hf, hg, hD⟩ := ManifoldModels.exists_euclideanHalfSpaceChart_succ k
    exact ⟨e, hs, hD, ht, hf, hg⟩

theorem chartToHalfSpace_euclidean : chartToHalfSpace_euclideanType.{u} := by
  intro n M _ e he c
  exact ManifoldModels.postcompose_euclideanChart c e he

private def modelInclusion {n : ℕ}
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)) :
    (k : ModelKind) → OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n .halfSpace)
  | .halfSpace => OpenPartialHomeomorph.refl _
  | .euclidean => e

private theorem inclusion_source {n : ℕ}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (he : e.source = univ) (k : ModelKind) : (modelInclusion e k).source = univ := by
  cases k
  · rfl
  · exact he

private theorem inclusion_regular {n : ℕ} {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (he : ModelTransitionContDiff r e) (k : ModelKind) :
    ModelTransitionContDiff r (modelInclusion e k) := by
  cases k
  · exact transition_refl n .halfSpace r
  · exact he

private theorem chartToHalfSpace_eq {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (c : MixedModelChartValue n M) :
    chartToHalfSpace e c = c.2.trans (modelInclusion e c.1) := by
  obtain ⟨k, c⟩ := c
  cases k
  · exact (trans_refl c).symm
  · rfl

private theorem compatible_iff_modelTransition {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] (r : ℕ∞) (c d : ModelChart n k M) :
    ContDiffCompatible r c d ↔ ModelTransitionContDiff r (c.symm.trans d) :=
  transition_ambient.symm

theorem mixedContDiffCompatible_iff_halfSpace :
    mixedContDiffCompatible_iff_halfSpaceType := by
  intro n M _ r e he hD c d
  have hcharts := congrArg₂ (fun f g : ModelChart n .halfSpace M => ContDiffCompatible r f g)
    (chartToHalfSpace_eq e c) (chartToHalfSpace_eq e d)
  refine Iff.trans ?_ (Iff.of_eq hcharts.symm)
  change ModelTransitionContDiff r (c.2.symm.trans d.2) ↔
    ContDiffCompatible r (c.2.trans (modelInclusion e c.1)) (d.2.trans (modelInclusion e d.1))
  rw [compatible_iff_modelTransition, trans_symm_eq_symm_trans_symm]
  simpa only [trans_assoc] using transition_change
    (modelInclusion e c.1) (modelInclusion e d.1) (c.2.symm.trans d.2)
    (inclusion_source he c.1) (inclusion_source he d.1)
    (inclusion_regular hD c.1) (inclusion_regular hD d.1)

private theorem chartToHalfSpace_source {n : ℕ} {M : Type u} [TopologicalSpace M]
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (he : e.source = univ) (c : MixedModelChartValue n M) :
    (chartToHalfSpace e c).source = c.2.source := by
  rw [chartToHalfSpace_eq, trans_source, inclusion_source he]
  simp

theorem isMixedContDiffAtlas_iff_halfSpace :
    isMixedContDiffAtlas_iff_halfSpaceType := by
  intro n M _ r e he hD A
  constructor
  · rintro ⟨hcover, hcompat⟩
    refine ⟨fun p => ?_, ?_⟩
    · obtain ⟨c, hc, hp⟩ := hcover p
      exact ⟨chartToHalfSpace e c, mem_image_of_mem _ hc, chartToHalfSpace_source he c ▸ hp⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      exact (mixedContDiffCompatible_iff_halfSpace he hD c d).mp (hcompat c hc d hd)
  · rintro ⟨hcover, hcompat⟩
    refine ⟨fun p => ?_, fun c hc d hd => ?_⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, hp⟩ := hcover p
      exact ⟨c, hc, chartToHalfSpace_source he c ▸ hp⟩
    · exact (mixedContDiffCompatible_iff_halfSpace he hD c d).mpr
        (hcompat _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hd))

theorem mixedMaximalExtension_eq_preimage :
    mixedMaximalExtension_eq_preimageType := by
  intro n M _ r e he hD A
  ext c
  constructor
  · rintro hc _ ⟨d, hd, rfl⟩
    exact (mixedContDiffCompatible_iff_halfSpace he hD c d).mp (hc d hd)
  · intro hc d hd
    exact (mixedContDiffCompatible_iff_halfSpace he hD c d).mpr
      (hc _ (mem_image_of_mem _ hd))

private theorem mixed_subset_extension {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {A B : Set (MixedModelChartValue n M)} (hB : IsMixedContDiffAtlas r B) (hAB : A ⊆ B) :
    B ⊆ mixedMaximalExtension r A :=
  fun c hc d hd => hB.2 c hc d (hAB hd)

private theorem mixed_extension_atlas
    {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {A : Set (MixedModelChartValue n M)} (hA : IsMixedContDiffAtlas r A) :
    IsMixedContDiffAtlas r (mixedMaximalExtension r A) := by
  obtain ⟨e, he, hD, _⟩ := exists_modelChange n
  have hsurj : Function.Surjective (chartToHalfSpace e : MixedModelChartValue n M → _) :=
    fun c => ⟨⟨.halfSpace, c⟩, rfl⟩
  have hA' := (isMixedContDiffAtlas_iff_halfSpace he (hD r) A).mp hA
  apply (isMixedContDiffAtlas_iff_halfSpace he (hD r) _).mpr
  have himage : chartToHalfSpace e '' mixedMaximalExtension r A =
      maximalExtension r (chartToHalfSpace e '' A) :=
    (congrArg (fun B => chartToHalfSpace e '' B)
      (mixedMaximalExtension_eq_preimage he (hD r) A)).trans (image_preimage_eq _ hsurj)
  exact himage.symm ▸ maximalExtension_isContDiffAtlas hA'

theorem mixedMaximalExtension_isMaximal : mixedMaximalExtension_isMaximalType := by
  intro n M _ r A hA
  refine ⟨mixed_extension_atlas hA, fun B hB hsub => ?_⟩
  have hA' := mixed_subset_extension hA (Subset.rfl : A ⊆ A)
  exact (mixed_subset_extension hB (hA'.trans hsub)).antisymm hsub

theorem exists_unique_mixedMaximalExtension : exists_unique_mixedMaximalExtensionType := by
  intro n M _ r A hA
  refine ⟨mixedMaximalExtension r A,
    ⟨mixedMaximalExtension_isMaximal hA, mixed_subset_extension hA Subset.rfl⟩,
    ?_⟩
  rintro B ⟨hB, hAB⟩
  exact (hB.2 _ (mixed_extension_atlas hA) (mixed_subset_extension hB.1 hAB)).symm

end Geo06.SmoothAtlases
