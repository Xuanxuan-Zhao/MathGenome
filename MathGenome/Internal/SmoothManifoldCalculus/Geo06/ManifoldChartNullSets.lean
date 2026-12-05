import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldChartNullSets
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

namespace Geo06.ManifoldChartNullSets

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.AtlasData
open Specs.Geo06.SmoothAtlases (ModelTransitionContDiff)
open Specs.Geo06.ManifoldChartNullSets
open Set MeasureTheory

universe u

abbrev NullInChart : NullInChartType.{u} := @NullInChartValue.{u}
abbrev NullInCharts : NullInChartsType.{u} := @NullInChartsValue.{u}
abbrev IsNull : IsNullType.{u} := @IsNullValue.{u}
abbrev NullInMixedCharts : NullInMixedChartsType.{u} := @NullInMixedChartsValue.{u}
abbrev IsMixedNull : IsMixedNullType.{u} := @IsMixedNullValue.{u}

private theorem image_null_of_open_patches {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] {n : ℕ} {s : Set M} {f : M → Euclidean n}
    (h : ∀ x ∈ s, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ volume (f '' (s ∩ V)) = 0) :
    volume (f '' s) = 0 := by
  classical
  choose V hopen hmem hnull using h
  obtain ⟨J, hJ, hcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    (fun x : s => V x x.property) (fun x => hopen x x.property) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem x hx⟩)
  apply measure_mono_null (t := ⋃ j ∈ J, f '' (s ∩ V j j.property))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨j, hj, ⟨x, ⟨hx, hxj⟩, rfl⟩⟩
  · exact (measure_biUnion_null_iff hJ).mpr (fun j _ => hnull j j.property)

private theorem null_image_on_transition_patch {n : ℕ} {k l : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {c : ModelChart n k M} {d : ModelChart n l M}
    (hcd : ModelTransitionContDiff r (c.symm.trans d))
    {s : Set M} (hs : NullInChartValue c s) {p : M}
    (hpc : p ∈ c.source) (hpd : p ∈ d.source) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      volume ((fun x => (d x).val) '' ((s ∩ d.source) ∩ V)) = 0 := by
  have hsource {x : M} (hc : x ∈ c.source) (hd : x ∈ d.source) :
      c x ∈ (c.symm.trans d).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hc, by simpa only [mem_preimage, c.left_inv hc] using hd⟩
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := hcd.1 ⟨c p, hsource hpc hpd⟩
  let V : Set M := c.source ∩ c ⁻¹' (Subtype.val ⁻¹' U)
  refine ⟨V, c.isOpen_inter_preimage (hU.preimage continuous_subtype_val), ⟨hpc, hpU⟩, ?_⟩
  let W := (s ∩ d.source) ∩ V
  let E := (fun x => (c x).val) '' W
  have hEU : E ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2
  have hW : W ⊆ s ∩ c.source := fun _ hx => ⟨hx.1.1, hx.2.1⟩
  have hE : volume E = 0 := measure_mono_null (image_mono hW) hs
  have hF₁ : ContDiffOn ℝ 1 F U := hF.of_le (by exact_mod_cast hr)
  have hFd : DifferentiableOn ℝ F E := by
    intro z hz
    exact ((hF₁.contDiffAt (hU.mem_nhds (hEU hz))).differentiableAt_one).differentiableWithinAt
  apply measure_mono_null (t := F '' E) _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hFd hE)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(c x).val, ⟨x, hx, rfl⟩, ?_⟩
  have hFx := heq ⟨c x, hsource hx.2.1 hx.1.2⟩ hx.2.2
  simpa only [OpenPartialHomeomorph.trans_apply, c.left_inv hx.2.1] using hFx

theorem nullInChart_on_overlap : nullInChart_on_overlapType.{u} := by
  intro n k l M _ _ r hr c d hcd s hs
  apply image_null_of_open_patches
  intro p hp
  obtain ⟨V, hV, hpV, hnull⟩ :=
    null_image_on_transition_patch hr hcd hs hp.1.2 hp.2
  refine ⟨V, hV, hpV, measure_mono_null (image_mono ?_) hnull⟩
  intro q hq
  exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩

theorem compatible_chart_null : compatible_chart_nullType.{u} := by
  intro n k l M _ _ r hr A hA s hs d hcd
  apply image_null_of_open_patches
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hA p
  exact null_image_on_transition_patch hr (hcd c hc) (hs c hc) hpc hp.2

private theorem model_transition_symm {n : ℕ} {k l : ModelKind} {r : ℕ∞}
    (e : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l))
    (h : ModelTransitionContDiff r e) : ModelTransitionContDiff r e.symm :=
  ⟨h.2, h.1⟩

private theorem model_map_of_contDiffOnModel {n : ℕ} {k : ModelKind} {r : ℕ∞}
    {f : ModelSpace n k → ModelSpace n k} {s : Set (ModelSpace n k)}
    (h : ContDiffOnModel r f s) : ModelMapContDiffOn r s (fun x => f x.val) := by
  intro x
  obtain ⟨U, hU, hx, F, hF, heq⟩ := h x.val x.property
  exact ⟨U, hU, hx, F, hF, fun y hy => heq y.val y.property hy⟩

theorem nullInCharts_iff_of_compatible : nullInCharts_iff_of_compatibleType.{u} := by
  intro n k M _ _ r hr A B hA hB hAB s
  have htrans : ∀ c ∈ A, ∀ d ∈ B, ModelTransitionContDiff r (c.symm.trans d) := by
    intro c hc d hd
    exact ⟨model_map_of_contDiffOnModel (hAB c hc d hd).1,
      model_map_of_contDiffOnModel (hAB c hc d hd).2⟩
  constructor
  · intro hs d hd
    exact compatible_chart_null hr hA hs d (fun c hc => htrans c hc d hd)
  · intro hs c hc
    exact compatible_chart_null hr hB hs c (fun d hd =>
      model_transition_symm (c.symm.trans d) (htrans c hc d hd))

theorem nullInCharts_iff : nullInCharts_iffType.{u} := by
  intro n k M _ T A hA hcompat s
  let := T.topologicalManifold.secondCountable
  exact nullInCharts_iff_of_compatible le_top hA
    T.smoothStructure.property.1.1 hcompat s

theorem compatible_mixed_chart_null : compatible_mixed_chart_nullType.{u} := by
  intro n M _ _ r hr A hA s hs d hcd
  apply image_null_of_open_patches
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hA p
  exact null_image_on_transition_patch hr (hcd c hc) (hs c hc) hpc hp.2

theorem nullInMixedCharts_iff_of_compatible :
    nullInMixedCharts_iff_of_compatibleType.{u} := by
  intro n M _ _ r hr A B hA hB hAB s
  constructor
  · intro hs d hd
    exact compatible_mixed_chart_null hr hA hs d (fun c hc => hAB c hc d hd)
  · intro hs c hc
    exact compatible_mixed_chart_null hr hB hs c (fun d hd =>
      model_transition_symm (c.2.symm.trans d.2) (hAB c hc d hd))

theorem nullInMixedCharts_iff : nullInMixedCharts_iffType.{u} := by
  intro n M _ T A hA hcompat s
  let := T.secondCountable
  exact nullInMixedCharts_iff_of_compatible le_top hA
    T.smoothStructure.property.1.1 hcompat s

theorem coordinate_volume_zero_eq_count : coordinate_volume_zero_eq_countType := by
  change (volume : Measure (Euclidean 0)) = Measure.count
  rw [Measure.volume_pi_eq_dirac (0 : Euclidean 0), Subsingleton.count_eq_dirac (0 : Euclidean 0)]

private theorem not_nullInChart_of_mem_zero {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {c : ModelChart 0 k M} {s : Set M} {p : M} (hp : p ∈ s ∩ c.source) :
    ¬ NullInChartValue c s := by
  intro h
  have hsub : {(c p).val} ⊆ (fun x => (c x).val) '' (s ∩ c.source) :=
    singleton_subset_iff.mpr (mem_image_of_mem _ hp)
  have hz := measure_mono_null hsub h
  rw [show (volume : Measure (Euclidean 0)) = Measure.count from
    coordinate_volume_zero_eq_count, Measure.count_singleton] at hz
  exact one_ne_zero hz

private theorem nullInChart_empty {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (c : ModelChart n k M) : NullInChartValue c ∅ := by
  simp [NullInChartValue]

theorem nullInCharts_zero_iff : nullInCharts_zero_iffType.{u} := by
  intro k M _ A hA s
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨c, hc, hpc⟩ := hA p
    exact not_nullInChart_of_mem_zero ⟨hp, hpc⟩ (hs c hc)
  · rintro rfl c _
    exact nullInChart_empty c

theorem nullInMixedCharts_zero_iff : nullInMixedCharts_zero_iffType.{u} := by
  intro M _ A hA s
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨c, hc, hpc⟩ := hA p
    exact not_nullInChart_of_mem_zero ⟨hp, hpc⟩ (hs c hc)
  · rintro rfl c _
    exact nullInChart_empty c.2

private theorem model_subset_closure_interior (n : ℕ) (k : ModelKind) :
    modelSet n k ⊆ closure (interior (modelSet n k)) := by
  cases k with
  | euclidean => simp [modelSet]
  | halfSpace =>
    cases n with
    | zero => simp [modelSet, halfSpaceSet]
    | succ n =>
      let g : Euclidean (n + 1) → ℝ := fun x => x (Fin.last n)
      have hg : Continuous g := continuous_apply (Fin.last n)
      have hgo : IsOpenMap g := isOpenMap_eval (Fin.last n)
      change g ⁻¹' Ici 0 ⊆ closure (interior (g ⁻¹' Ici 0))
      rw [← hgo.preimage_interior_eq_interior_preimage hg, interior_Ici,
        ← hgo.preimage_closure_eq_closure_preimage hg, closure_Ioi]

theorem model_open_volume_pos : model_open_volume_posType := by
  intro n k s hs hne
  obtain ⟨O, hO, hOs⟩ := hs.image_val
  obtain ⟨x, hx⟩ := hne
  have hxO : x.val ∈ O := (hOs ▸ mem_image_of_mem Subtype.val hx).1
  have hneO : (O ∩ interior (modelSet n k)).Nonempty :=
    mem_closure_iff.mp (model_subset_closure_interior n k x.property) O hO hxO
  apply ((hO.inter isOpen_interior).measure_pos volume hneO).trans_le
  rw [hOs]
  exact measure_mono (inter_subset_inter_right O interior_subset)

end Geo06.ManifoldChartNullSets
