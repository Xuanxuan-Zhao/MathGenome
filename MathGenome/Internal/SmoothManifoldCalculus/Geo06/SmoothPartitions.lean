import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions

namespace Geo06.SmoothPartitions

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.PartitionData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases
open Specs.Geo06.SmoothPartitions
open Set Filter
open scoped Topology ENNReal

def MixedScalarSmooth_conditional.{u} : MixedScalarSmoothType.{u} :=
  @MixedScalarSmoothValue.{u}

private theorem isClosed_coordinateClosedBall {n : ℕ} (z : Euclidean n) (R : ℝ) :
    IsClosed (coordinateClosedBall z R) :=
  Metric.isClosed_closedBall.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

private theorem isCompact_relativeClosedBall {n : ℕ} {a : ModelKind}
    (z : ModelSpace n a) (R : ℝ) :
    IsCompact (Subtype.val ⁻¹' coordinateClosedBall z.val R : Set (ModelSpace n a)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hK : IsCompact (coordinateClosedBall z.val R) := by
    convert (isCompact_closedBall (e.symm z.val) R).image e.continuous using 1
    exact (e.toHomeomorph.image_eq_preimage_symm _).symm
  have he := (_root_.SmoothManifolds.isClosed_modelSet n a).isClosedEmbedding_subtypeVal
  exact he.isCompact_preimage hK

theorem exists_model_ball_bump_conditional : exists_model_ball_bumpType := by
  intro n a x r R hr hrR
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let B : ContDiffBump (e x.val) := ⟨r, R, hr, hrR⟩
  let b : Euclidean n → ℝ := fun y => B (e y)
  have hzero : Function.support b ⊆ coordinateClosedBall x.val R := by
    intro y hy
    have hyB : e y ∈ Function.support B := hy
    rw [B.support_eq] at hyB
    exact Metric.ball_subset_closedBall hyB
  have hsupp : sectionSupport b ⊆ coordinateClosedBall x.val R :=
    closure_minimal hzero (isClosed_coordinateClosedBall _ _)
  have hrel : sectionSupport (fun y : ModelSpace n a => b y.val) ⊆
      Subtype.val ⁻¹' coordinateClosedBall x.val R :=
    closure_minimal (fun _ hy => hzero hy)
      ((isClosed_coordinateClosedBall _ _).preimage continuous_subtype_val)
  exact ⟨b, B.contDiff.comp e.contDiff, fun y => ⟨B.nonneg, B.le_one⟩,
    fun _ hy => B.one_of_mem_closedBall hy, hsupp, hrel,
    (isCompact_relativeClosedBall x R).of_isClosed_subset isClosed_closure hrel⟩

/-- An ambient extension of a map between models gives the corresponding
coordinate germ along any continuous map into its relatively open domain. -/
private theorem extension_along_model_map.{u} {M : Type u} [TopologicalSpace M]
    {n m : ℕ} {a b : ModelKind} {x : M} {r : ℕ∞}
    {s : Set (ModelSpace n a)} (hs : IsOpen s)
    {p : M → ModelSpace n a} (hp : ContinuousAt p x) (hx : p x ∈ s)
    {g : ModelSpace n a → ModelSpace m b}
    (hg : ModelMapContDiffOn r s (fun z => g z.val)) :
    LocalCoordinateExtension r (fun y => (p y).val) (fun y => (g (p y)).val) x := by
  obtain ⟨V, hV, hxV, G, hG, heq⟩ := hg ⟨p x, hx⟩
  refine ⟨V, hV, hxV, G, hG, ?_⟩
  filter_upwards [hp.preimage_mem_nhds (hs.mem_nhds hx),
    (continuous_subtype_val.continuousAt.comp hp).preimage_mem_nhds
      (hV.mem_nhds hxV)] with y hy hyV
  exact heq ⟨p y, hy⟩ hyV

private theorem extension_between_mixed_charts.{u} {n : ℕ} {M : Type u} [TopologicalSpace M]
    {e d : MixedModelChartValue n M} {x : M} (he : x ∈ e.2.source) (hd : x ∈ d.2.source)
    (h : MixedContDiffCompatible (⊤ : ℕ∞) e d) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e.2 y).val) (fun y => (d.2 y).val) x := by
  let g := e.2.symm.trans d.2
  have hmem : e.2 x ∈ g.source := by
    refine ⟨e.2.map_source he, ?_⟩
    change e.2.symm (e.2 x) ∈ d.2.source
    simpa only [e.2.left_inv he] using hd
  apply _root_.SmoothManifolds.LocalCoordinateExtension.congr
    (extension_along_model_map g.open_source (e.2.continuousAt he) hmem h.1)
  filter_upwards [e.2.open_source.mem_nhds he] with y hy
  simp only [OpenPartialHomeomorph.trans_apply, e.2.left_inv hy]

theorem exists_chart_ball_bump_conditional.{u} : exists_chart_ball_bumpType.{u} := by
  classical
  intro n M _ S e he x hx r R hr hrR hball
  obtain ⟨b, hb, hb01, hb1, _, hbsupp, _⟩ :=
    exists_model_ball_bump_conditional n e.1 (e.2 x) r R hr hrR
  let f : M → ℝ := e.2.source.indicator (fun y => b (e.2 y).val)
  let K : Set M := e.2.symm '' (Subtype.val ⁻¹' coordinateClosedBall (e.2 x).val R)
  have hK : IsCompact K :=
    (isCompact_relativeClosedBall (e.2 x) R).image_of_continuousOn
      (e.2.symm.continuousOn.mono hball)
  let : T2Space M := S.hausdorff
  have hKsource : K ⊆ e.2.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.2.map_target (hball hz)
  have hfsupp : Function.support f ⊆ K := by
    intro y hy
    have hys : y ∈ e.2.source := by
      by_contra hys
      exact hy (by simp [f, hys])
    have hbey : e.2 y ∈ Function.support (fun z : ModelSpace n e.1 => b z.val) := by
      simpa [f, hys, Function.mem_support] using hy
    exact ⟨e.2 y, hbsupp (subset_closure hbey), e.2.left_inv hys⟩
  have hfs : sectionSupport f ⊆ K := closure_minimal hfsupp hK.isClosed
  refine ⟨b, f, hb, rfl, ?_, ?_, ?_, hfs, hK.of_isClosed_subset isClosed_closure hfs⟩
  · intro y
    by_cases hys : y ∈ e.2.source
    · have heq : (fun z => b (e.2 z).val) =ᶠ[𝓝 y] f := by
        filter_upwards [e.2.open_source.mem_nhds hys] with z hz
        simp [f, hz]
      refine ⟨(hb.continuous.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (e.2.continuousAt hys))).congr_of_eventuallyEq
          heq.symm, ?_⟩
      intro d hd hyd
      have hde := extension_between_mixed_charts hyd hys (S.smoothStructure.property.1.2 d hd e he)
      have hloc : LocalCoordinateExtension (⊤ : ℕ∞) (fun z => (e.2 z).val)
          (fun z (_ : Fin 1) => f z) y :=
        ⟨univ, isOpen_univ, mem_univ _, fun z _ => b z,
          contDiffOn_pi.mpr (fun _ => hb.contDiffOn), heq.mono (fun _ hz => funext fun _ => hz)⟩
      exact _root_.SmoothManifolds.LocalCoordinateExtension.comp hloc hde
    · have hz : (fun _ : M => (0 : ℝ)) =ᶠ[𝓝 y] f := by
        filter_upwards [hK.isClosed.compl_mem_nhds (fun hy => hys (hKsource hy))] with z hz
        exact (Function.notMem_support.mp (fun hn => hz (hfsupp hn))).symm
      refine ⟨continuousAt_const.congr_of_eventuallyEq hz.symm, ?_⟩
      intro d _ _
      exact ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const,
        hz.mono (fun _ h => funext fun _ => h)⟩
  · intro y
    by_cases hy : y ∈ e.2.source
    · simpa [f, hy] using hb01 (e.2 y).val
    · simp [f, hy]
  · rintro _ ⟨z, hz, rfl⟩
    have hzR : z ∈ Subtype.val ⁻¹' coordinateClosedBall (e.2 x).val R :=
      Metric.closedBall_subset_closedBall hrR.le hz
    have hzt := hball hzR
    simp [f, e.2.map_target hzt, e.2.right_inv hzt, hb1 hz]

theorem exists_local_bump_conditional.{u} : exists_local_bumpType.{u} :=
  @_root_.SmoothManifolds.exists_local_bump.{u}

theorem exists_smooth_partition_conditional.{u,v} : exists_smooth_partitionType.{u,v} :=
  @_root_.SmoothManifolds.exists_smooth_partition.{u,v}

theorem group_smooth_partition_conditional.{u,v,w} : group_smooth_partitionType.{u,v,w} :=
  @_root_.SmoothManifolds.group_smooth_partition.{u,v,w}

theorem exists_mixed_smooth_partition_conditional.{u,v} : exists_mixed_smooth_partitionType.{u,v} := by
  intro n M _ S ι U hU hcover
  obtain ⟨j, hj, hjs, _⟩ := Geo06.SmoothAtlases.exists_modelChange n
  let A := chartToHalfSpace j '' S.smoothStructure.val
  have hA : IsContDiffAtlasValue ⊤ A :=
    (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hj (hjs ⊤) _).mp
      S.smoothStructure.property.1
  let T : SmoothManifoldValue n .halfSpace M :=
    ⟨⟨S.hausdorff, S.secondCountable, A, hA.1⟩,
      ⟨maximalExtensionValue ⊤ A, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
  have hsub : A ⊆ T.smoothStructure.val := Geo06.SmoothAtlases.subset_maximalExtension hA
  obtain ⟨ρ, ⟨hsmooth, hnonneg, hlf, hsum⟩, hsubordinate⟩ :=
    exists_smooth_partition_conditional T U hU hcover
  refine ⟨ρ, ?_, hnonneg, hlf, hsum, hsubordinate⟩
  intro i x
  have h := hsmooth i x
  refine ⟨(continuous_apply (0 : Fin 1)).continuousAt.comp h.1, ?_⟩
  intro e he hx
  have heA : chartToHalfSpace j e ∈ A := mem_image_of_mem _ he
  rcases e with ⟨k, e⟩
  cases k with
  | halfSpace =>
    exact h.2 _ (hsub heA) hx
  | euclidean =>
    have hx' : x ∈ (e.trans j).source := ⟨hx, by simp [hj]⟩
    have hlocal := h.2 (e.trans j) (hsub heA) hx'
    have hcoord := extension_along_model_map j.open_source (e.continuousAt hx)
      (show e x ∈ j.source by simp [hj]) (hjs ⊤).1
    exact _root_.SmoothManifolds.LocalCoordinateExtension.comp hlocal hcoord

end Geo06.SmoothPartitions

def _root_.«Geo06».«SmoothPartitions».«MixedScalarSmooth» : _root_.«Specs».«Geo06».«SmoothPartitions».«MixedScalarSmoothType» :=
  @_root_.«Geo06».«SmoothPartitions».«MixedScalarSmooth_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«exists_chart_ball_bump» : _root_.«Specs».«Geo06».«SmoothPartitions».«exists_chart_ball_bumpType» :=
  @_root_.«Geo06».«SmoothPartitions».«exists_chart_ball_bump_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«exists_local_bump» : _root_.«Specs».«Geo06».«SmoothPartitions».«exists_local_bumpType» :=
  @_root_.«Geo06».«SmoothPartitions».«exists_local_bump_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«exists_mixed_smooth_partition» : _root_.«Specs».«Geo06».«SmoothPartitions».«exists_mixed_smooth_partitionType» :=
  @_root_.«Geo06».«SmoothPartitions».«exists_mixed_smooth_partition_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«exists_model_ball_bump» : _root_.«Specs».«Geo06».«SmoothPartitions».«exists_model_ball_bumpType» :=
  @_root_.«Geo06».«SmoothPartitions».«exists_model_ball_bump_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«exists_smooth_partition» : _root_.«Specs».«Geo06».«SmoothPartitions».«exists_smooth_partitionType» :=
  @_root_.«Geo06».«SmoothPartitions».«exists_smooth_partition_conditional»
theorem _root_.«Geo06».«SmoothPartitions».«group_smooth_partition» : _root_.«Specs».«Geo06».«SmoothPartitions».«group_smooth_partitionType» :=
  @_root_.«Geo06».«SmoothPartitions».«group_smooth_partition_conditional»
