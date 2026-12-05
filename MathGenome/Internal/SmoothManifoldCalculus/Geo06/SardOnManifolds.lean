import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SardOnManifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanSard
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldChartNullSets
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import Batteries.Tactic.OpenPrivate

namespace Geo06.SardOnManifolds

open _root_.SmoothManifolds (ModelKind manifoldContDiff_of_le)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.MapClasses (smoothAtlas_contDiff_one)
open Specs.Geo06.SardOnManifolds
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue IsRegularValueValue)
open Specs.Geo06.ManifoldChartNullSets (IsNullValue IsMixedNullValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifold ModelTransitionContDiff chartToHalfSpace)
open Set Filter MeasureTheory
open scoped Topology ContDiff

universe u v

open private image_null_of_open_patches from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldChartNullSets
open private converted_chart_source converted_chart_germs from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

abbrev criticalValues := @criticalValuesValue

/-- A single ambient extension represents the coordinate germ at each point
of a sufficiently small open neighborhood. -/
private theorem local_coordinate_patch {m n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {e : ModelChart m a M} {g : M → Euclidean n} {p : M}
    (hp : p ∈ e.source)
    (hext : LocalCoordinateExtension (⊤ : ℕ∞) (fun q => (e q).val) g p) :
    ∃ (V : Set M) (U : Set (Euclidean m)) (F : Euclidean m → Euclidean n),
      IsOpen V ∧ p ∈ V ∧ IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ q ∈ V, q ∈ e.source ∧ (e q).val ∈ U ∧
        (fun x => F (e x).val) =ᶠ[𝓝 q] g := by
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := hext
  have hpatch : ∀ᶠ q in 𝓝 p, q ∈ e.source ∧ (e q).val ∈ U ∧
      (fun x => F (e x).val) =ᶠ[𝓝 q] g := by
    filter_upwards [e.open_source.mem_nhds hp,
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hp)).preimage_mem_nhds
        (hU.mem_nhds hpU), heq.eventuallyEq_nhds] with q hq hqU hg
    exact ⟨hq, hqU, hg⟩
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp hpatch
  exact ⟨V, U, F, hV, hpV, hU, hF, fun _ hq => hsub hq⟩

private theorem submersion_iff_chartDerivative {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N} {f : M → N}
    (hf : IsSmoothMap S T f) {p : M} {e : ModelChart m a M} {d : ModelChart n b N}
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hpe : p ∈ e.source) (hpd : f p ∈ d.source) :
    IsSubmersionAtValue S.smoothStructure.val T.smoothStructure.val f p ↔
      Function.Surjective (chartDerivative e d f p) :=
  (Geo06.ManifoldMapClasses.chart_invariants (smoothAtlas_contDiff_one S)
    (smoothAtlas_contDiff_one T) f p
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ f le_top hf p) e d he hd hpe hpd).2.2

theorem sard : sardType.{u,v} := by
  intro m n a b M N _ _ S T f hf d hd
  let := S.topologicalManifold.secondCountable
  let C := {p | ¬ IsSubmersionAtValue S.smoothStructure.val T.smoothStructure.val f p ∧
    f p ∈ d.source}
  have hnull : volume ((fun p => (d (f p)).val) '' C) = 0 := by
    apply image_null_of_open_patches
    intro p hp
    obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨V, U, F, hV, hpV, hU, hF, hpatch⟩ :=
      local_coordinate_patch hpe ((hf p).2 e he d hd hpe hp.2)
    refine ⟨V, hV, hpV, measure_mono_null ?_ (Geo06.euclidean_sard m n U F hU hF)⟩
    rintro _ ⟨q, ⟨hqC, hqV⟩, rfl⟩
    obtain ⟨hqe, hqU, hg⟩ := hpatch q hqV
    have hD : chartDerivative e d f q = fderiv ℝ F (e q).val :=
      _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ q hqe _
        ⟨F, ((hF.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt, hg⟩
    refine ⟨(e q).val, ⟨hqU, ?_⟩, hg.eq_of_nhds⟩
    rw [← hD]
    exact fun hsurj => hqC.1 ((submersion_iff_chartDerivative hf he hd hqe hqC.2).2 hsurj)
  apply measure_mono_null _ hnull
  rintro _ ⟨y, ⟨⟨p, hp, rfl⟩, hpd⟩, rfl⟩
  exact ⟨p, ⟨hp, hpd⟩, rfl⟩

theorem image_null_of_dimension_lt : image_null_of_dimension_ltType.{u,v} := by
  intro m n a b M N _ _ S T f hf hmn d hd
  apply measure_mono_null _ (sard S T f hf d hd)
  rintro _ ⟨y, ⟨⟨p, rfl⟩, hpd⟩, rfl⟩
  refine ⟨f p, ⟨⟨p, ?_, rfl⟩, hpd⟩, rfl⟩
  intro hsub
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  have hsurj := (submersion_iff_chartDerivative hf he hd hpe hpd).1 hsub
  have hdim := LinearMap.finrank_le_finrank_of_surjective
    (f := (chartDerivative e d f p).toLinearMap) hsurj
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  exact (not_le_of_gt hmn) hdim

theorem criticalValues_target_zero : criticalValues_target_zeroType.{u,v} := by
  intro m a b M N _ _ S T f hf
  exact (Geo06.ManifoldChartNullSets.nullInCharts_zero_iff
    T.smoothStructure.property.1.1 _).1 (sard S T f hf)

private theorem dense_complement_of_null {n : ℕ} {b : ModelKind} {N : Type v}
    [TopologicalSpace N] {T : SmoothManifold n b N} {s : Set N}
    (hs : IsNullValue T s) : Dense sᶜ := by
  classical
  refine dense_iff_inter_open.mpr fun U hU hne => ?_
  by_contra h
  have hsub : U ⊆ s := fun y hy => by
    by_contra hys
    exact h ⟨y, hy, hys⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨d, hd, hyd⟩ := T.smoothStructure.property.1.1 y
  let W := d.target ∩ d.symm ⁻¹' U
  have hW : IsOpen W := d.symm.isOpen_inter_preimage hU
  have hyW : d y ∈ W := ⟨d.map_source hyd, by simpa only [mem_preimage, d.left_inv hyd] using hy⟩
  have hpos := Geo06.ManifoldChartNullSets.model_open_volume_pos hW ⟨d y, hyW⟩
  have hnull : volume (Subtype.val '' W : Set (Euclidean n)) = 0 := by
    apply measure_mono_null _ (hs d hd)
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    exact ⟨d.symm z, ⟨hsub hzU, d.map_target hz⟩, congrArg Subtype.val (d.right_inv hz)⟩
  exact (ne_of_gt hpos) hnull

theorem regularValues_dense : regularValues_denseType.{u,v} := by
  intro m n a b M N _ _ S T f hf _
  apply (dense_complement_of_null (sard S T f hf)).mono
  intro y hy p hpy
  by_contra hcrit
  exact hy ⟨p, hcrit, hpy⟩

private def halfSpacePresentation {n : ℕ} {X : Type u} [TopologicalSpace X]
    (S : MixedSmoothManifold n X)
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (he : e.source = univ) (hE : ModelTransitionContDiff (⊤ : ℕ∞) e) :
    SmoothManifold n .halfSpace X :=
  let A := chartToHalfSpace e '' S.smoothStructure.val
  let hA : IsContDiffAtlas (⊤ : ℕ∞) A :=
    (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he hE _).mp
      S.smoothStructure.property.1
  ⟨⟨S.hausdorff, S.secondCountable, A, hA.1⟩,
    ⟨_, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩

private theorem mixed_null_of_presentation {n : ℕ} {N : Type v} [TopologicalSpace N]
    {T : MixedSmoothManifold n N} {T' : SmoothManifold n .halfSpace N}
    (hT : IsHalfSpacePresentation T T') {s : Set N} (hs : IsNullValue T' s) :
    IsMixedNullValue T s := by
  let := T.secondCountable
  obtain ⟨e, he, hE, hstructure⟩ := hT
  intro d hd
  let c := chartToHalfSpace e d
  have hc : c ∈ T'.smoothStructure.val := by
    rw [hstructure]
    exact Geo06.SmoothAtlases.subset_maximalExtension
      ((Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he hE _).mp
        T.smoothStructure.property.1) (mem_image_of_mem _ hd)
  have hsource : c.source = d.2.source := converted_chart_source e he d
  apply image_null_of_open_patches
  rintro p ⟨_, hp⟩
  obtain ⟨V, U, F, hV, hpV, hU, hF, hpatch⟩ :=
    local_coordinate_patch (hsource ▸ hp) (converted_chart_germs he hE d hp).2
  let Z := (fun q => (c q).val) '' ((s ∩ d.2.source) ∩ V)
  have hz : volume Z = 0 := measure_mono_null (image_mono (by
    rintro q ⟨⟨hqs, hqd⟩, _⟩
    exact ⟨hqs, hsource ▸ hqd⟩)) (hs c hc)
  have hdiff : DifferentiableOn ℝ F Z := by
    rintro _ ⟨q, ⟨_, hqV⟩, rfl⟩
    exact ((hF.contDiffAt (hU.mem_nhds (hpatch q hqV).2.1)).differentiableAt
      (by simp)).differentiableWithinAt
  refine ⟨V, hV, hpV, measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hz)⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(c q).val, ⟨q, hq, rfl⟩, (hpatch q hq.2).2.2.eq_of_nhds⟩

theorem mixed_sard : mixed_sardType.{u,v} := by
  intro m n M N _ _ S T f hf
  obtain ⟨e, he, hE, _⟩ := Geo06.SmoothAtlases.exists_modelChange m
  obtain ⟨d, hd, hD, _⟩ := Geo06.SmoothAtlases.exists_modelChange n
  let S' := halfSpacePresentation S he (hE ⊤)
  let T' := halfSpacePresentation T hd (hD ⊤)
  have hS' : IsHalfSpacePresentation S S' := ⟨e, he, hE ⊤, rfl⟩
  have hT' : IsHalfSpacePresentation T T' := ⟨d, hd, hD ⊤, rfl⟩
  have hA := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he (hE ⊤) _).mp
    S.smoothStructure.property.1
  have hB := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hd (hD ⊤) _).mp
    T.smoothStructure.property.1
  have hf' : IsSmoothMap S' T' f :=
    (Geo06.ManifoldMaps.manifoldContDiff_maximalExtension_iff _ _ _ hA hB f).2
      (fun p => (Geo06.ManifoldMaps.mixedManifoldContDiffAt_iff_halfSpace _ _ _ e d
        he (hE ⊤) hd (hD ⊤) f p).1 (hf p))
  refine ⟨S', T', hS', hT', hf',
    mixed_null_of_presentation hT' (sard S' T' f hf'),
    fun hmn => mixed_null_of_presentation hT' (image_null_of_dimension_lt S' T' f hf' hmn),
    regularValues_dense S' T' f hf', ?_⟩
  rintro rfl
  exact criticalValues_target_zero S' T' f hf'

end Geo06.SardOnManifolds
