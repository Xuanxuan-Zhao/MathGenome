import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SubmersionLocalSections
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

namespace Geo06.SubmersionLocalSections

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData
open Specs.Geo06.SubmersionLocalSections
open Specs.Geo06.InteriorConstantRank
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)
open Set Filter
open scoped Topology ContDiff

universe u v

/-- Fill the unused coordinates of the source with zeros. -/
private noncomputable def insertZeros (m n : ℕ) : E n →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap {
    toFun := normalProjection n m n
    map_add' := by
      intro x y
      ext i
      by_cases hi : i.val < n <;>
        simp [Specs.D04.C04.ConstantRank.normalProjection, hi]
    map_smul' := by
      intro t x
      ext i
      by_cases hi : i.val < n <;>
        simp [Specs.D04.C04.ConstantRank.normalProjection, hi] }

private theorem project_insertZeros {m n : ℕ} (hnm : n ≤ m) (z : E n) :
    normalProjection m n n (insertZeros m n z) = z := by
  ext i
  simp [Specs.D04.C04.ConstantRank.normalProjection, insertZeros,
    lt_of_lt_of_le i.isLt hnm]

/-- Smoothness in the new coordinates transfers to the given smooth atlases. -/
private theorem smoothAt_of_compatible {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    {e : ModelChart m a M} {d : ModelChart n b N}
    {c : OpenPartialHomeomorph M (E m)} {t : OpenPartialHomeomorph N (E n)}
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hc : CompatibleCoordinates ⊤ e c) (ht : CompatibleCoordinates ⊤ d t)
    (f : M → N) (x : M) (hf : ContinuousAt f x)
    (hx : x ∈ c.source) (hfx : f x ∈ t.source)
    (H : E m → E n) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hEq : (fun y => H (c y)) =ᶠ[𝓝 x] (fun y => t (f y))) :
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f x := by
  obtain ⟨A, hA, _, hcsub, hcval, _, _⟩ := hc
  obtain ⟨B, _, hBi, htsub, _, httarget, htinv⟩ := ht
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart ⊤ _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 f x).mpr
  refine ⟨hf, e, he, d, hd, (hcsub hx).1, (htsub hfx).1, ?_⟩
  let F := H ∘ A
  let V := A.source ∩ F ⁻¹' B.target
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F A.source := hH.comp_contDiffOn hA
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage A.open_source B.open_target
  have hxV : (e x).val ∈ V := by
    refine ⟨(hcval x hx).1, ?_⟩
    change H (A (e x).val) ∈ B.target
    rw [← (hcval x hx).2, hEq.eq_of_nhds]
    exact httarget (t.map_source hfx)
  refine ⟨V, hV, hxV, B.symm ∘ F,
    hBi.comp (hF.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  filter_upwards [c.open_source.mem_nhds hx,
    hf.preimage_mem_nhds (t.open_source.mem_nhds hfx), hEq] with y hy hfy hEqy
  change B.symm (H (A (e y).val)) = (d (f y)).val
  rw [← (hcval y hy).2, hEqy, ← htinv (t (f y)) (t.map_source hfy), t.left_inv hfy]

/-- Empty intrinsic boundary supplies a chart into the interior of its model. -/
private theorem mem_uniformInterior {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold m a M)
    (hS : Specs.Geo06.IntrinsicBoundary.intrinsicBoundaryValue S = ∅) (p : M) :
    p ∈ mixedManifoldInteriorValue
      ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' S.smoothStructure.val) := by
  have hp : p ∈ _root_.SmoothManifolds.BoundaryData.manifoldInterior S := by
    rw [← Geo06.IntrinsicBoundary.compl_intrinsicBoundary S]
    change p ∉ Specs.Geo06.IntrinsicBoundary.intrinsicBoundaryValue S
    rw [hS]
    exact notMem_empty p
  obtain ⟨e, he, hpe, hi⟩ := hp
  exact ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hpe, hi⟩

theorem local_section : local_sectionType.{u,v} := by
  intro m n a b M N _ _ S T f hS hT hf hsub p
  obtain ⟨hnm, ⟨e, he, d, hd, c, t, hcoord, _⟩, _⟩ :=
    Geo06.InteriorConstantRank.interior_submersion ⊤ le_top
      S.smoothStructure.property.1 T.smoothStructure.property.1 f hf p
      (mem_uniformInterior S hS p) (mem_uniformInterior T hT (f p)) (hsub p)
  obtain ⟨hc, ht, hp, hcp, hfp, htfp, hmaps, hproj⟩ := hcoord
  let J := insertZeros m n
  let U := t.source ∩ (fun y => J (t y)) ⁻¹' c.target
  have hU : IsOpen U :=
    (J.continuous.comp_continuousOn t.continuousOn).isOpen_inter_preimage
      t.open_source c.open_target
  have hfpU : f p ∈ U := by
    refine ⟨hfp, ?_⟩
    change J (t (f p)) ∈ c.target
    rw [htfp, map_zero, ← hcp]
    exact c.map_source hp
  let s : N → M := fun y => c.symm (J (t y))
  have hsSource (y : N) (hy : y ∈ U) : s y ∈ c.source := c.map_target hy.2
  refine ⟨U, hU, hfpU, s, ?_, ?_, ?_⟩
  · intro y hy
    have htcont : ContinuousAt (fun z : N => J (t z)) y :=
      J.continuous.continuousAt.comp (t.continuousAt hy.1)
    have hscont : ContinuousAt s y :=
      ContinuousAt.comp (f := fun z : N => J (t z)) (x := y)
        (c.symm.continuousAt hy.2) htcont
    apply smoothAt_of_compatible T S hd he ht hc s y hscont hy.1 (hsSource y hy)
      J J.contDiff
    filter_upwards [hU.mem_nhds hy] with z hz
    exact (c.right_inv hz.2).symm
  · intro y hy
    apply t.injOn (hmaps (hsSource y hy)) hy.1
    exact (hproj (J (t y)) hy.2).trans (project_insertZeros hnm (t y))
  · change c.symm (J (t (f p))) = p
    rw [htfp, map_zero, ← hcp, c.left_inv hp]

theorem isOpenMap : isOpenMapType.{u,v} := by
  intro m n a b M N _ _ S T f hS hT hf hsub V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨U, hU, hfp, s, hs, hsec, hbase⟩ := local_section S T f hS hT hf hsub p
  have hpre : s ⁻¹' V ∈ 𝓝 (f p) := (hs (f p) hfp).1.preimage_mem_nhds
    (hbase.symm ▸ hV.mem_nhds hp)
  apply Filter.mem_of_superset (inter_mem (hU.mem_nhds hfp) hpre)
  intro z hz
  exact ⟨s z, hz.2, hsec z hz.1⟩

end Geo06.SubmersionLocalSections
