import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
namespace Geo06.TangentFunctor

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.AtlasData (maximalExtension)
open SmoothManifolds.ModelData SmoothManifolds.MapData
open Specs.Geo06.TangentBundleStructure
  (TangentBundleStructureValue projection_smoothType)
open SmoothManifolds.TangentBundleData (TotalSpace)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TangentFunctor
open Set Filter
open scoped Topology

universe u

def map_conditional : mapType.{u} := @mapValue.{u}

theorem map_covers_conditional : map_coversType.{u} := by
  intro n m a b M N _ _ S T f hf
  rfl

theorem map_id_conditional : map_idType.{u} := by
  intro n a M _ S
  have hf : IsSmoothMap S S id :=
    Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1
  refine ⟨hf, ?_⟩
  funext ⟨p, v⟩
  obtain ⟨hf', hp⟩ := Geo06.TangentDifferential.differential_id_eq S p
  exact congrArg (Sigma.mk p) (LinearMap.congr_fun hp v)

theorem map_comp_conditional : map_compType.{u} := by
  intro n m k a b c M N Q _ _ _ S T R f g hf hg
  have hgf : IsSmoothMap S R (g ∘ f) :=
    Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _
      T.smoothStructure.property.1.1 f g hf hg
  refine ⟨hgf, ?_⟩
  funext ⟨p, v⟩
  obtain ⟨hgf', hp⟩ := Geo06.TangentDifferential.differential_comp_eq S T R f g hf hg p
  exact congrArg (Sigma.mk (g (f p))) (LinearMap.congr_fun hp v)

/-- The displayed bundle charts belong to the maximal atlas by its defining
equality and maximality among smooth covers. -/
private theorem bundleChart_mem {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (B : TangentBundleStructureValue S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) :
    letI := B.topology
    B.chart e he ∈ B.manifold.smoothStructure.val := by
  let _ : TopologicalSpace (TotalSpace S) := B.topology
  let A := B.manifold.smoothStructure.val
  have hA := B.manifold.smoothStructure.property.1
  have hmax : maximalExtension (⊤ : ℕ∞) A = A :=
    B.manifold.smoothStructure.property.2 _
      (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hA)
      (Geo06.SmoothAtlases.subset_maximalExtension hA)
  change B.chart e he ∈ A
  rw [← hmax]
  intro d hd
  change d ∈ B.manifold.smoothStructure.val at hd
  rw [B.maximalAtlas] at hd
  exact Geo06.SmoothAtlases.contDiffCompatible_symm
    (hd (B.chart e he) ⟨e, he, rfl⟩)

theorem map_chart_formula_conditional (projection_smooth : projection_smoothType.{u}) :
    map_chart_formulaType.{u} := by
  intro n m a b M N _ _ S T B D f hf e d he hd z hze hzd U H hU hzU hH hrep
  let _ : TopologicalSpace (TotalSpace S) := B.topology
  change TotalSpace S at z
  let W := B.productCoordinates.linearEquiv.symm ⁻¹' (U ×ˢ univ)
  let G := fun x : Euclidean (n+n) =>
    let uv := B.productCoordinates.linearEquiv.symm x
    D.productCoordinates.linearEquiv (H uv.1, fderiv ℝ H uv.1 uv.2)
  change IsOpen W ∧ ((B.chart e he) z).val ∈ W ∧
    ContDiffOn ℝ (⊤ : ℕ∞) G W ∧
    (fun y => G ((B.chart e he) y).val) =ᶠ[𝓝 z]
      (fun y => ((D.chart d hd) (mapValue S T f hf y)).val)
  refine ⟨(hU.prod isOpen_univ).preimage B.productCoordinates.linearEquiv.symm.continuous,
    ?_, ?_, ?_⟩
  · change B.productCoordinates.linearEquiv.symm ((B.chart e he) z).val ∈ U ×ˢ univ
    rw [B.chart_apply e he z hze, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hzU, mem_univ _⟩
  · have hfst : MapsTo Prod.fst (U ×ˢ (univ : Set (Euclidean n))) U :=
      fun _ hx => hx.1
    have hDH : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ H) U :=
      hH.fderiv_of_isOpen hU (by simp)
    have hLift := (hH.comp contDiffOn_fst hfst).prodMk
      ((hDH.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd)
    exact D.productCoordinates.linearEquiv.contDiff.comp_contDiffOn
      (hLift.comp B.productCoordinates.linearEquiv.symm.contDiff.contDiffOn (fun _ hx => hx))
  · obtain ⟨V, hVrep, hV, hzV⟩ := mem_nhds_iff.mp hrep
    have hnear : ∀ᶠ p in 𝓝 z.1,
        p ∈ V ∧ p ∈ e.source ∧ f p ∈ d.source ∧ (e p).val ∈ U := by
      filter_upwards [hV.mem_nhds hzV, e.open_source.mem_nhds hze,
        (hf z.1).1.preimage_mem_nhds (d.open_source.mem_nhds hzd),
        (continuous_subtype_val.continuousAt.comp (e.continuousAt hze)).preimage_mem_nhds
          (hU.mem_nhds hzU)] with p hpV hpe hpd hpU
      exact ⟨hpV, hpe, hpd, hpU⟩
    have hc : ContinuousAt (fun y : TotalSpace S => y.1) z := (projection_smooth S B z).1
    filter_upwards [hc.eventually hnear] with y hy
    obtain ⟨hyV, hye, hyd, hyU⟩ := hy
    have hyrep : (fun p => H (e p).val) =ᶠ[𝓝 y.1] (fun p => (d (f p)).val) :=
      Filter.mem_of_superset (hV.mem_nhds hyV) hVrep
    have hJ := Geo06.TangentDifferential.differential_jacobian S T f hf y.1
      (differentialValue S T f hf y.1)
      (Geo06.TangentDifferential.differential_spec S T f hf y.1)
      e d he hd hye hyd (B.fiberCoordinates.equiv e he y.1 hye)
      (D.fiberCoordinates.equiv d hd (f y.1) hyd)
      (B.fiberCoordinates.isCoordinates e he y.1 hye)
      (D.fiberCoordinates.isCoordinates d hd (f y.1) hyd) U H hU hyU hH hyrep y.2
    change G ((B.chart e he) y).val = ((D.chart d hd) (mapValue S T f hf y)).val
    rw [D.chart_apply d hd (mapValue S T f hf y) hyd]
    unfold G
    rw [B.chart_apply e he y hye, ContinuousLinearEquiv.symm_apply_apply]
    change D.productCoordinates.linearEquiv
        (H (e y.1).val, fderiv ℝ H (e y.1).val (B.fiberCoordinates.equiv e he y.1 hye y.2)) =
      D.productCoordinates.linearEquiv
        ((d (f y.1)).val, D.fiberCoordinates.equiv d hd (f y.1) hyd
          (differentialValue S T f hf y.1 y.2))
    exact congrArg D.productCoordinates.linearEquiv (Prod.ext (hVrep hyV) hJ.symm)

theorem map_smooth_conditional (projection_smooth : projection_smoothType.{u}) :
    map_smoothType.{u} := by
  intro n m a b M N _ _ S T B D f hf
  let _ : TopologicalSpace (TotalSpace S) := B.topology
  let _ : TopologicalSpace (TotalSpace T) := D.topology
  intro z
  change TotalSpace S at z
  obtain ⟨e, he, hze⟩ := S.smoothStructure.property.1.1 z.1
  obtain ⟨d, hd, hzd⟩ := T.smoothStructure.property.1.1 (f z.1)
  obtain ⟨U, hU, hzU, H, hH, hrep⟩ := (hf z.1).2 e he d hd hze hzd
  let t := B.chart e he
  let r := D.chart d hd
  let Tf : TotalSpace S → TotalSpace T := mapValue S T f hf
  have hzt : z ∈ t.source := by
    rw [B.chart_source e he]
    exact hze
  have hc : ContinuousAt (fun y : TotalSpace S => y.1) z := (projection_smooth S B z).1
  have hr : Tf ⁻¹' r.source ∈ 𝓝 z := by
    change Tf ⁻¹' (D.chart d hd).source ∈ 𝓝 z
    rw [D.chart_source d hd]
    exact ((hf z.1).1.comp hc).preimage_mem_nhds (d.open_source.mem_nhds hzd)
  obtain ⟨hW, hzW, hG, heq⟩ :=
    map_chart_formula_conditional projection_smooth S T B D f hf e d he hd z hze hzd
      U H hU hzU hH hrep
  have hcoord : ContinuousAt (fun y : TotalSpace S => (r (Tf y)).val) z := by
    have ht : ContinuousAt (fun y : TotalSpace S => (t y).val) z :=
      continuous_subtype_val.continuousAt.comp (f := fun y => t y) (t.continuousAt hzt)
    have h := (hG.continuousOn.continuousAt (hW.mem_nhds hzW)).comp
      (f := fun y : TotalSpace S => (t y).val) ht
    exact h.congr heq
  have hmodel : ContinuousAt (r ∘ Tf) z :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcoord
  have hcont : ContinuousAt Tf z :=
    (r.continuousAt_iff_continuousAt_comp_left hr).mpr hmodel
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _
    B.manifold.smoothStructure.property.1 D.manifold.smoothStructure.property.1 Tf z).mpr
  have hzr : z ∈ Tf ⁻¹' r.source := mem_of_mem_nhds hr
  exact ⟨hcont, t, bundleChart_mem S B e he, r, bundleChart_mem T D d hd,
    hzt, hzr, _, hW, hzW, _, hG, heq⟩

end Geo06.TangentFunctor

universe v8_closure_2ca1d420aed880d3_u0
def _root_.«Geo06».«TangentFunctor».«map» : _root_.«Specs».«Geo06».«TangentFunctor».«mapType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_conditional».{v8_closure_2ca1d420aed880d3_u0}
theorem _root_.«Geo06».«TangentFunctor».«map_chart_formula» : _root_.«Specs».«Geo06».«TangentFunctor».«map_chart_formulaType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_chart_formula_conditional».{v8_closure_2ca1d420aed880d3_u0} (@_root_.«Geo06».«TangentBundleStructure».«projection_smooth».{v8_closure_2ca1d420aed880d3_u0})
theorem _root_.«Geo06».«TangentFunctor».«map_comp» : _root_.«Specs».«Geo06».«TangentFunctor».«map_compType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_comp_conditional».{v8_closure_2ca1d420aed880d3_u0}
theorem _root_.«Geo06».«TangentFunctor».«map_covers» : _root_.«Specs».«Geo06».«TangentFunctor».«map_coversType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_covers_conditional».{v8_closure_2ca1d420aed880d3_u0}
theorem _root_.«Geo06».«TangentFunctor».«map_id» : _root_.«Specs».«Geo06».«TangentFunctor».«map_idType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_id_conditional».{v8_closure_2ca1d420aed880d3_u0}
theorem _root_.«Geo06».«TangentFunctor».«map_smooth» : _root_.«Specs».«Geo06».«TangentFunctor».«map_smoothType».{v8_closure_2ca1d420aed880d3_u0} :=
  @_root_.«Geo06».«TangentFunctor».«map_smooth_conditional».{v8_closure_2ca1d420aed880d3_u0} (@_root_.«Geo06».«TangentBundleStructure».«projection_smooth».{v8_closure_2ca1d420aed880d3_u0})
