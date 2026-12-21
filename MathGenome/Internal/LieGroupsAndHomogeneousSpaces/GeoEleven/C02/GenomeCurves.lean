import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.GenomeCurves
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.MaximalIntegralCurves
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.IntegralCurveData SmoothManifolds.MaximalFlowData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.GenomeCurves

namespace GeoEleven.GenomeCurves

open private fixedCharts from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "RI" => 𝓘(ℝ, ℝ)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem transportedChart_mem (hS : Matches a S) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) : chart a c ∈ S.smoothStructure.val :=
  hS.symm ▸ ⟨c, hc, rfl⟩

theorem curveSmoothOn : curveSmoothOnType := by
  intro E M _ _ _ _ _ n a S hS U hU γ
  refine ⟨fun h => ⟨h.continuousOn, ?_⟩, ?_⟩
  · intro t ht e he hp
    obtain ⟨c, hc, rfl⟩ := hS ▸ he
    have hγ := (h t ht).contMDiffAt (hU.mem_nhds ht)
    have hchart : ContDiffAt ℝ ∞ (c ∘ γ) t :=
      ((contMDiffAt_of_mem_maximalAtlas hc hp).comp t hγ).contDiffAt
    exact a.toContinuousLinearMap.contDiff.contDiffAt.comp t hchart
  · rintro ⟨hcont, h⟩ t ht
    let c := chartAt E (γ t)
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (γ t)
    have hp : γ t ∈ c.source := mem_chart_source E (γ t)
    have hs := h t ht (chart a c) (transportedChart_mem hS hc) hp
    change ContDiffAt ℝ ∞ (fun s => a (c (γ s))) t at hs
    have hcg : ContDiffAt ℝ ∞ (c ∘ γ) t := by
      simpa [Function.comp_def] using a.symm.toContinuousLinearMap.contDiff.contDiffAt.comp t hs
    have hi := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)
    have hcomp := hi.comp t hcg.contMDiffAt
    apply ContMDiffAt.contMDiffWithinAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hcont.continuousAt (hU.mem_nhds ht)).preimage_mem_nhds
      (c.open_source.mem_nhds hp)] with s hs
    exact (c.left_inv hs).symm

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem velocityInChart {γ : ℝ → M} {t : ℝ}
    {v : TangentSpace 𝓘(ℝ, E) (γ t)}
    (hγ : HasMFDerivAt RI 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : γ t ∈ c.source) :
    HasDerivAt (c ∘ γ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v) t := by
  have hchart := (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply HasMFDerivAt.hasFDerivAt
  apply (hchart.hasMFDerivAt.comp t hγ).congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) ((1 : ℝ) • v) =
    (1 : ℝ) • (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v)
  simp only [one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem velocity : velocityType := by
  intro E M _ _ _ _ _ n a S B L hS hL U hU γ t ht v
  have hcharts := fixedCharts B L hS hL
  refine ⟨fun h => ⟨(h.hasMFDerivAt (hU.mem_nhds ht)).continuousAt, ?_⟩, ?_⟩
  · intro e he hp
    obtain ⟨c, hc, rfl⟩ := hS ▸ he
    rw [hcharts c hc he (γ t) hp v]
    exact a.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (velocityInChart (h.hasMFDerivAt (hU.mem_nhds ht)) hc hp)
  · rintro ⟨hcont, h⟩
    let c := chartAt E (γ t)
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (γ t)
    have hp : γ t ∈ c.source := mem_chart_source E (γ t)
    have he := transportedChart_mem hS hc
    have hd := h (chart a c) he hp
    rw [hcharts c hc he (γ t) hp v] at hd
    have hd' : HasDerivAt (c ∘ γ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v) t := by
      change HasDerivAt (fun s => a (c (γ s))) (a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v)) t at hd
      have hback := a.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
      change HasDerivAt (fun s => a.symm (a (c (γ s))))
        (a.symm (a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v))) t at hback
      simpa only [a.symm_apply_apply, Function.comp_def] using hback
    have hmd := hd'.hasFDerivAt.hasMFDerivAt
    have hdiff := mdifferentiable_chart (I := 𝓘(ℝ, E)) (γ t)
    have hi := (hdiff.mdifferentiableAt_symm (c.map_source hp)).hasMFDerivAt
    have hcomp := hi.comp t hmd
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply HasMFDerivAt.congr_of_eventuallyEq_abuse
      (f := c.symm ∘ c ∘ γ)
    · apply hcomp.congr_mfderiv
      apply ContinuousLinearMap.ext_ring
      have hInv := congrArg (fun D : TangentSpace 𝓘(ℝ, E) (γ t) →L[ℝ] TangentSpace 𝓘(ℝ, E) (γ t) => D v)
        (hdiff.symm_comp_deriv hp)
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (γ t))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v) = v at hInv
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (γ t))
        (show E from (1 : ℝ) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) v) = (1 : ℝ) • v
      simpa only [one_smul] using hInv
    · filter_upwards [hcont.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs
      exact (c.left_inv hs).symm

theorem integralCurveOn : integralCurveOnType := by
  intro E M _ _ _ _ _ n a S B L hS hL X Y hXY U hU γ
  have hv (t) (ht : t ∈ U) := velocity B L hS hL U hU γ t ht (X (γ t))
  refine ⟨fun h => ?_, fun h t ht => (hv t ht).mpr ⟨h.1.continuousAt (hU.mem_nhds ht), ?_⟩⟩
  · have hc : ContinuousOn γ U := fun t ht => ((hv t ht).mp (h t ht)).1.continuousWithinAt
    refine ⟨hc, fun t ht e he hp => ⟨?_, ?_⟩⟩
    · obtain ⟨V, G, hV, htV, hG, hcoeff⟩ :=
        SmoothManifolds.IntegralCurves.coefficient_extension Y e he (γ t) hp
      let x : ℝ → Euclidean n := fun s => (e (γ s)).val
      let J := U ∩ γ ⁻¹' e.source ∩ x ⁻¹' V
      have hJ₀ : IsOpen (U ∩ γ ⁻¹' e.source) :=
        hc.isOpen_inter_preimage hU e.open_source
      have hx : ContinuousOn x (U ∩ γ ⁻¹' e.source) :=
        continuous_subtype_val.comp_continuousOn
          (e.continuousOn.comp (hc.mono inter_subset_left) inter_subset_right)
      have hJ : IsOpen J := hx.isOpen_inter_preimage hJ₀ hV
      have htJ : t ∈ J := ⟨⟨ht, hp⟩, htV⟩
      apply (SmoothManifolds.IntegralCurves.smooth_of_autonomous hJ hG
        (hx.mono inter_subset_left) (fun _ hs => hs.2) ?_).contDiffAt (hJ.mem_nhds htJ)
      intro s hs
      have hd := ((hv s hs.1.1).mp (h s hs.1.1)).2 e he hs.1.2
      have hGval := (hcoeff (x s) hs.2).2
      change G (x s) = _ at hGval
      have hpt : e.symm (SmoothManifolds.IntegralCurves.modelPoint (x s)) = γ s :=
        e.left_inv hs.1.2
      rw [hpt, SmoothManifolds.TangentBundle.chartFiber_eq S B e he ⟨γ s, Y.val (γ s)⟩ hs.1.2,
        hXY] at hGval
      exact hd.congr_deriv hGval.symm
    · rw [hXY]
      exact ((hv t ht).mp (h t ht)).2 e he hp
  · intro e he hp
    rw [← hXY]
    exact (h.2 t ht e he hp).2

theorem maximalThrough : maximalThroughType := by
  intro E M _ _ _ _ _ n a S B L hS hL X Y hXY p U γ
  have hc (V : D13Unified.OpenTimeInterval) (η : ℝ → M) :=
    integralCurveOn L hS hL X Y hXY V.carrier V.isOpen η
  change _ ↔ (0 ∈ U.carrier ∧ γ 0 = p ∧ IsIntegralCurveOn Y U.carrier γ ∧ _)
  constructor
  · rintro ⟨h0, hp, hγ, hmax⟩
    exact ⟨h0, hp, (hc U γ).mp hγ,
      fun V η hV hη hsol => hmax V η hV hη ((hc V η).mpr hsol)⟩
  · rintro ⟨h0, hp, hγ, hmax⟩
    exact ⟨h0, hp, (hc U γ).mpr hγ,
      fun V η hV hη hsol => hmax V η hV hη ((hc V η).mp hsol)⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem chartSmoothAt {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ c.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Euclidean n) ∞ (fun q => a (c q)) p :=
  a.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas hc hp)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem chartInverseSmoothAt {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {z : Euclidean n}
    (hz : a.symm z ∈ c.target) :
    ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, E) ∞ (fun w => c.symm (a.symm w)) z :=
  (contMDiffAt_symm_of_mem_maximalAtlas hc hz).comp z
    a.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt

theorem flowSmoothOn : flowSmoothOnType := by
  intro E M _ _ _ _ _ n a S hS F W hW
  let f := flow F
  have forward : ContMDiffOn (RI |>.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f W →
      ∀ z ∈ W, FlowSmoothAt S F z := by
    intro hf z hz
    refine ⟨(hf z hz).continuousWithinAt.continuousAt (hW.mem_nhds hz), ?_⟩
    intro e he d hd hze hzd
    obtain ⟨c, hc, rfl⟩ := hS ▸ he
    obtain ⟨b, hb, rfl⟩ := hS ▸ hd
    let A : Set (ℝ × Euclidean n) := (fun w => a.symm w.2) ⁻¹' c.target
    let j : ℝ × Euclidean n → ℝ × M := Prod.map id (fun w => c.symm (a.symm w))
    let k : ℝ × M → ℝ × Euclidean n := Prod.map id (fun q => a (c q))
    have hA : IsOpen A := c.open_target.preimage (a.symm.continuous.comp continuous_snd)
    have hj (w : ℝ × Euclidean n) (hw : w ∈ A) :
        ContMDiffAt (RI |>.prod 𝓘(ℝ, Euclidean n)) (RI |>.prod 𝓘(ℝ, E)) ∞ j w :=
      contMDiffAt_id.prodMap' (chartInverseSmoothAt hc hw)
    have hkz : k z ∈ A := by
      change a.symm (a (c z.2)) ∈ c.target
      simpa using c.map_source hze
    have hjk {q : ℝ × M} (hq : q.2 ∈ c.source) : j (k q) = q := by
      exact Prod.ext rfl (by change c.symm (a.symm (a (c q.2))) = q.2; simp [c.left_inv hq])
    let W' := W ∩ f ⁻¹' b.source
    have hW' : IsOpen W' := hf.continuousOn.isOpen_inter_preimage hW b.open_source
    let U := A ∩ j ⁻¹' W'
    have hjcont : ContinuousOn j A := fun w hw =>
      (hj w hw).continuousAt.continuousWithinAt
    have hU : IsOpen U := hjcont.isOpen_inter_preimage hA hW'
    have hzU : k z ∈ U := ⟨hkz, by change j (k z) ∈ W'; rw [hjk hze]; exact ⟨hz, hzd⟩⟩
    let G : ℝ × Euclidean n → Euclidean n := fun w => a (b (f (j w)))
    refine ⟨U, hU, hzU, G, hU.contDiffOn_iff.mpr ?_, ?_⟩
    · intro w hw
      have hfw := (hf (j w) hw.2.1).contMDiffAt (hW.mem_nhds hw.2.1)
      have hGw := (chartSmoothAt (a := a) hb hw.2.2).comp w (hfw.comp w (hj w hw.1))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hGw
      exact hGw.contDiffAt
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hze)] with q hq
      change G (k q) = a (b (f q))
      simp only [G, hjk hq]
  refine ⟨forward, ?_⟩
  intro h z hz
  obtain ⟨hf, h⟩ := h z hz
  let c := chartAt E z.2
  let b := chartAt E (f z)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) z.2
  have hb := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (f z)
  have hzc : z.2 ∈ c.source := mem_chart_source E z.2
  have hzb : f z ∈ b.source := mem_chart_source E (f z)
  obtain ⟨U, hU, hzU, G, hG, heq⟩ := h (chart a c) (transportedChart_mem hS hc)
    (chart a b) (transportedChart_mem hS hb) hzc hzb
  let k : ℝ × M → ℝ × Euclidean n := Prod.map id (fun q => a (c q))
  change k z ∈ U at hzU
  change (fun q => G (k q)) =ᶠ[𝓝 z] (fun q => a (b (f q))) at heq
  have hk : ContMDiffAt (RI |>.prod 𝓘(ℝ, E)) (RI |>.prod 𝓘(ℝ, Euclidean n)) ∞ k z :=
    contMDiffAt_id.prodMap' (chartSmoothAt hc hzc)
  have hG' : ContMDiffAt (RI |>.prod 𝓘(ℝ, Euclidean n)) 𝓘(ℝ, Euclidean n) ∞ G (k z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hG.contDiffAt (hU.mem_nhds hzU)).contMDiffAt
  have hzG : a.symm (G (k z)) ∈ b.target := by
    rw [heq.eq_of_nhds]
    simpa using b.map_source hzb
  have hcomp := (chartInverseSmoothAt hb hzG).comp z (hG'.comp z hk)
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [heq, hf.preimage_mem_nhds (b.open_source.mem_nhds hzb)] with q hq hqb
  change f q = b.symm (a.symm (G (k q)))
  rw [hq, a.symm_apply_apply, b.left_inv hqb]

end

end GeoEleven.GenomeCurves
