import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Reflection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalSpaceFormDevelopment

set_option autoImplicit false

noncomputable section

namespace Geo0702

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData
open Specs.Geo0702.Holonomy.Reflection

universe u

abbrev geodesicReflection := @geodesicReflectionValue
abbrev HasReflectionCenter := @HasReflectionCenterValue
abbrev IsLocalIsometricReflection := @IsLocalIsometricReflectionValue
abbrev HasLocalIsometricReflection := @HasLocalIsometricReflectionValue
abbrev IsGlobalIsometricReflection := @IsGlobalIsometricReflectionValue
abbrev IsGlobalInvolutiveReflection := @IsGlobalInvolutiveReflectionValue
abbrev HasParallelCurvature := @HasParallelCurvatureValue

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : RiemannianMetric S} {F : CurveFamily (Phase S)} {p : M}
  {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {r : ℝ} {c : ModelChart n .euclidean M}

private def modelNeg (x : ModelSpace n .euclidean) : ModelSpace n .euclidean :=
  ⟨-x.val, by simp [modelSet]⟩

private theorem modelNeg_mem {x : ModelSpace n .euclidean}
    (hc : IsNormalChart g F p E r c) (hx : x ∈ c.target) :
    modelNeg x ∈ c.target := by
  rw [hc.2.2.2.2.1] at hx ⊢
  change tangentNorm g p (E.symm x.val) < r at hx
  change tangentNorm g p (E.symm (-x.val)) < r
  rwa [map_neg, P202.Geometry.SmoothMetrics.tangentNorm_neg]

private theorem reflection_chart_symm (hc : IsNormalChart g F p E r c)
    {x : ModelSpace n .euclidean} (hx : x ∈ c.target) :
    geodesicReflection F p E c (c.symm x) = c.symm (modelNeg x) := by
  have hneg := modelNeg_mem hc hx
  rw [hc.2.2.2.2.1] at hneg
  have h := (hc.2.2.2.2.2 (modelNeg x) hneg).2
  change fiberExponential F p (E.symm (-x.val)) = c.symm (modelNeg x) at h
  change fiberExponential F p (-(E.symm (c (c.symm x)).val)) = _
  rw [c.right_inv hx]
  simpa only [map_neg] using h

theorem geodesicReflection_exponential : GeodesicReflectionExponential.{u} := by
  intro n M _ S g F p E r c hc v hv
  let x : ModelSpace n .euclidean := ⟨E v, by simp [modelSet]⟩
  have hxnorm : tangentNorm g p (E.symm x.val) < r := by
    simpa only [x, LinearEquiv.symm_apply_apply] using hv
  have hx : x ∈ c.target := by
    rw [hc.2.2.2.2.1]
    exact hxnorm
  have hneg : tangentNorm g p (E.symm (modelNeg x).val) < r := by
    have h := modelNeg_mem hc hx
    rwa [hc.2.2.2.2.1] at h
  have hneg' := (hc.2.2.2.2.2 (modelNeg x) hneg).1
  have hargs : E.symm (modelNeg x).val = -v := by
    change E.symm (-(E v)) = -v
    rw [map_neg, LinearEquiv.symm_apply_apply]
  rw [hargs] at hneg'
  have hexp : fiberExponential F p v = c.symm x := by
    simpa only [x, LinearEquiv.symm_apply_apply] using (hc.2.2.2.2.2 x hxnorm).2
  refine ⟨hneg', ?_⟩
  rw [hexp]
  change fiberExponential F p (-(E.symm (c (c.symm x)).val)) = fiberExponential F p (-v)
  rw [c.right_inv hx]
  simp only [x, LinearEquiv.symm_apply_apply]

private theorem chartCoordinates_cast_symm
    (hc : c ∈ S.smoothStructure.val) {x y : M} (h : x = y)
    (hx : x ∈ c.source) (hy : y ∈ c.source) (v : TangentSpace S y) :
    (tangentStructure S).fiberCoordinates.equiv c hc x hx ((castTangent S h).symm v) =
      (tangentStructure S).fiberCoordinates.equiv c hc y hy v := by
  subst y
  rfl

theorem geodesicReflection_onNormalBall : GeodesicReflectionOnNormalBall.{u} := by
  intro n M _ S g F p E r c hc
  let s := geodesicReflection F p E c
  have hcAtlas := hc.2.1
  have hp := hc.2.2.1
  have htarget {q : M} (hq : q ∈ c.source) : modelNeg (c q) ∈ c.target :=
    modelNeg_mem hc (c.map_source hq)
  have hsymm {q : M} (hq : q ∈ c.source) : s q = c.symm (modelNeg (c q)) :=
    (congrArg s (c.left_inv hq).symm).trans (reflection_chart_symm hc (c.map_source hq))
  have hmaps : MapsTo s c.source c.source := by
    intro q hq
    rw [hsymm hq]
    exact c.map_target (htarget hq)
  have hcoord {q : M} (hq : q ∈ c.source) : c (s q) = modelNeg (c q) := by
    rw [hsymm hq, c.right_inv (htarget hq)]
  have hinv : EqOn (s ∘ s) id c.source := by
    intro q hq
    apply c.injOn (hmaps (hmaps hq)) hq
    rw [hcoord (hmaps hq), hcoord hq]
    apply Subtype.ext
    exact neg_neg _
  have hmodel : Continuous (modelNeg (n := n)) := by
    exact (continuous_subtype_val.neg).subtype_mk _
  let H : Euclidean n → Euclidean n := fun x => -x
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H univ := contDiff_id.neg.contDiffOn
  have hrep {q : M} (hq : q ∈ c.source) :
      (fun z => H (c z).val) =ᶠ[𝓝 q] (fun z => (c (s z)).val) := by
    filter_upwards [c.open_source.mem_nhds hq] with z hz
    exact (congrArg Subtype.val (hcoord hz)).symm
  have hsmooth : ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val s c.source := by
    intro q hq
    have hinner : ContinuousAt (fun z : M => modelNeg (c z)) q :=
      ContinuousAt.comp (f := fun z : M => c z) hmodel.continuousAt (c.continuousAt hq)
    have hcont : ContinuousAt (fun z : M => c.symm (modelNeg (c z))) q :=
      ContinuousAt.comp (f := fun z : M => modelNeg (c z))
        (c.continuousAt_symm (htarget hq)) hinner
    have heq : (fun z => c.symm (modelNeg (c z))) =ᶠ[𝓝 q] s :=
      Filter.mem_of_superset (c.open_source.mem_nhds hq) (fun _ hz => (hsymm hz).symm)
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1 s q).mpr
    exact ⟨hcont.congr heq, c, hcAtlas, c, hcAtlas, hq, hmaps hq,
      univ, isOpen_univ, mem_univ _, H, hH, hrep hq⟩
  refine ⟨hmaps, hinv, hsmooth, ?_⟩
  have hfixed : s p = p := by
    apply c.injOn (hmaps hp) hp
    rw [hcoord hp]
    apply Subtype.ext
    change -(c p).val = (c p).val
    rw [hc.2.2.2.1, neg_zero]
  refine ⟨hfixed, ?_⟩
  obtain ⟨L, hL, _⟩ :=
    SmoothManifolds.BracketFromFlow.differentialAt_exists S S s p (hsmooth p hp)
  have hcalc := P202.Geometry.LocalSpaceFormDevelopment.local_differential_coordinates
    s p L hL c c hcAtlas hcAtlas hp (hmaps hp) univ H isOpen_univ (mem_univ _) hH (hrep hp)
  have hderiv : fderiv ℝ H (c p).val = -(ContinuousLinearMap.id ℝ (Euclidean n)) :=
    (hasFDerivAt_id (c p).val).neg.fderiv
  have hL' : L = (castTangent S hfixed).symm.toLinearMap.comp
      (LinearMap.lsmul ℝ (TangentSpace S p) (-1)) := by
    ext v : 1
    apply ((tangentStructure S).fiberCoordinates.equiv c hcAtlas (s p) (hmaps hp)).injective
    rw [hcalc v, hderiv]
    change -((tangentStructure S).fiberCoordinates.equiv c hcAtlas p hp v) =
      (tangentStructure S).fiberCoordinates.equiv c hcAtlas (s p) (hmaps hp)
        ((castTangent S hfixed).symm ((-1 : ℝ) • v))
    rw [chartCoordinates_cast_symm hcAtlas hfixed (hmaps hp) hp, map_smul, neg_one_smul]
  exact hL' ▸ hL

end Geo0702
