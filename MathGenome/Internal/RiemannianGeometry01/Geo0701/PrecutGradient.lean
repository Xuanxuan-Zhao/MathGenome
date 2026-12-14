import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutPolarDomain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConstantCurvaturePolar

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PrecutInverse
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0701.PrecutGradient

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MapData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.ExponentialJacobiData P202.CompleteExponentialData
  P202.ConvexNormalData
open P202.Geometry
open Specs.Geo0701.LocalScalar (differentialValue gradientValue)
open Specs.Geo0701.LocalScalarCalculus (SmoothAt)
open Filter Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem dependent_gradient_congr (g : RiemannianMetric S) (f : M → ℝ)
    {x y : M} (h : x = y) : HEq (gradientValue g f x) (gradientValue g f y) := by
  subst y
  rfl

private theorem distance_smooth_on_branch (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M)
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (hinv : Specs.Geo0701.EndpointInverse.IsEndpointInverse S F h)
    {W : Set M} (hW : IsOpen W) (hT : ∀ z ∈ W, (p, z) ∈ h.target)
    (hN : ∀ z ∈ W,
      0 < tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2)
    (hmin : ∀ z ∈ W,
      tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2 = lengthDistance g p z)
    (q : M) (hq : q ∈ W) : SmoothAt (S := S) (lengthDistance g p) q := by
  let e := (selectedChart S p).val
  have he := (selectedChart S p).property.1
  have hep := (selectedChart S p).property.2
  let E := selectedCoordinates S p
  let L := ConvexNormalNeighborhoods.fiberLog h p E e he hep
  have hlog (z : M) (hz : z ∈ W) :
      h.symm (p, z) = (⟨p, E.symm (L z)⟩ : Phase S) :=
    ConvexNormalNeighborhoods.fiberLog_reconstruct F h hinv.2.1 p E e he hep z (hT z hz)
  let d := (selectedChart S q).val
  have hd := (selectedChart S q).property.1
  have hdq := (selectedChart S q).property.2
  obtain ⟨U, hU, hqU, K, hK, hgerm⟩ :=
    (ConvexNormalNeighborhoods.fiberLog_smooth F h hinv.2.1 hinv.2.2.2.1
      p E e he hep q (hT q hq)).2 d hd hdq
  let N : Euclidean n → ℝ := fun z => tangentNorm g p (E.symm z)
  have hNcont : Continuous N := (CutCriterion.fiber_norm_compact_coordinates g p E).1
  have hlogNorm (z : M) (hz : z ∈ W) :
      tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2 = N (L z) :=
    congrArg (fun w : Phase S => tangentNorm g w.1 w.2) (hlog z hz)
  have hpos (z : M) (hz : z ∈ W) : 0 < N (L z) :=
    (hlogNorm z hz) ▸ hN z hz
  have hnorm (z : M) (hz : z ∈ W) : N (L z) = lengthDistance g p z :=
    (hlogNorm z hz).symm.trans (hmin z hz)
  let A := N ⁻¹' Ioi 0
  have hA : IsOpen A := isOpen_Ioi.preimage hNcont
  have hNA : ContDiffOn ℝ (⊤ : ℕ∞) N A :=
    fun z hz => (CutPolarDomain.norm_contDiffAt g p E z hz).contDiffWithinAt
  have hqA : (d q).val ∈ K ⁻¹' A := by
    change 0 < N (K (d q).val)
    have hKq : K (d q).val = L q := hgerm.eq_of_nhds
    rw [hKq]
    exact hpos q hq
  apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1 hd hdq
  refine ⟨U ∩ K ⁻¹' A, hK.continuousOn.isOpen_inter_preimage hU hA,
    ⟨hqU, hqA⟩, N ∘ K,
    hNA.comp (hK.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  filter_upwards [hW.mem_nhds hq, hgerm] with z hz heq
  exact (congrArg N heq).trans (hnorm z hz)

private theorem distance_differential_on_branch (g : RiemannianMetric S)
    (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (w z : TangentSpace S p)
    (hw : (⟨p, w⟩ : Phase S) ∈ exponentialDomain F)
    (hpos : 0 < tangentNorm g p w)
    (hsm : SmoothAt (S := S) (lengthDistance g p) (fiberExponential F p w))
    (heq : (fun s : ℝ => lengthDistance g p (fiberExponential F p (w + s • z))) =ᶠ[𝓝 0]
      (fun s : ℝ => tangentNorm g p (w + s • z))) :
    differentialValue S (lengthDistance g p) (fiberExponential F p w)
      (fiberDifferential S F p w z) =
        (tangentNorm g p w)⁻¹ * pairing g p w z := by
  let E := selectedCoordinates S p
  let c : ℝ → M := fun s => fiberExponential F p (w + s • z)
  have h0 : fiberExponential F p w = c 0 := by simp only [c, zero_smul, add_zero]
  have hd := hasDerivWithinAt_univ.mp
    (LocalScalarCalculus.curve_first_derivative (lengthDistance g p) c univ 0
      (h0 ▸ hsm) _ (ExponentialJacobi.fiber_ray_velocity C F hF p w z hw))
  change HasDerivAt (lengthDistance g p ∘ c)
    (scalarDerivative S (lengthDistance g p) (c 0)
      (castTangent S h0 (fiberDifferential S F p w z))) 0 at hd
  rw [CutPolarDomain.scalarDerivative_cast] at hd
  have hline : HasDerivAt (fun s : ℝ => E w + s • E z) (E z) 0 := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (E z)).const_add (E w))
  have hposE : 0 < tangentNorm g p (E.symm (E w)) := by
    simpa only [E.symm_apply_apply] using hpos
  have hN := ((CutPolarDomain.norm_contDiffAt g p E (E w) hposE).differentiableAt
    (by simp)).hasFDerivAt
  have hDN := hN.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [CutPolarDomain.norm_fderiv g p E (E w) (E z) hposE] at hDN
  have hnorm : HasDerivAt (fun s : ℝ => tangentNorm g p (w + s • z))
      ((tangentNorm g p w)⁻¹ * pairing g p w z) 0 := by
    simpa only [Function.comp_def, map_add, map_smul, E.symm_apply_apply] using hDN
  exact hd.unique (hnorm.congr_of_eventuallyEq heq)

theorem precut_gradient_conditional
    (precutInverse : Specs.Geo0701.PrecutInverse.precutInverseType.{u}) :
    Specs.Geo0701.PrecutGradient.precutGradientType.{u} := by
  intro n M _ _ S g C hC F hF p v t ht hcut
  dsimp only
  obtain ⟨h, W₀, hw₀, hinv, hW₀, hx₀, hT₀, hmin₀⟩ :=
    precutInverse g C hC F hF p v ht hcut
  let x := (F.curve ⟨p, v.val⟩ t).1
  have hdom := hinv.1 hw₀
  have htime := ConstantCurvaturePolar.time_mem_of_domain C F hF p v.val t ht.ne' hdom
  have hx := (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t htime).2
  have happly (w : TangentSpace S p) (hw : (⟨p, w⟩ : Phase S) ∈ h.source) :
      h ⟨p, w⟩ = (p, fiberExponential F p w) := hinv.2.1 hw
  have hback (w : TangentSpace S p) (hw : (⟨p, w⟩ : Phase S) ∈ h.source) :
      h.symm (p, fiberExponential F p w) = (⟨p, w⟩ : Phase S) := by
    rw [← happly w hw, h.left_inv hw]
  let N : Phase S → ℝ := fun w => tangentNorm g w.1 w.2
  let j : M → M × M := fun z => (p, z)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hlog : ContinuousOn (fun z => N (h.symm (j z))) W₀ :=
    (ConvexNormalNeighborhoods.phaseNorm_continuous g).continuousOn.comp
      (h.symm.continuousOn.comp hj.continuousOn hT₀) (mapsTo_univ _ _)
  let W := W₀ ∩ (fun z => N (h.symm (j z))) ⁻¹' Ioi 0
  have hW : IsOpen W := hlog.isOpen_inter_preimage hW₀ isOpen_Ioi
  have hNorm : tangentNorm g p (t • v.val) = t := by
    rw [SmoothMetrics.tangentNorm_smul, v.property, mul_one, abs_of_pos ht]
  have hxW : x ∈ W := by
    refine ⟨hx₀, ?_⟩
    change 0 < N (h.symm (p, x))
    change fiberExponential F p (t • v.val) = x at hx
    rw [← hx, hback _ hw₀]
    change 0 < tangentNorm g p (t • v.val)
    rwa [hNorm]
  have hT (z : M) (hz : z ∈ W) : (p, z) ∈ h.target := hT₀ z hz.1
  have hsm (z : M) (hz : z ∈ W) : SmoothAt (S := S) (lengthDistance g p) z :=
    distance_smooth_on_branch g F p h hinv hW hT (fun _ hz => hz.2)
      (fun y hy => hmin₀ y hy.1) z hz
  have hnorm (w : TangentSpace S p) (hw : (⟨p, w⟩ : Phase S) ∈ h.source)
      (hq : fiberExponential F p w ∈ W) :
      0 < tangentNorm g p w ∧ lengthDistance g p (fiberExponential F p w) = tangentNorm g p w := by
    have hpos : 0 < N (h.symm (p, fiberExponential F p w)) := hq.2
    have hm := hmin₀ _ hq.1
    rw [hback w hw] at hpos hm
    exact ⟨hpos, hm.symm⟩
  have hgrad (w : TangentSpace S p) (hw : (⟨p, w⟩ : Phase S) ∈ h.source)
      (hq : fiberExponential F p w ∈ W) :
      gradientValue g (lengthDistance g p) (fiberExponential F p w) =
        fiberDifferential S F p w ((tangentNorm g p w)⁻¹ • w) := by
    let q := fiberExponential F p w
    have hs := hsm q hq
    have hpos := (hnorm w hw hq).1
    have hwd := hinv.1 hw
    have hbij : Function.Bijective (fiberDifferential S F p w) := hinv.2.2.2.2.1 _ hw
    apply LeviCivita.pairing_ext g q
    intro Z
    obtain ⟨z, hz⟩ := hbij.2 (Z.val q)
    rw [← hz, (LocalScalarCalculus.scalar_identities g C (lengthDistance g p) q hs).1]
    let E := selectedCoordinates S p
    let a : ℝ → Phase S := fun s => ⟨p, w + s • z⟩
    have ha : ContinuousAt a 0 := by
      have hb : Continuous (fun s : ℝ => E w + s • E z) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hc := (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).comp hb
      simpa only [Function.comp_def, map_add, map_smul, E.symm_apply_apply] using hc.continuousAt
    have ha0 : a 0 = (⟨p, w⟩ : Phase S) := by simp only [a, zero_smul, add_zero]
    have hsource : ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ h.source :=
      ha.preimage_mem_nhds (h.open_source.mem_nhds (ha0.symm ▸ hw))
    have haexp : ContinuousAt (fun s => exponential F (a s)) 0 :=
      (ExponentialNormalCoordinates.exponential_smooth C F hF _ (ha0.symm ▸ hwd)).1.comp ha
    have hq0 : exponential F (a 0) = q := by rw [ha0]; rfl
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), exponential F (a s) ∈ W :=
      haexp.preimage_mem_nhds (hW.mem_nhds (hq0.symm ▸ hq))
    have heq : (fun s : ℝ => lengthDistance g p (fiberExponential F p (w + s • z))) =ᶠ[𝓝 0]
        (fun s : ℝ => tangentNorm g p (w + s • z)) := by
      filter_upwards [hsource, hnear] with s hs' hn
      exact (hnorm (w + s • z) hs' hn).2
    rw [distance_differential_on_branch g C F hF p w z hwd hpos hs heq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [CutPolarDomain.canonical_gauss g C hC F hF p w z hwd]
  refine ⟨h, W, hw₀, hinv, hW, hxW, hT, hsm,
    fun w hw hq => ⟨(hnorm w hw hq).1, (hnorm w hw hq).2, hgrad w hw hq⟩, ?_⟩
  have hr := hgrad (t • v.val) hw₀ (hx.symm ▸ hxW)
  rw [hNorm, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hr
  have heq := PolarVolumeDensity.radial_differential C F hF p v.val t htime
  have hcast : HEq (gradientValue g (lengthDistance g p) x)
      (gradientValue g (lengthDistance g p) (fiberExponential F p (t • v.val))) := by
    exact dependent_gradient_congr g (lengthDistance g p) hx.symm
  exact eq_of_heq (hcast.trans ((heq_of_eq hr).trans heq))

end Geo0701.PrecutGradient

universe v8_closure_e4d1e67e1eb3abc5_u0
theorem _root_.«Geo0701».«PrecutGradient».«precut_gradient» : _root_.«Specs».«Geo0701».«PrecutGradient».«precutGradientType».{v8_closure_e4d1e67e1eb3abc5_u0} :=
  @_root_.«Geo0701».«PrecutGradient».«precut_gradient_conditional».{v8_closure_e4d1e67e1eb3abc5_u0} (@_root_.«Geo0701».«PrecutInverse».«precut_inverse».{v8_closure_e4d1e67e1eb3abc5_u0})
