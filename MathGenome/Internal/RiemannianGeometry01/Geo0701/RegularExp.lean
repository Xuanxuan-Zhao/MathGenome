import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RegularExp
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import Mathlib.Basic.ENNReal.Real

import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointInverse
set_option autoImplicit false

namespace Geo0701.RegularExp

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData P202.ConvexNormalData
open Specs.Geo0701.RegularExp Specs.Geo0701.EndpointInverse
  Geo0701Specs.InjectivityRadius
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_continuous
  fiberInclusion_continuous_basis fiberExponential_contDiffAt_basis parametrizationChart
  parametrizationChart_mem parametrizationChart_source parametrizationChart_target)
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem normalChart_regular
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (r : ℝ) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (hE : IsOrthonormalCoordinates g p E)
    (c : ModelChart n .euclidean M) (hc : IsNormalChart g F p E r c) :
    RegularOnBall g F p r := by
  rcases hc with ⟨_, hc, hp, _, ht, hsymm⟩
  let m (x : Euclidean n) : ModelSpace n .euclidean :=
    ⟨x, by simp [modelSet]⟩
  have hexp (v : TangentSpace S p) (hv : v ∈ fiberBall g p r) :
      (⟨p, v⟩ : Phase S) ∈ exponentialDomain F ∧
        fiberExponential F p v = c.symm (m (E v)) := by
    have hb : tangentNorm g p (E.symm (m (E v)).val) < r := by
      simpa only [fiberBall, mem_ofPred_eq, m, LinearEquiv.symm_apply_apply] using hv
    simpa only [m, LinearEquiv.symm_apply_apply] using hsymm (m (E v)) hb
  have htarget (v : TangentSpace S p) (hv : v ∈ fiberBall g p r) :
      m (E v) ∈ c.target := by
    rw [ht]
    simpa only [fiberBall, mem_ofPred_eq, m, LinearEquiv.symm_apply_apply] using hv
  have hcoords (v : TangentSpace S p) (hv : v ∈ fiberBall g p r) :
      (c (fiberExponential F p v)).val = E v := by
    rw [(hexp v hv).2, c.right_inv (htarget v hv)]
  refine ⟨fun v hv => (hexp v hv).1, ?_, ?_⟩
  · intro v hv w hw hvw
    apply E.injective
    rw [← hcoords v hv, ← hcoords w hw, hvw]
  · intro v hv
    have hq : fiberExponential F p v ∈ c.source := by
      rw [(hexp v hv).2]
      exact c.map_target (htarget v hv)
    let K := (tangentStructure S).fiberCoordinates.equiv c hc p hp
    let Q := (tangentStructure S).fiberCoordinates.equiv c hc (fiberExponential F p v) hq
    let L := (K.symm.trans E).toContinuousLinearEquiv
    have hnear : ∀ᶠ x : Euclidean n in 𝓝 (K v), K.symm x ∈ fiberBall g p r := by
      have hcont : Continuous (fun x : Euclidean n => tangentNorm g p (E.symm (L x))) :=
        (orthonormal_norm_continuous g p E hE).comp L.continuous
      have hopen := hcont.isOpen_preimage (Iio r) isOpen_Iio
      have hv' : K v ∈ (fun x : Euclidean n => tangentNorm g p (E.symm (L x))) ⁻¹' Iio r := by
        change tangentNorm g p (E.symm (E (K.symm (K v)))) < r
        simpa only [fiberBall, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hv
      filter_upwards [hopen.mem_nhds hv'] with x hx
      change tangentNorm g p (E.symm (E (K.symm x))) < r at hx
      simpa only [fiberBall, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hx
    have hderiv : HasFDerivAt (fun x : Euclidean n =>
        (c (fiberExponential F p (K.symm x))).val) L.toContinuousLinearMap (K v) := by
      apply L.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hnear] with x hx
      exact hcoords _ hx
    have hd (w : TangentSpace S p) : Q (fiberDifferential S F p v w) = E w := by
      have h := Geo0701.C0106.differential_coordinates S C F hF p v (hexp v hv).1
        c c hc hc hp hq w
      change Q (fiberDifferential S F p v w) =
        fderiv ℝ (fun x : Euclidean n => (c (fiberExponential F p (K.symm x))).val)
          (K v) (K w) at h
      rw [hderiv.fderiv] at h
      change Q (fiberDifferential S F p v w) = E (K.symm (K w)) at h
      simpa only [LinearEquiv.symm_apply_apply] using h
    have heq : (fiberDifferential S F p v : TangentSpace S p → _) = E.trans Q.symm := by
      funext w
      apply Q.injective
      simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hd w
    rw [heq]
    exact (E.trans Q.symm).bijective

private theorem regular_normalChart
    (localInverse : Specs.Geo0701.EndpointInverse.localInverse.{u})
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hC : IsLeviCivita g C) (hF : IsMaximalFamily S C F)
    (p : M) (r : ℝ) (hr : 0 < r) (hreg : RegularOnBall g F p r)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (hE : IsOrthonormalCoordinates g p E) :
    ∃ c : ModelChart n .euclidean M, IsNormalChart g F p E r c := by
  classical
  rcases hreg with ⟨hdom, hinj, hreg⟩
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let B : Set (Euclidean n) := {x | tangentNorm g p (E.symm x) < r}
  let f : Euclidean n → M := fun x => fiberExponential F p (E.symm x)
  let D := f '' B
  let l := Function.invFunOn f B
  have hB : IsOpen B := (orthonormal_norm_continuous g p E hE).isOpen_preimage _ isOpen_Iio
  have hzero : (0 : Euclidean n) ∈ B := by
    simpa only [B, mem_ofPred_eq, map_zero, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hr
  have hfzero : f 0 = p := by
    simpa only [f, map_zero] using (Geo0701.C0106.zero_section S C F hF p).2
  have hfInj : InjOn f B := by
    intro x hx y hy hxy
    exact E.symm.injective (hinj hx hy hxy)
  have hlB : MapsTo l D B := (surjOn_image f B).mapsTo_invFunOn
  have hfl : RightInvOn l f D := (surjOn_image f B).rightInvOn_invFunOn
  have hlf : LeftInvOn l f B := hfInj.leftInvOn_invFunOn
  have hlocal (x : Euclidean n) (hx : x ∈ B) :
      D ∈ 𝓝 (f x) ∧ ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val l (f x) := by
    let w : Phase S := ⟨p, E.symm x⟩
    obtain ⟨h, hw, _, heq, _, hi, _, hright⟩ :=
      localInverse S g C F hC hF w (hdom _ hx) (hreg _ hx)
    let a := P202.Geometry.ConvexNormalNeighborhoods.fiberLog h p E e he hp
    have hfw : h w = (p, f x) := heq hw
    have ht : (p, f x) ∈ h.target := by
      rw [← hfw]
      exact h.map_source hw
    have hrec (z : M) (hz : (p,z) ∈ h.target) :
        h.symm (p,z) = (⟨p,E.symm (a z)⟩ : Phase S) :=
      P202.Geometry.ConvexNormalNeighborhoods.fiberLog_reconstruct F h heq p E e he hp z hz
    have ha : a (f x) = x := by
      have hw' := hrec (f x) ht
      rw [← hfw, h.left_inv hw] at hw'
      exact E.symm.injective (eq_of_heq (Sigma.mk.inj_iff.1 hw').2).symm
    have hsmooth := P202.Geometry.ConvexNormalNeighborhoods.fiberLog_smooth
      F h heq hi p E e he hp (f x) ht
    have htnear : ∀ᶠ z in 𝓝 (f x), (p,z) ∈ h.target :=
      (continuous_const.prodMk continuous_id).continuousAt (h.open_target.mem_nhds ht)
    have haB : a (f x) ∈ B := by rwa [ha]
    have hBallnear : ∀ᶠ z in 𝓝 (f x), a z ∈ B :=
      hsmooth.1 (hB.mem_nhds haB)
    have hnear : ∀ᶠ z in 𝓝 (f x), z ∈ D ∧ l z = a z := by
      filter_upwards [htnear, hBallnear] with z hz hzB
      have hfz : f (a z) = z := by
        have hh := (hright (p,z) hz).2
        rw [hrec z hz] at hh
        exact hh
      have hzD : z ∈ D := ⟨a z, hzB, hfz⟩
      exact ⟨hzD, hfInj (hlB hzD) hzB ((hfl hzD).trans hfz.symm)⟩
    have hgerm : l =ᶠ[𝓝 (f x)] a := hnear.mono fun _ hz => hz.2
    refine ⟨hnear.mono fun _ hz => hz.1, hsmooth.1.congr hgerm.symm, ?_⟩
    intro d hd hfd
    obtain ⟨U, hU, hxU, H, hH, hH_eq⟩ := hsmooth.2 d hd hfd
    exact ⟨U, hU, hxU, H, hH, hH_eq.trans hgerm.symm⟩
  have hD : IsOpen D := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hlocal x hx).1)
  have hlSmooth (y : M) (hy : y ∈ D) :
      ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val l y := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hlocal x hx).2
  let j : OpenPartialHomeomorph (Euclidean n) M := {
    toFun := f
    invFun := l
    source := B
    target := D
    map_source' := mapsTo_image f B
    map_target' := hlB
    left_inv' := hlf
    right_inv' := hfl
    open_source := hB
    open_target := hD
    continuousOn_toFun := by
      intro x hx
      exact ((Geo0701.C0106.smooth S C F hF _ (hdom _ hx)).1.comp
        (f := fun y : Euclidean n => (⟨p,E.symm y⟩ : Phase S))
        (fiberInclusion_continuous_basis p E).continuousAt).continuousWithinAt
    continuousOn_invFun := fun y hy => (hlSmooth y hy).1.continuousWithinAt }
  let c := parametrizationChart j
  refine ⟨c, hr, parametrizationChart_mem j ?_ hlSmooth, ?_, ?_, ?_, ?_⟩
  · intro x hx d hd hxd
    exact fiberExponential_contDiffAt_basis C F hF p E d hd x (hdom _ hx) hxd
  · rw [parametrizationChart_source, ← hfzero]
    exact j.map_source hzero
  · change l p = 0
    rw [← hfzero]
    exact hlf hzero
  · rw [parametrizationChart_target]
    rfl
  · intro x hx
    exact ⟨hdom _ hx, rfl⟩

theorem diffeo_ball_iff_conditional
    (localInverse : Specs.Geo0701.EndpointInverse.localInverse.{u}) :
    diffeoBallIff.{u} := by
  intro n M _ S g C F hC hF p r hr
  constructor
  · rintro ⟨E, c, hE, hc⟩
    exact normalChart_regular g C F hF p r E hE c hc
  · intro hreg
    obtain ⟨E, hE⟩ := Geo0701.C0106.orthonormal_exists S g p
    obtain ⟨c, hc⟩ := regular_normalChart localInverse g C F hC hF p r hr hreg E hE
    exact ⟨E, c, hE, hc⟩

private theorem restrict_chart_mem (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (V : Set M) (hV : IsOpen V) :
    c.restrOpen V hV ∈ S.smoothStructure.val := by
  have hA := S.smoothStructure.property
  have hext : c.restrOpen V hV ∈ maximalExtension (⊤ : ℕ∞) S.smoothStructure.val := by
    intro d hd
    have h := hA.1.2 c hc d hd
    constructor
    · apply SmoothManifolds.contDiffOnModel_mono h.1
      intro y hy
      exact ⟨hy.1.1, hy.2⟩
    · apply SmoothManifolds.contDiffOnModel_mono h.2
      intro y hy
      exact ⟨hy.1, hy.2.1⟩
  change c.restrOpen V hV ∈ SmoothManifolds.maximalExtension (⊤ : ℕ∞)
    S.smoothStructure.val at hext
  rwa [hA.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
    (SmoothManifolds.subset_maximalExtension hA.1)] at hext

theorem diffeo_ball_mono_conditional : diffeoBallMono.{u} := by
  intro n M _ S g F p r R hr hrR
  rintro ⟨E, c, hE, _, hc, hp, hcp, ht, hExp⟩
  let W : Set (ModelSpace n .euclidean) := {x | tangentNorm g p (E.symm x.val) < r}
  have hW : IsOpen W :=
    ((orthonormal_norm_continuous g p E hE).comp continuous_subtype_val).isOpen_preimage
      (Iio r) isOpen_Iio
  let V := c.source ∩ c ⁻¹' W
  have hV : IsOpen V := c.continuousOn.isOpen_inter_preimage c.open_source hW
  have hpV : p ∈ V := by
    refine ⟨hp, ?_⟩
    change tangentNorm g p (E.symm (c p).val) < r
    simpa only [hcp, map_zero, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hr
  have hWt : W ⊆ c.target := by
    intro x hx
    rw [ht]
    exact lt_of_lt_of_le hx hrR
  let d := c.restrOpen V hV
  refine ⟨E, d, hE, hr, restrict_chart_mem c hc V hV, ⟨hp, hpV⟩, hcp, ?_, ?_⟩
  · change c.target ∩ c.symm ⁻¹' V = W
    ext x
    constructor
    · rintro ⟨hx, _, hcx⟩
      change c (c.symm x) ∈ W at hcx
      rwa [c.right_inv hx] at hcx
    · intro hx
      refine ⟨hWt hx, c.map_target (hWt hx), ?_⟩
      change c (c.symm x) ∈ W
      rwa [c.right_inv (hWt hx)]
  · intro x hx
    exact hExp x (lt_of_lt_of_le hx hrR)

theorem diffeo_ball_of_lt_inj_at_conditional : diffeoBallOfLtInjAt.{u} := by
  intro n M _ S g F p r hr hlt
  change ENNReal.ofReal r < sSup (ENNReal.ofReal '' {R : ℝ |
    0 < R ∧ DiffeoBallValue g F p R}) at hlt
  obtain ⟨_, ⟨R, ⟨hR, hd⟩, rfl⟩, hltR⟩ := lt_sSup_iff.mp hlt
  exact diffeo_ball_mono_conditional g F p hr
    ((ENNReal.ofReal_lt_ofReal_iff hR).mp hltR).le hd

theorem inj_at_pos_conditional : injAtPos.{u} := by
  intro n M _ S g C F hC hF p
  obtain ⟨E, hE⟩ := Geo0701.C0106.orthonormal_exists S g p
  obtain ⟨r, c, hc⟩ := Geo0701.C0106.normal_chart_exists S g C hC F hF p E hE
  exact (ENNReal.ofReal_pos.mpr hc.1).trans_le
    (le_sSup ⟨r, ⟨hc.1, ⟨E, c, hE, hc⟩⟩, rfl⟩)

end Geo0701.RegularExp

universe v8_closure_28dd27af2dd5735f_u0
theorem _root_.«Geo0701».«RegularExp».«diffeo_ball_iff» : _root_.«Specs».«Geo0701».«RegularExp».«diffeoBallIff».{v8_closure_28dd27af2dd5735f_u0} :=
  @_root_.«Geo0701».«RegularExp».«diffeo_ball_iff_conditional».{v8_closure_28dd27af2dd5735f_u0} (@_root_.«Geo0701».«EndpointInverse».«local_inverse».{v8_closure_28dd27af2dd5735f_u0})
theorem _root_.«Geo0701».«RegularExp».«diffeo_ball_mono» : _root_.«Specs».«Geo0701».«RegularExp».«diffeoBallMono».{v8_closure_28dd27af2dd5735f_u0} :=
  @_root_.«Geo0701».«RegularExp».«diffeo_ball_mono_conditional».{v8_closure_28dd27af2dd5735f_u0}
theorem _root_.«Geo0701».«RegularExp».«diffeo_ball_of_lt_inj_at» : _root_.«Specs».«Geo0701».«RegularExp».«diffeoBallOfLtInjAt».{v8_closure_28dd27af2dd5735f_u0} :=
  @_root_.«Geo0701».«RegularExp».«diffeo_ball_of_lt_inj_at_conditional».{v8_closure_28dd27af2dd5735f_u0}
theorem _root_.«Geo0701».«RegularExp».«inj_at_pos» : _root_.«Specs».«Geo0701».«RegularExp».«injAtPos».{v8_closure_28dd27af2dd5735f_u0} :=
  @_root_.«Geo0701».«RegularExp».«inj_at_pos_conditional».{v8_closure_28dd27af2dd5735f_u0}
