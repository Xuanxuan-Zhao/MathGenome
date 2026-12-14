import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutInverse
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutSegment
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutSphere
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra

import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointInverse
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PrecutSegment
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PrecutSphere
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PrecutInverse

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.ConvexNormalData P202.CompleteExponentialData P202.CurvatureData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData
open Specs.Geo0701.EndpointInverse
open P202.Geometry
open P202.Geometry.CompleteExponentialMinimizers
open Set Filter
open scoped Topology ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem endpoint_pair (F : CurveFamily (Phase S))
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (hh : IsEndpointInverse S F h) (w : Phase S) (hw : w ∈ h.source) :
    h w = (w.1, fiberExponential F w.1 w.2) :=
  hh.2.1 hw

private theorem inverse_of_vector (F : CurveFamily (Phase S))
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (hh : IsEndpointInverse S F h) (p : M) (z : M) (w : TangentSpace S p)
    (hw : (⟨p, w⟩ : Phase S) ∈ h.source) (hez : fiberExponential F p w = z) :
    (p, z) ∈ h.target ∧ h.symm (p, z) = (⟨p, w⟩ : Phase S) := by
  have he : h (⟨p, w⟩ : Phase S) = (p, z) :=
    (endpoint_pair F h hh _ hw).trans (congrArg (fun y => (p, y)) hez)
  exact ⟨he ▸ h.map_source hw, he ▸ h.left_inv hw⟩

/-- A small normal neighborhood supplies actual minimizing vectors for each pair
of its points. -/
private theorem nearby_minimizing_vectors
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (y : M) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      ∀ w ∈ V, ∀ z ∈ V, ∃ d : TangentSpace S w,
        (⟨w, d⟩ : Phase S) ∈ exponentialDomain F ∧
        fiberExponential F w d = z ∧ tangentNorm g w d = lengthDistance g w z := by
  obtain ⟨r, V, h, hr, hV, hy, _, hdom, heq, _, _, _, hVV, hnorm, hcharts⟩ :=
    ConvexNormalNeighborhoods.uniform_normal_charts_of_inverse C F hF g y (ConvexNormalNeighborhoods.uniform_inverse S g C F hF y)
  refine ⟨V, hV, hy, ?_⟩
  intro w hw z hz
  have ht := hVV (show (w, z) ∈ V ×ˢ V from ⟨hw, hz⟩)
  have hs := h.map_target ht
  have hp : (h.symm (w, z)).1 = w := by
    exact congrArg Prod.fst ((heq hs).symm.trans (h.right_inv ht))
  have he : fiberExponential F (h.symm (w, z)).1 (h.symm (w, z)).2 = z := by
    exact congrArg Prod.snd ((heq hs).symm.trans (h.right_inv ht))
  have hd := (P202.Geometry.ConvexNormalNeighborhoods.log_distance_eq
    g C hC F hF h heq r hr V
    (fun q hq => by obtain ⟨E, d, _, h⟩ := hcharts q hq; exact ⟨E, d, h⟩)
    hVV (fun q hq => (hnorm q.1 hq.1 q.2 hq.2).2) (w, z) ⟨hw, hz⟩).1
  have hds := hdom hs
  generalize hh : h.symm (w, z) = ξ at hp he hd hds
  rcases ξ with ⟨x, d⟩
  change x = w at hp
  subst x
  exact ⟨d, hds, he, hd.symm⟩

/-- Once the rescaled vector is in the actual domain, the no-corner lemma
identifies its endpoint with the endpoint of a minimizing concatenation. -/
private theorem exponential_of_minimizing_split [PreconnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p x z : M)
    (u₀ : TangentSpace S p) (hu : tangentNorm g p u₀ = 1)
    (d : TangentSpace S x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdomA : (⟨p, a • u₀⟩ : Phase S) ∈ exponentialDomain F)
    (hdomB : (⟨x, d⟩ : Phase S) ∈ exponentialDomain F)
    (hdomAB : (⟨p, (a + b) • u₀⟩ : Phase S) ∈ exponentialDomain F)
    (hax : fiberExponential F p (a • u₀) = x) (hbz : fiberExponential F x d = z)
    (hd : tangentNorm g x d = b) (hda : lengthDistance g p x = a)
    (hdb : lengthDistance g p z = a + b) :
    fiberExponential F p ((a + b) • u₀) = z := by
  let ξ : Phase S := ⟨p, u₀⟩
  let I := F.interval ξ
  let q := F.curve ξ
  have hq := (hF ξ).2.2.1
  have hq0 : q 0 = ξ := (hF ξ).2.1
  have htime (l : ℝ) (hl : 0 < l)
      (hdom : (⟨p, l • u₀⟩ : Phase S) ∈ exponentialDomain F) : l ∈ I.carrier := by
    obtain ⟨J, hJ, hmax⟩ := C0105.maximal_affine S C ξ I q (hF ξ) l 0
      (ne_of_gt hl) (hF ξ).1
    have hinit : affineCurve S q l 0 0 = (⟨p, l • u₀⟩ : Phase S) := by
      have ht : l * (0 : ℝ) + 0 = 0 := by ring
      change (⟨(q (l * 0 + 0)).1, l • (q (l * 0 + 0)).2⟩ : Phase S) = _
      rw [ht, hq0]
    rw [hinit] at hmax
    have heq := (C0105.maximal_unique S C _ J (F.interval ⟨p,l • u₀⟩)
      _ _ hmax (hF ⟨p,l • u₀⟩)).1
    have h1 : (1 : ℝ) ∈ J.carrier := by rw [heq]; exact hdom
    rw [hJ] at h1
    simpa [affineDomain] using h1
  have hta := htime a ha hdomA
  have hl : 0 < a + b := add_pos ha hb
  have htl := htime (a + b) hl hdomAB
  have hdx : (q a).1 = x :=
    (ExponentialNormalCoordinates.radial_identity_at C F hF p u₀ a hta).2.symm.trans hax
  obtain ⟨J, r, _, hr, hJ, hr0, hre, hru, _, _⟩ :=
    shifted_unit_segment g C hC F hF x d b a hb hd hdomB
  have hra := hJ (show a ∈ Icc a (a+b) from ⟨le_rfl, le_add_of_nonneg_right hb.le⟩)
  have hrl := hJ (show a+b ∈ Icc a (a+b) from ⟨le_add_of_nonneg_right hb.le, le_rfl⟩)
  have hp0 : (q 0).1 = p := congrArg Sigma.fst hq0
  have hru0 : (r a).1 = x := congrArg Sigma.fst hr0
  have hqu : tangentNorm g (q a).1 (q a).2 = 1 :=
    (C0105.constant_speed S g C hC I q hq _ hta 0 (hF ξ).1).trans
      ((congrArg (fun v : Phase S => tangentNorm g v.1 v.2) hq0).trans hu)
  have he := minimizing_two_geodesics_phase_match g C hC I J q r hq hr ha hb
    (I.ordConnected.out (hF ξ).1 hta) hJ (hdx.trans hru0.symm) hqu (hru a hra)
    (by rw [hp0, hdx]; exact hda) (by rw [hp0, hre, hbz]; exact hdb)
  have hqr := P202.Geometry.GeodesicIVP.overlap_unique S C I J q r hq hr a ⟨hta, hra⟩ he
    ⟨htl, hrl⟩
  exact (ExponentialNormalCoordinates.radial_identity_at C F hF p u₀ (a+b) htl).2.trans
    ((congrArg Sigma.fst hqr).trans (hre.trans hbz))


private def HasMinimizingBranch (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : TangentSpace S p) (y : M) : Prop :=
  ∃ (h : OpenPartialHomeomorph (Phase S) (M × M)) (W : Set M),
    (⟨p, v⟩ : Phase S) ∈ h.source ∧ IsEndpointInverse S F h ∧
    IsOpen W ∧ y ∈ W ∧ (∀ z ∈ W, (p, z) ∈ h.target) ∧
    ∀ z ∈ W, tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2 = lengthDistance g p z

private theorem branch_of_eventually
    (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (h : OpenPartialHomeomorph (Phase S) (M × M)) (hh : IsEndpointInverse S F h)
    (p : M) (v : TangentSpace S p) (y : M)
    (hv : (⟨p, v⟩ : Phase S) ∈ h.source)
    (he : fiberExponential F p v = y)
    (hmin : ∀ᶠ z in 𝓝 y,
      tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2 = lengthDistance g p z) :
    HasMinimizingBranch g F p v y := by
  have hpair : Continuous (fun z : M => (p, z)) := continuous_const.prodMk continuous_id
  have htarget := inverse_of_vector F h hh p y v hv he
  have hz : ∀ᶠ z in 𝓝 y, (p, z) ∈ h.target :=
    hpair.continuousAt (h.open_target.mem_nhds htarget.1)
  obtain ⟨W, hW, hO, hy⟩ := mem_nhds_iff.mp (hz.and hmin)
  exact ⟨h, W, hv, hh, hO, hy, fun z hz => (hW hz).1, fun z hz => (hW hz).2⟩

/-- Stability on the splitting sphere transfers minimization from the
earlier inverse to the new branch. The rescaled vector is controlled in
one fixed fiber, using the earlier logarithm and the length distance. -/
private theorem propagate_branch [PreconnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : TangentSpace S p) (w₀ y : M) {a t δ : ℝ} (ha : 0 < a)
    (he₀ : fiberExponential F p (a • v) = w₀)
    (het : fiberExponential F p (t • v) = y)
    (hd₀ : lengthDistance g p w₀ = a) (hdt : lengthDistance g p y = t)
    (hδ : 0 < δ)
    (h : OpenPartialHomeomorph (Phase S) (M × M)) (hh : IsEndpointInverse S F h)
    (hv : (⟨p, t • v⟩ : Phase S) ∈ h.source)
    (hprev : HasMinimizingBranch g F p (a • v) w₀)
    (hsplit : ∀ z, lengthDistance g y z < δ →
      ∃ w ∈ {w : M | lengthDistance g y w = δ},
        lengthDistance g p z = lengthDistance g p w + lengthDistance g w z ∧
        IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z)
          {w : M | lengthDistance g y w = δ} w)
    (hstable : ∀ V ∈ 𝓝 w₀, ∀ᶠ z in 𝓝 y,
      ∀ w ∈ {w : M | lengthDistance g y w = δ},
        IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z)
          {w : M | lengthDistance g y w = δ} w → w ∈ V)
    (V : Set M) (hV : IsOpen V) (hyV : y ∈ V) (hwV : w₀ ∈ V)
    (hshort : ∀ w ∈ V, ∀ z ∈ V, ∃ d : TangentSpace S w,
      (⟨w, d⟩ : Phase S) ∈ exponentialDomain F ∧
      fiberExponential F w d = z ∧ tangentNorm g w d = lengthDistance g w z) :
    HasMinimizingBranch g F p (t • v) y := by
  obtain ⟨k, W, hkv, hk, hW, hw₀W, hWt, hWmin⟩ := hprev
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let E := (tangentStructure S).fiberCoordinates.equiv e he p hpe
  let β := ConvexNormalNeighborhoods.fiberLog k p E e he hpe
  have hβc : ContinuousAt β w₀ :=
    (ConvexNormalNeighborhoods.fiberLog_smooth F k hk.2.1 hk.2.2.2.1
      p E e he hpe w₀ (hWt w₀ hw₀W)).1
  have hβeq (w : M) (hw : w ∈ W) :
      k.symm (p, w) = (⟨p, E.symm (β w)⟩ : Phase S) :=
    ConvexNormalNeighborhoods.fiberLog_reconstruct F k hk.2.1
      p E e he hpe w (hWt w hw)
  have hβ₀ : E.symm (β w₀) = a • v := by
    have h₀ := (inverse_of_vector F k hk p w₀ (a • v) hkv he₀).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((hβeq w₀ hw₀W).symm.trans h₀)).2
  let D := lengthDistance g p
  have hDc : Continuous D :=
    (lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)
  have hD₀ : 0 < D w₀ := by
    change 0 < lengthDistance g p w₀
    rw [hd₀]
    exact ha
  let B : M × M → Phase S := fun wz =>
    ⟨p, E.symm ((D wz.2 / D wz.1) • β wz.1)⟩
  have hBc : ContinuousAt B (w₀, y) := by
    have hfst : ContinuousAt (fun wz : M × M => D wz.1) (w₀, y) :=
      hDc.continuousAt.comp continuous_fst.continuousAt
    have hsnd : ContinuousAt (fun wz : M × M => D wz.2) (w₀, y) :=
      hDc.continuousAt.comp continuous_snd.continuousAt
    have hβfst : ContinuousAt (fun wz : M × M => β wz.1) (w₀, y) :=
      hβc.comp (g := β) (f := Prod.fst) continuous_fst.continuousAt
    have hcoord : ContinuousAt
        (fun wz : M × M => (D wz.2 / D wz.1) • β wz.1) (w₀, y) :=
      (hsnd.div hfst hD₀.ne').smul hβfst
    exact (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).continuousAt.comp
      hcoord
  have hB₀ : B (w₀, y) = (⟨p, t • v⟩ : Phase S) := by
    change (⟨p, E.symm ((lengthDistance g p y / lengthDistance g p w₀) • β w₀)⟩ :
      Phase S) = _
    rw [hdt, hd₀, map_smul, hβ₀, smul_smul, div_mul_cancel₀ _ ha.ne']
  have hBn : B ⁻¹' h.source ∈ 𝓝 (w₀, y) :=
    hBc (h.open_source.mem_nhds (hB₀ ▸ hv))
  obtain ⟨U₁, hU₁, U₂, hU₂, hUB⟩ := mem_nhds_prod_iff.mp hBn
  have hUn : (U₁ ∩ W ∩ V ∩ {w | 0 < D w}) ∈ 𝓝 w₀ :=
    inter_mem (inter_mem (inter_mem hU₁ (hW.mem_nhds hw₀W)) (hV.mem_nhds hwV))
      ((isOpen_lt continuous_const hDc).mem_nhds hD₀)
  have hzδ : ∀ᶠ z in 𝓝 y, lengthDistance g y z < δ :=
    ((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)).continuousAt
      (Iio_mem_nhds (show lengthDistance g y y < δ by rw [lengthDistance_self]; exact hδ))
  apply branch_of_eventually g F h hh p (t • v) y hv het
  filter_upwards [hU₂, hV.mem_nhds hyV, hzδ, hstable _ hUn] with z hz₂ hzV hzδ htrap
  obtain ⟨w, hwSphere, hdist, hwmin⟩ := hsplit z hzδ
  obtain ⟨⟨⟨hw₁, hwW⟩, hwV'⟩, hpos⟩ := htrap w hwSphere hwmin
  have hBs : B (w, z) ∈ h.source := hUB ⟨hw₁, hz₂⟩
  let a' := D w
  let b' := lengthDistance g w z
  have ha' : 0 < a' := hpos
  have hb' : 0 < b' := by
    refine lt_of_le_of_ne (lengthDistance_nonneg g w z) ?_
    intro he
    have heq := (lengthDistance_eq_zero_iff g w z).mp he.symm
    rw [← heq] at hzδ
    exact (ne_of_lt hzδ) hwSphere
  have hdist' : D z = a' + b' := hdist
  let v' := a'⁻¹ • E.symm (β w)
  have hav' : a' • v' = E.symm (β w) := by
    simp only [v', smul_smul, mul_inv_cancel₀ ha'.ne', one_smul]
  have hnorm : tangentNorm g p (E.symm (β w)) = a' := by
    have hm := hWmin w hwW
    rw [hβeq w hwW] at hm
    exact hm
  have hv' : tangentNorm g p v' = 1 := by
    change tangentNorm g p (a'⁻¹ • E.symm (β w)) = 1
    rw [SmoothMetrics.tangentNorm_smul, abs_of_pos (inv_pos.mpr ha'), hnorm,
      inv_mul_cancel₀ ha'.ne']
  have hstart : (⟨p, a' • v'⟩ : Phase S) ∈ k.source := by
    rw [hav', ← hβeq w hwW]
    exact k.map_target (hWt w hwW)
  have hearly : fiberExponential F p (a' • v') = w := by
    rw [hav']
    have hx := (hk.2.2.2.2.2 (p,w) (hWt w hwW)).2
    rw [hβeq w hwW] at hx
    exact hx
  have hBz : B (w, z) = (⟨p, (a' + b') • v'⟩ : Phase S) := by
    change (⟨p, E.symm ((D z / a') • β w)⟩ : Phase S) = _
    rw [hdist', map_smul, div_eq_mul_inv, ← smul_smul]
  rw [hBz] at hBs
  obtain ⟨d, hddom, hde, hdn⟩ := hshort w hwV' z hzV
  have hfin := exponential_of_minimizing_split g C hC F hF p w z v' hv' d ha' hb'
    (hk.1 hstart) hddom (hh.1 hBs) hearly hde hdn rfl hdist'
  rw [(inverse_of_vector F h hh p z _ hBs hfin).2]
  change tangentNorm g p ((a' + b') • v') = D z
  rw [SmoothMetrics.tangentNorm_smul, hv', mul_one, abs_of_pos (add_pos ha' hb'), hdist']


/-- Conditional derivation of the minimizing inverse on the actual
pre-cut domain, with the fixed upstream proposition types as premises. -/
theorem precut_inverse_conditional
    (hInverse : Specs.Geo0701.EndpointInverse.localInverse.{u})
    (hBefore : Specs.Geo0701.PrecutSegment.before_cut_iffType.{u})
    (hMinimizing : Specs.Geo0701.PrecutSegment.precut_minimizingType.{u})
    (hRegular : Specs.Geo0701.PrecutSegment.precut_regularType.{u})
    (hSphere : Specs.Geo0701.PrecutSphere.precut_sphereType.{u}) :
    Specs.Geo0701.PrecutInverse.precutInverseType.{u} := by
  classical
  intro n M _ _ S g C hC F hF p v t ht htcut
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  obtain ⟨s, hs, hts⟩ := (hBefore g F p v ht).mp htcut
  let ξ : Phase S := ⟨p, v.val⟩
  let I := F.interval ξ
  let q := F.curve ξ
  let y := fun r => (q r).1
  have hgeo : IsGeodesicOn S C I.carrier q := (hF ξ).2.2.1
  have hq₀ : q 0 = ξ := (hF ξ).2.1
  have hy₀ : y 0 = p := congrArg Sigma.fst hq₀
  have hI : Icc 0 s ⊆ I.carrier := I.ordConnected.out (hF ξ).1 hs.2.1
  have hyc (r : ℝ) (hr : r ∈ I.carrier) : ContinuousAt y r := by
    simpa [ContinuousAt, continuousWithinAt_univ] using (hgeo r hr).1.1
  have hunit (r : ℝ) (hr : r ∈ Icc 0 s) : tangentNorm g (q r).1 (q r).2 = 1 :=
    (C0105.constant_speed S g C hC I q hgeo r (hI hr) 0 (hF ξ).1).trans
      ((congrArg (fun z : Phase S => tangentNorm g z.1 z.2) hq₀).trans v.property)
  have hpre (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ENNReal.ofReal r < cutTime g F p v :=
    (ENNReal.ofReal_le_ofReal hr.2).trans_lt htcut
  have hrad (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (⟨p, r • v.val⟩ : Phase S) ∈ exponentialDomain F ∧
        fiberExponential F p (r • v.val) = y r :=
    ExponentialNormalCoordinates.radial_identity_at C F hF p v.val r
      (hI ⟨hr.1.le, hr.2.trans hts.le⟩)
  have hdistance (r : ℝ) (hr : r ∈ Ioc 0 t) : lengthDistance g p (y r) = r :=
    (hMinimizing g C hC F hF p v hr.1 (hpre r hr)).2.2
  have hlocal (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ∃ h : OpenPartialHomeomorph (Phase S) (M × M),
        (⟨p, r • v.val⟩ : Phase S) ∈ h.source ∧ IsEndpointInverse S F h :=
    hInverse S g C F hC hF _ (hrad r hr).1
      (hRegular g C hC R hR F hF p v hr.1 (hpre r hr)).choose_spec.2
  let Good := fun r => HasMinimizingBranch g F p (r • v.val) (y r)
  change Good t
  have hopen (r : ℝ) (hr : r ∈ Ioc 0 t) (hgood : Good r) : ∀ᶠ a in 𝓝 r, Good a := by
    obtain ⟨h, W, hrh, hh, hW, hrW, hWt, hWmin⟩ := hgood
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
    let E := (tangentStructure S).fiberCoordinates.equiv e he p hp
    have hinc : Continuous (fun a : ℝ => (⟨p, a • v.val⟩ : Phase S)) := by
      have heq : (fun a : ℝ => (⟨p, a • v.val⟩ : Phase S)) =
          (fun a => (⟨p, E.symm (a • E v.val)⟩ : Phase S)) := by
        funext a
        rw [map_smul, LinearEquiv.symm_apply_apply]
      rw [heq]
      exact (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).comp
        (continuous_id.smul continuous_const)
    filter_upwards [hinc.continuousAt (h.open_source.mem_nhds hrh),
      hyc r (hI ⟨hr.1.le, hr.2.trans hts.le⟩) (hW.mem_nhds hrW)] with a hah haW
    exact ⟨h, W, hah, hh, hW, haW, hWt, hWmin⟩
  obtain ⟨E, ρ, R₀, e, _, hρ, _, _, hNormal⟩ :=
    NormalMinimality.normal_minimality S g C hC F hF p
  have hstart (r : ℝ) (hr : r ∈ Ioc 0 t) (hrρ : r < ρ) : Good r := by
    obtain ⟨h, hrh, hh⟩ := hlocal r hr
    have het := (hrad r hr).2
    have hinv := inverse_of_vector F h hh p (y r) (r • v.val) hrh het
    apply branch_of_eventually g F h hh p (r • v.val) (y r) hrh het
    have hc : ContinuousAt (fun z : M => h.symm (p, z)) (y r) :=
      (h.continuousAt_symm hinv.1).comp (continuousAt_const.prodMk continuousAt_id)
    let N := fun w : Phase S => tangentNorm g w.1 w.2
    have hNc : Continuous N := ConvexNormalNeighborhoods.phaseNorm_continuous g
    have hn : N (h.symm (p, y r)) < ρ := by
      rw [hinv.2]
      change tangentNorm g p (r • v.val) < ρ
      rw [SmoothMetrics.tangentNorm_smul, v.property, mul_one, abs_of_pos hr.1]
      exact hrρ
    have hT : ∀ᶠ z in 𝓝 (y r), (p, z) ∈ h.target :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt
        (fun z : M => (p, z)) (y r)) (h.open_target.mem_nhds hinv.1)
    filter_upwards [hT, hc (hNc.isOpen_preimage _ isOpen_Iio |>.mem_nhds hn)] with z hz hnz
    have hb := (hh.2.2.2.2.2 (p,z) hz).1
    have he := (hh.2.2.2.2.2 (p,z) hz).2
    change N (h.symm (p, z)) < ρ at hnz
    generalize hξ : h.symm (p, z) = w at hb he hnz ⊢
    rcases w with ⟨x, w⟩
    change x = p at hb
    subst x
    obtain ⟨hcomp, hdist⟩ := (hNormal w hnz).2.1
    change lengthDistance g p (fiberExponential F p w) = tangentNorm g p w at hdist
    exact hdist.symm.trans (congrArg (lengthDistance g p) he)
  by_contra hbad
  let bad : Set ℝ := {r ∈ Ioc 0 t | ¬ Good r}
  have htbad : t ∈ bad := ⟨⟨ht, le_rfl⟩, hbad⟩
  have hn : bad.Nonempty := ⟨t, htbad⟩
  have hb : BddBelow bad := ⟨0, fun _ hr => hr.1.1.le⟩
  let l := sInf bad
  have hlt : l ≤ t := csInf_le hb htbad
  have hρl : ρ ≤ l := le_csInf hn (fun r hr => le_of_not_gt
    (fun h => hr.2 (hstart r hr.1 h)))
  have hl : 0 < l := hρ.trans_le hρl
  have hls : l < s := hlt.trans_lt hts
  have hlmem : l ∈ Ioc 0 t := ⟨hl, hlt⟩
  have hgood_below (a : ℝ) (ha : 0 < a) (hal : a < l) : Good a := by
    by_contra h
    exact (notMem_of_lt_csInf hal hb) ⟨⟨ha, hal.le.trans hlt⟩, h⟩
  obtain ⟨_, ε, _, hε, hεl, hSplit⟩ := hSphere g C hC I q hl hls hI hgeo hunit (by
    change lengthDistance g (y 0) (y s) = s
    rw [hy₀]
    exact hs.2.2)
  obtain ⟨V, hV, hyV, hshort⟩ := nearby_minimizing_vectors g C hC F hF (y l)
  have hc : ContinuousAt (fun δ : ℝ => y (l - δ)) 0 := by
    have hcy := hyc l (hI ⟨hl.le, hls.le⟩)
    exact hcy.comp_of_eq (continuousAt_const.sub continuousAt_id) (sub_zero l)
  obtain ⟨lo, hi, hinterval, hnear⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc (hV.mem_nhds (show y (l - 0) ∈ V by simpa using hyV)))
  let δ := min ε hi / 2
  have hδ : 0 < δ := half_pos (lt_min hε hinterval.2)
  have hδε : δ < ε := (half_lt_self (lt_min hε hinterval.2)).trans_le (min_le_left _ _)
  have hδhi : δ < hi := (half_lt_self (lt_min hε hinterval.2)).trans_le (min_le_right _ _)
  let a := l - δ
  have ha : 0 < a := sub_pos.mpr (hδε.trans_le (hεl.trans (min_le_left _ _)))
  have hal : a < l := sub_lt_self _ hδ
  have hamem : a ∈ Ioc 0 t := ⟨ha, hal.le.trans hlt⟩
  have hwV : y a ∈ V := hnear ⟨hinterval.1.trans hδ, hδhi⟩
  obtain ⟨_, _, _, hsplit, _, hstable⟩ := hSplit δ ⟨hδ, hδε⟩
  have hsplit' : ∀ z, lengthDistance g (y l) z < δ →
      ∃ w ∈ {w : M | lengthDistance g (y l) w = δ},
        lengthDistance g p z = lengthDistance g p w + lengthDistance g w z ∧
        IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z)
          {w : M | lengthDistance g (y l) w = δ} w := by
    simpa only [← hy₀] using hsplit
  have hstable' : ∀ W ∈ 𝓝 (y a), ∀ᶠ z in 𝓝 (y l),
      ∀ w ∈ {w : M | lengthDistance g (y l) w = δ},
        IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z)
          {w : M | lengthDistance g (y l) w = δ} w → w ∈ W := by
    simpa only [← hy₀] using hstable
  obtain ⟨h, hsrc, hh⟩ := hlocal l hlmem
  have hgood : Good l :=
    propagate_branch g C hC F hF p v.val (y a) (y l) ha
      (hrad a hamem).2 (hrad l hlmem).2 (hdistance a hamem) (hdistance l hlmem)
      hδ h hh hsrc (hgood_below a ha hal) hsplit' hstable' V hV hyV hwV hshort
  obtain ⟨l₁, l₂, hll, hgood_near⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen l hlmem hgood)
  obtain ⟨r, hr, hrl₂⟩ := exists_lt_of_csInf_lt hn hll.2
  exact hr.2 (hgood_near ⟨hll.1.trans_le (csInf_le hb hr), hrl₂⟩)

end Geo0701.PrecutInverse

universe v8_closure_7491def232f3da85_u0
theorem _root_.«Geo0701».«PrecutInverse».«precut_inverse» : _root_.«Specs».«Geo0701».«PrecutInverse».«precutInverseType».{v8_closure_7491def232f3da85_u0} :=
  @_root_.«Geo0701».«PrecutInverse».«precut_inverse_conditional».{v8_closure_7491def232f3da85_u0} (@_root_.«Geo0701».«EndpointInverse».«local_inverse».{v8_closure_7491def232f3da85_u0}) (@_root_.«Geo0701».«PrecutSegment».«before_cut_iff».{v8_closure_7491def232f3da85_u0}) (@_root_.«Geo0701».«PrecutSegment».«precut_minimizing».{v8_closure_7491def232f3da85_u0}) (@_root_.«Geo0701».«PrecutSegment».«precut_regular».{v8_closure_7491def232f3da85_u0}) (@_root_.«Geo0701».«PrecutSphere».«precut_sphere».{v8_closure_7491def232f3da85_u0})
