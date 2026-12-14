import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialHessian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialDeterminant
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PrecutGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialDeterminant
set_option autoImplicit false

open scoped ENNReal Topology
open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.CurveConnectionData P202.ExponentialData
  P202.ExponentialJacobiData P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open P202.PolarVolumeData (IsOrthonormalNormalFrame)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar
open Specs.Geo0701.PrecutGradient (precutGradientType)
open P202.Geometry

namespace Geo0701.RadialHessian

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem time_mem_of_precut (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F) (p : M) (v : UnitDirection g p) {t : ℝ}
    (ht : 0 < t) (hcut : ENNReal.ofReal t < cutTime g F p v) :
    t ∈ timeDomain F p v := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := lt_sSup_iff.mp hcut
  exact (F.interval ⟨p, v.val⟩).ordConnected.out (hF ⟨p, v.val⟩).1 hs.2.1
    ⟨ht.le, (lt_of_not_ge (fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hts)).le⟩

private theorem radial_cast (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : TangentSpace S p) (t : ℝ)
    (ht : t ∈ (F.interval ⟨p, v⟩).carrier)
    (h : fiberExponential F p (t • v) = (F.curve ⟨p, v⟩ t).1) :
    castTangent S h (fiberDifferential S F p (t • v) v) = (F.curve ⟨p, v⟩ t).2 := by
  have he := P202.Geometry.PolarVolumeDensity.radial_differential C F hF p v t ht
  exact eq_of_heq ((ExponentialJacobi.castTangent_heq h _).trans he)

/-- In a minimizing branch, a positive unit ray has velocity equal to the
distance gradient wherever its phase belongs to the branch. -/
private theorem branch_gradient (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F) (p : M) (w : TangentSpace S p)
    (hw : tangentNorm g p w = 1) (t : ℝ) (ht : 0 < t)
    (htI : t ∈ (F.interval ⟨p, w⟩).carrier)
    (hgrad : gradientValue g (lengthDistance g p) (fiberExponential F p (t • w)) =
      fiberDifferential S F p (t • w) ((tangentNorm g p (t • w))⁻¹ • (t • w))) :
    gradientValue g (lengthDistance g p) (F.curve ⟨p, w⟩ t).1 =
      (F.curve ⟨p, w⟩ t).2 := by
  have h := (ExponentialNormalCoordinates.radial_identity_at C F hF p w t htI).2
  rw [SmoothMetrics.tangentNorm_smul, hw, mul_one, abs_of_pos ht,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hgrad
  have htransport (a b : M) (hab : a = b) :
      castTangent S hab (gradientValue g (lengthDistance g p) a) =
        gradientValue g (lengthDistance g p) b := by subst b; rfl
  rw [← htransport _ _ h, hgrad, radial_cast C F hF p w t htI h]

theorem radial_conditional (hGradient : precutGradientType.{u}) :
    Geo0701Specs.RadialHessian.radialType.{u} := by
  intro n M _ _ S g C hC F hF p v t ht hcut
  dsimp only
  let q := F.curve ⟨p, v.val⟩
  let I := F.interval ⟨p, v.val⟩
  have htI : t ∈ I.carrier := time_mem_of_precut g C F hF p v ht hcut
  have hq := (hF ⟨p, v.val⟩).2.2.1 t htI
  obtain ⟨h, W, hsource, _, hW, hxW, _, hsm, hbranch, _⟩ :=
    hGradient g C hC F hF p v ht hcut
  let E := selectedCoordinates S p
  have hline : ContinuousAt (fun s : ℝ => (⟨p, s • v.val⟩ : Phase S)) t := by
    have harg : ContinuousAt (fun s : ℝ => s • E v.val) t :=
      continuousAt_id.smul continuousAt_const
    have hinc := ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E
    simpa only [Function.comp_def, map_smul, LinearEquiv.symm_apply_apply] using!
      hinc.continuousAt.comp harg
  have hpos : ContinuousAt (fun s => (q s).1) t :=
    (continuousWithinAt_univ _ _).mp hq.1.1
  have heq : ∀ᶠ s in 𝓝 t, (q s).2 = gradientValue g (lengthDistance g p) (q s).1 := by
    filter_upwards [I.isOpen.mem_nhds htI, hline (h.open_source.mem_nhds hsource),
      hpos (hW.mem_nhds hxW), isOpen_Ioi.mem_nhds ht] with s hsI hsU hsW hs
    have hbase := (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val s hsI).2
    exact (branch_gradient g C F hF p v.val v.property s hs hsI
      (hbranch (s • v.val) hsU (hbase.symm ▸ hsW)).2.2).symm
  have hzero := P202.Geometry.JacobiVariation.covariantDerivative_congr_field C hq.2 heq
  have hder := Geo0701.LocalScalarCalculus.curve_gradient g C (lengthDistance g p)
    (fun s => (q s).1) univ t (mem_univ t) (hsm _ hxW) (q t).2 hq.1
  exact P202.Geometry.CurveCovariantDerivative.covariantDerivative_unique C
    (mem_univ t) uniqueDiffWithinAt_univ hder hzero

private theorem exponential_curve_velocity
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F) (p : M) (w X : TangentSpace S p)
    (hw : (⟨p, w⟩ : Phase S) ∈ exponentialDomain F)
    (a : ℝ → Euclidean n) (ha0 : a 0 = selectedCoordinates S p w)
    (ha : HasDerivAt a (selectedCoordinates S p X) 0)
    (c : ℝ → M)
    (hc : c =ᶠ[𝓝 0] fun s => fiberExponential F p ((selectedCoordinates S p).symm (a s)))
    (h : fiberExponential F p w = c 0) :
    HasVelocityWithinAt S c univ 0 (castTangent S h (fiberDifferential S F p w X)) := by
  let E := selectedCoordinates S p
  let x := fiberExponential F p w
  let d := (selectedChart S x).val
  have hd := (selectedChart S x).property.1
  have hx := (selectedChart S x).property.2
  have hc0 : c 0 ∈ d.source := h ▸ hx
  have hcont : ContinuousAt (fun y : Euclidean n => fiberExponential F p (E.symm y)) (a 0) := by
    rw [ha0]
    have hi := (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).continuousAt
      (x := E w)
    exact (ExponentialNormalCoordinates.exponential_smooth C F hF _ hw).1.comp_of_eq hi
      (by exact congrArg (fun W : TangentSpace S p => (⟨p, W⟩ : Phase S)) (E.symm_apply_apply w))
  refine ⟨((hcont.comp ha.continuousAt).congr_of_eventuallyEq hc).continuousWithinAt,
    d, hd, hc0, ?_⟩
  have hf := ExponentialNormalCoordinates.fiberExponential_contDiffAt_basis C F hF p E d hd
    (E w) (by simpa only [LinearEquiv.symm_apply_apply] using hw)
    (by simpa only [LinearEquiv.symm_apply_apply] using hx)
  have hdiff := hf.differentiableAt (by simp)
  have hd' := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha ha0.symm
  rw [ExponentialJacobi.coordinates_cast h d hd hx hc0]
  have heq : (fun s => (d (c s)).val) =ᶠ[𝓝 0]
      (fun s => (d (fiberExponential F p (E.symm (a s)))).val) :=
    hc.fun_comp (fun z => (d z).val)
  have hresult := (hd'.congr_of_eventuallyEq heq).hasDerivWithinAt (s := univ)
  change HasDerivWithinAt (fun s => (d (c s)).val)
    (selectedCoordinates S x (fiberDifferential S F p w X)) univ 0
  simp only [fiberDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe]
  change HasDerivWithinAt (fun s => (d (c s)).val)
    (selectedCoordinates S x ((selectedCoordinates S x).symm _)) univ 0
  rw [LinearEquiv.apply_symm_apply]
  exact hresult

/-- A normalized straight variation of a unit vector has the given normal
initial derivative in tangent coordinates. -/
private theorem normalized_line (g : RiemannianMetric S) (p : M)
    (v X : TangentSpace S p) (hv : tangentNorm g p v = 1) (hX : pairing g p v X = 0)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) :
    let a := fun s : ℝ => E v + s • E X
    let b := fun s => (tangentNorm g p (E.symm (a s)))⁻¹ • a s
    b 0 = E v ∧ ContDiffAt ℝ (⊤ : ℕ∞) b 0 ∧ HasDerivAt b (E X) 0 ∧
      ∀ᶠ s in 𝓝 0, tangentNorm g p (E.symm (b s)) = 1 := by
  dsimp only
  let a := fun s : ℝ => E v + s • E X
  let N := fun y => tangentNorm g p (E.symm y)
  have ha0 : a 0 = E v := by simp [a]
  have hN0 : N (a 0) = 1 := by simp [N, ha0, hv]
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ha' : HasDerivAt a (E X) 0 := by
    simpa only [a, id_eq, one_smul, zero_add] using!
      (((hasDerivAt_id (0 : ℝ)).smul_const (E X)).const_add (E v))
  have hNpos : 0 < N (E v) := by simp [N, hv]
  have hN := CutPolarDomain.norm_contDiffAt g p E (E v) hNpos
  have hNa : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => N (a s)) 0 :=
    have hN' : ContDiffAt ℝ (⊤ : ℕ∞) N (a 0) := ha0.symm ▸ hN
    hN'.comp 0 ha.contDiffAt
  have hd := (hN.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha' ha0.symm
  have hzero : fderiv ℝ N (E v) (E X) = 0 := by
    rw [CutPolarDomain.norm_fderiv g p E _ _ hNpos]
    simp only [LinearEquiv.symm_apply_apply, hX, mul_zero]
  rw [hzero] at hd
  refine ⟨by simp [hv], (hNa.inv (by simp [hN0])).smul ha.contDiffAt, ?_, ?_⟩
  · have hd' : HasDerivAt (fun s => N (a s)) 0 0 := hd
    have hi := hd'.inv (show N (a 0) ≠ 0 by simp [hN0])
    change HasDerivAt (fun s => (N (a s))⁻¹ • a s) (E X) 0
    simpa only [Pi.inv_apply, neg_zero, zero_div, zero_smul, add_zero, hN0, inv_one, one_smul]
      using! hi.smul ha'
  · filter_upwards [hNa.continuousAt (isOpen_Ioi.mem_nhds (show 0 < N (a 0) by simp [hN0]))]
      with s hs
    change 0 < N (a s) at hs
    change tangentNorm g p (E.symm ((N (a s))⁻¹ • a s)) = 1
    rw [map_smul, SmoothMetrics.tangentNorm_smul, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'

theorem angular_conditional (hGradient : precutGradientType.{u})
    (hAngular : Geo0701Specs.RadialDeterminant.angularType.{u}) :
    Geo0701Specs.RadialHessian.angularType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v D hD t ht hcut z
  dsimp only
  let q := F.curve ⟨p, v.val⟩
  let I := F.interval ⟨p, v.val⟩
  let J := fun r => D.frame r (D.A r z)
  let X := initialFrame hF D z
  let E := selectedCoordinates S p
  have htI : t ∈ I.carrier := time_mem_of_precut g C F hF p v ht hcut
  have hq : IsGeodesicOn S C I.carrier q := (hF ⟨p, v.val⟩).2.2.1
  have hD' := (JacobiMatrix.system_field_derivatives C R I q hq D z t htI).1
  refine ⟨?_, hD'⟩
  obtain ⟨h, W, hsource, _, hW, hxW, _, hsm, hbranch, _⟩ :=
    hGradient g C hC F hF p v ht hcut
  have hX : pairing g p v.val X = 0 := by
    have hrad := (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t htI).2
    obtain ⟨Y, hY, _⟩ := hAngular g C hC R hR F hF p v D hD t htI hrad z
    calc
      pairing g p v.val X = pairing g p X v.val := g.symmetric p _ _
      _ = 0 := by
        change pairing g p (initialFrame hF D z) v.val = 0
        rw [← hY]
        exact Y.property
  let a := fun s : ℝ => E v.val + s • E X
  let b := fun s => (tangentNorm g p (E.symm (a s)))⁻¹ • a s
  obtain ⟨hb0, hb, hb', hbunit⟩ := normalized_line g p v.val X v.property hX E
  let V := fun s => E.symm (b s)
  let w := fun s => (⟨p, V s⟩ : Phase S)
  have hw0 : w 0 = ⟨p, v.val⟩ := by
    have hv0 : V 0 = v.val := by simp only [V, show b 0 = E v.val from hb0,
      LinearEquiv.symm_apply_apply]
    exact congrArg (fun W : TangentSpace S p => (⟨p, W⟩ : Phase S)) hv0
  change ContDiffAt ℝ (⊤ : ℕ∞) b 0 at hb
  let L := fun y : ℝ × ℝ => (y.2, w y.1)
  let Q := fun y : ℝ × ℝ => (F.curve (w y.1) y.2).1
  have hc : ContinuousAt w 0 :=
    (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).continuousAt.comp
      hb.continuousAt
  have hL : ContinuousAt L (0,t) := by
    have hfst : ContinuousAt (fun y : ℝ × ℝ => y.1) (0,t) :=
      continuous_fst.continuousAt
    have hw' : ContinuousAt (fun y : ℝ × ℝ => w y.1) (0,t) := hc.comp (x := (0,t)) (f := Prod.fst) hfst
    exact continuous_snd.continuousAt.prodMk hw'
  have hflow := GeodesicIVP.domain_open_smooth S C F hF
  have hLt : L (0,t) ∈ flowDomain F := by
    change t ∈ (F.interval (w 0)).carrier
    rwa [hw0]
  have hpQ := (hflow.2 _ hLt).2
  have hQ : ContinuousAt Q (0,t) := hpQ.1.comp hL
  have hQsm (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hqd : Q (0,t) ∈ d.source) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (d (Q y)).val) (0,t) := by
    let e := (selectedChart S p).val
    have he := (selectedChart S p).property.1
    have hp := (selectedChart S p).property.2
    let f := (tangentStructure S).chart e he
    have hf := SmoothManifolds.TangentBundle.chart_mem S (tangentStructure S) e he
    have hpf : (L (0,t)).2 ∈ f.source := by
      simpa only [L, w, f, (tangentStructure S).chart_source, mem_preimage, SmoothManifolds.TangentBundleData.projection] using hp
    obtain ⟨U, hU, hU0, K, hK, hEq⟩ := hpQ.2 f hf d hd hpf hqd
    let k := fun y : ℝ × ℝ => (y.2, (f (w y.1)).val)
    have hk : ContDiffAt ℝ (⊤ : ℕ∞) k (0,t) := by
      have hformula (s : ℝ) : (f (w s)).val =
          (tangentStructure S).productCoordinates.linearEquiv ((e p).val, b s) :=
        ExponentialNormalCoordinates.fiberInclusion_chart p e he hp (b s)
      simp only [k, hformula]
      exact contDiff_snd.contDiffAt.prodMk
        ((tangentStructure S).productCoordinates.linearEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp
          (0,t) (contDiffAt_const.prodMk (hb.comp (0,t) contDiff_fst.contDiffAt)))
    exact ((hK.contDiffAt (hU.mem_nhds hU0)).comp (0,t) hk).congr_of_eventuallyEq
      (hEq.comp_tendsto hL).symm
  have hcentral : (fun r => Q (0,r)) = fun r => (q r).1 := by
    funext r
    exact congrArg (fun W : Phase S => (F.curve W r).1) hw0
  let K := fun r => castTangent S (congrFun hcentral r).symm (J r)
  let T := fun s => (F.curve (w s) t).2
  have htrow : ∀ᶠ s in 𝓝 0, t ∈ (F.interval (w s)).carrier :=
    (continuousAt_const.prodMk hc) (hflow.1.mem_nhds hLt)
  have hT : ∀ᶠ s in 𝓝 0, HasVelocityWithinAt S (fun r => Q (s,r)) univ t (T s) :=
    htrow.mono (fun s hs => ((hF (w s)).2.2.1 t hs).1)
  have hK : ∀ᶠ r in 𝓝 t, HasVelocityWithinAt S (fun s => Q (s,r)) univ 0 (K r) := by
    filter_upwards [I.isOpen.mem_nhds htI] with r hr
    have hrod := ExponentialNormalCoordinates.radial_identity_at C F hF p v.val r hr
    have hLr : (r, w 0) ∈ flowDomain F := by
      change r ∈ (F.interval (w 0)).carrier
      rwa [hw0]
    have heq : (fun s => Q (s,r)) =ᶠ[𝓝 0]
        (fun s => fiberExponential F p (E.symm (r • b s))) := by
      filter_upwards [(continuousAt_const.prodMk hc) (hflow.1.mem_nhds hLr)] with s hs
      change r ∈ (F.interval (w s)).carrier at hs
      simpa only [Q, w, V, map_smul] using
        (ExponentialNormalCoordinates.radial_identity_at C F hF p (V s) r hs).2.symm
    have harg0 : r • b 0 = E (r • v.val) := by rw [show b 0 = E v.val from hb0, map_smul]
    have harg : HasDerivAt (fun s => r • b s) (E (r • X)) 0 := by
      simpa only [map_smul] using! hb'.const_smul r
    have hcast := hrod.2.trans (congrFun hcentral r).symm
    have hvel := exponential_curve_velocity C F hF p (r • v.val) (r • X)
      hrod.1 _ harg0 harg _ heq hcast
    obtain ⟨Y, hY, hYeq⟩ := hAngular g C hC R hR F hF p v D hD r hr hrod.2 z
    have hJy : castTangent S hrod.2 (fiberDifferential S F p (r • v.val) (r • X)) = J r := by
      simpa only [angularDifferentialAlong, angularDifferential, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.smul_apply, Submodule.subtype_apply, hY] using hYeq
    have hJcast : castTangent S hcast (fiberDifferential S F p (r • v.val) (r • X)) = K r :=
      eq_of_heq ((ExponentialJacobi.castTangent_heq hcast _).trans
        ((ExponentialJacobi.castTangent_heq hrod.2 _).symm.trans
          ((heq_of_eq hJy).trans (ExponentialJacobi.castTangent_heq _ _).symm)))
    exact hJcast ▸ hvel
  have hgrad : ∀ᶠ s in 𝓝 0, gradientValue g (lengthDistance g p) (Q (s,t)) = T s := by
    have hscaled : ContinuousAt (fun s => (⟨p, t • V s⟩ : Phase S)) 0 := by
      have hbscaled : ContinuousAt (fun s => t • b s) 0 := hb.continuousAt.const_smul t
      simpa only [Function.comp_def, V, map_smul] using!
        (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).continuousAt.comp
          hbscaled
    have hscaled0 : (⟨p, t • V 0⟩ : Phase S) ∈ h.source := by
      simpa only [V, show b 0 = E v.val from hb0, LinearEquiv.symm_apply_apply] using hsource
    have hslice : ContinuousAt (fun s => Q (s,t)) 0 :=
      hQ.comp (f := fun s : ℝ => (s,t)) (continuousAt_id.prodMk continuousAt_const)
    have hmem : Q (0,t) ∈ W := (congrFun hcentral t).symm ▸ hxW
    filter_upwards [htrow, hbunit, hscaled (h.open_source.mem_nhds hscaled0),
      hslice (hW.mem_nhds hmem)] with s hsI hsNorm hsU hsW
    have hbase := (ExponentialNormalCoordinates.radial_identity_at C F hF p (V s) t hsI).2
    exact branch_gradient g C F hF p (V s) hsNorm t ht hsI
      (hbranch (t • V s) hsU (hbase.symm ▸ hsW)).2.2
  let H := gradientDerivativeValue g C (lengthDistance g p)
  have hx : Q (0,t) ∈ W := (congrFun hcentral t).symm ▸ hxW
  have hder := Geo0701.LocalScalarCalculus.curve_gradient g C (lengthDistance g p)
    (fun s => Q (s,t)) univ 0 (mem_univ 0) (hsm _ hx) (K t) hK.self_of_nhds
  have hder' := JacobiVariation.covariantDerivative_congr_field C hder hgrad
  have hm := JacobiVariation.mixed_covariant_derivative g C hC Q t hQ hQsm K T hK hT
    (H (Q (0,t)) (K t)) hder'
  have castDerivative {c d : ℝ → M} (hcd : c = d)
      (Y : (r : ℝ) → TangentSpace S (d r)) (y : TangentSpace S (d t))
      (hy : HasCovariantDerivativeAt C d Y t y) :
      HasCovariantDerivativeAt C c
        (fun r => castTangent S (congrFun hcd r).symm (Y r)) t
        (castTangent S (congrFun hcd t).symm y) := by
    cases hcd
    exact hy
  have hDcast := castDerivative hcentral J _ hD'
  have huni := CurveCovariantDerivative.covariantDerivative_unique C
    (mem_univ t) uniqueDiffWithinAt_univ hm hDcast
  have transport (a b : M) (hab : a = b) (y : TangentSpace S b) :
      H a (castTangent S hab.symm y) = castTangent S hab.symm (H b y) := by
    subst b
    rfl
  rw [show K t = castTangent S (congrFun hcentral t).symm (J t) from rfl,
    transport _ _ (congrFun hcentral t) _] at huni
  exact (castTangent S (congrFun hcentral t).symm).injective huni

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem shape_conditional (hGradient : precutGradientType.{u})
    (hAngular : Geo0701Specs.RadialDeterminant.angularType.{u}) :
    Geo0701Specs.RadialHessian.shapeType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v D hD t ht hcut
  dsimp only
  let q := F.curve ⟨p, v.val⟩
  let x := (q t).1
  let T := (q t).2
  let N := D.frame t
  let r := lengthDistance g p
  let H := gradientDerivativeValue g C r x
  let Hess := hessianValue g C r x
  let L := (shapeOperator D t).toLinearMap
  have htI := time_mem_of_precut g C F hF p v ht hcut
  have h0 : 0 ∈ timeDomain F p v := (hF ⟨p, v.val⟩).1
  obtain ⟨h, W, hs, hi, _, hx, _, hsm, _, _⟩ := hGradient g C hC F hF p v ht hcut
  have hInv := hi.2.2.2.2.1 _ hs
  have hrad := (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t htI).2
  have hAng z := hAngular g C hC R hR F hF p v D hD t htI hrad z
  have hA : Function.Bijective (D.A t) := by
    have hinj : Function.Injective (D.A t) := by
      intro z z' hz
      obtain ⟨Y, hY, hy⟩ := hAng z
      obtain ⟨Y', hY', hy'⟩ := hAng z'
      have hdiff := hy.trans ((congrArg (D.frame t) hz).trans hy'.symm)
      have hdiff' := (castTangent S hrad).injective hdiff
      have hscaled : t • Y.val = t • Y'.val := hInv.1 hdiff'
      have hval : Y.val = Y'.val := by
        have hcancel := congrArg (fun y : TangentSpace S p => t⁻¹ • y) hscaled
        simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hcancel
      apply D.frame_injective 0 h0
      exact (initialIdentification S C F hF p v.val).symm.injective
        (hY.symm.trans (hval.trans hY'))
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (D.A t).toLinearMap) hinj⟩
  have hT : H T = 0 := radial_conditional hGradient g C hC F hF p v t ht hcut
  have hlocal := Geo0701.LocalScalarCalculus.scalar_identities g C r x (hsm x hx)
  have hradrow (y : TangentSpace S x) : Hess T y = 0 := by
    change hessianValue g C r x T y = 0
    rw [hlocal.2.1, show gradientDerivativeValue g C r x T = 0 from hT]
    exact map_zero (pairing g x) ▸ rfl
  have hnormal (z : Euclidean (n - 1)) : H (N z) = N (L z) := by
    obtain ⟨y, rfl⟩ := hA.2 z
    have hUnit := ContinuousLinearMap.isUnit_iff_bijective.mpr hA
    have hinv : Ring.inverse (D.A t) * D.A t = 1 := Ring.inverse_mul_cancel _ hUnit
    have he := congrArg (fun A : P202.JacobiMatrixData.Operator (n - 1) => A y) hinv
    change Ring.inverse (D.A t) (D.A t y) = y at he
    change H (N (D.A t y)) = N (D.B t (Ring.inverse (D.A t) (D.A t y)))
    rw [he]
    exact (angular_conditional hGradient hAngular g C hC R hR F hF p v D hD t ht hcut y).1
  refine ⟨hA, hT, fun y => ⟨hradrow y, (hlocal.2.2.2 hC y T).trans (hradrow y)⟩,
    hnormal, ?_⟩
  have hspeed := GaussLemma.geodesic_squared_speed g C hC F hF p v.val t htI
  have hunit : pairing g x T T = 1 := by
    rw [show pairing g x T T = pairing g p v.val v.val from hspeed,
      ← SmoothMetrics.tangentNorm_sq, v.property, one_pow]
  let e := LinearEquiv.ofBijective (PolarVolumeDensity.radialFrame T N)
    (PolarVolumeDensity.radialFrame_bijective (pairing g x) T N (g.symmetric x) hunit
      (D.frame_injective t htI) (hD.2 t htI))
  have he (y : ℝ × Euclidean (n - 1)) : e y = y.1 • T + N y.2 := rfl
  let P : (ℝ × Euclidean (n - 1)) →ₗ[ℝ] (ℝ × Euclidean (n - 1)) :=
    (0 : ℝ →ₗ[ℝ] ℝ).prodMap L
  have hconj : e.symm.conj H = P := by
    apply LinearMap.ext
    intro y
    apply e.injective
    change e (e.symm (H (e y))) = e (P y)
    rw [LinearEquiv.apply_symm_apply, he, he, map_add, map_smul, hT, hnormal]
    simp [P]
  obtain ⟨f, hf⟩ := Geo0701.LocalScalarCalculus.exists_representative_at (hsm x hx)
  have hrep := Geo0701.LocalScalarCalculus.representative_calculus g C r x f hf
  rw [hrep.2.2.2.2]
  change LinearMap.trace ℝ (TangentSpace S x)
    (pointDerivative C (P202.ScalarData.gradient g f).val x) = _
  rw [← hrep.2.2.1]
  change LinearMap.trace ℝ (TangentSpace S x) H =
    LinearMap.trace ℝ (Euclidean (n - 1)) L
  calc
    LinearMap.trace ℝ (TangentSpace S x) H =
        LinearMap.trace ℝ (ℝ × Euclidean (n - 1)) (e.symm.conj H) :=
      (LinearMap.trace_conj' (R := ℝ) (M := TangentSpace S x)
        (N := ℝ × Euclidean (n - 1)) H e.symm).symm
    _ = LinearMap.trace ℝ (Euclidean (n - 1)) L := by
      rw [hconj]
      change LinearMap.trace ℝ (ℝ × Euclidean (n - 1)) ((0 : ℝ →ₗ[ℝ] ℝ).prodMap L) = _
      rw [LinearMap.trace_prodMap', map_zero, zero_add]

end Geo0701.RadialHessian

universe v8_closure_e48957f333c4166e_u0
theorem _root_.«Geo0701».«RadialHessian».«angular» : _root_.«Geo0701Specs».«RadialHessian».«angularType».{v8_closure_e48957f333c4166e_u0} :=
  @_root_.«Geo0701».«RadialHessian».«angular_conditional».{v8_closure_e48957f333c4166e_u0} (@_root_.«Geo0701».«PrecutGradient».«precut_gradient».{v8_closure_e48957f333c4166e_u0}) (@_root_.«Geo0701».«RadialDeterminant».«angular».{v8_closure_e48957f333c4166e_u0})
theorem _root_.«Geo0701».«RadialHessian».«radial» : _root_.«Geo0701Specs».«RadialHessian».«radialType».{v8_closure_e48957f333c4166e_u0} :=
  @_root_.«Geo0701».«RadialHessian».«radial_conditional».{v8_closure_e48957f333c4166e_u0} (@_root_.«Geo0701».«PrecutGradient».«precut_gradient».{v8_closure_e48957f333c4166e_u0})
theorem _root_.«Geo0701».«RadialHessian».«shape» : _root_.«Geo0701Specs».«RadialHessian».«shapeType».{v8_closure_e48957f333c4166e_u0} :=
  @_root_.«Geo0701».«RadialHessian».«shape_conditional».{v8_closure_e48957f333c4166e_u0} (@_root_.«Geo0701».«PrecutGradient».«precut_gradient».{v8_closure_e48957f333c4166e_u0}) (@_root_.«Geo0701».«RadialDeterminant».«angular».{v8_closure_e48957f333c4166e_u0})
