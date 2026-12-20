import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CliftonMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.DilationQuotient
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.CliftonMetric

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.CoveringData
  SmoothManifolds.DifferentialData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.FrameData SmoothManifolds.TensorData SmoothManifolds.BundleOperationsData
open SmoothManifolds (differential differential_spec)
open SmoothManifolds.Tensors
open SmoothManifolds.SphereTorusData (squareSum)
open P202.MetricData (tangentStructure tangentRealization)
open P202.ConnectionData (tangentBundle)
open Geo0701.PseudoMetricData.Specs (PseudoMetric)
open Specs.Geo0702.Causal.CliftonMetric Specs.Geo0702.Causal.DilationQuotient
open Specs.Geo0702.Causal.Conventions
open Filter Set
open scoped ContDiff Topology

open private radius_pos radius_smul planeChart planeChart_source planeChart_val planeChart_mem
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.DilationQuotient

private theorem squareSum_pos (p : PuncturedPlane) : 0 < squareSum p.val := by
  simpa [radius] using Real.sqrt_pos.mp (radius_pos p)

private theorem squareSum_dilation (k : ℤ) (p : PuncturedPlane) :
    squareSum (dilation k p).val = ((2 : ℝ)^k)^2 * squareSum p.val := by
  simp only [dilation, squareSum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem dilationFormulas : DilationFormulas := by
  intro k p v w
  have hk : 0 < (2 : ℝ)^k := zpow_pos (by norm_num) _
  constructor
  · simp only [planePairing, squareSum_dilation, Pi.smul_apply, smul_eq_mul]
    field_simp [hk.ne', (squareSum_pos p).ne']
  · change radius ((2 : ℝ)^k • p.val) • _ = _
    rw [radius_smul _ hk.le, mul_smul, planeField]

private noncomputable def crossPairing : LinearMap.BilinForm ℝ (Euclidean 2) :=
  LinearMap.mk₂ ℝ (fun v w => v 0 * w 1 + v 1 * w 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem crossPairing_nondegenerate : crossPairing.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro v hv
  have h0 := hv ![0, 1]
  have h1 := hv ![1, 0]
  change v 0 * 1 + v 1 * 0 = 0 at h0
  change v 0 * 0 + v 1 * 1 = 0 at h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private noncomputable def normalizedAxes : Euclidean 2 ≃ₗ[ℝ] Euclidean 2 where
  toFun x := ![(x 0 + x 1) / Real.sqrt 2, (x 1 - x 0) / Real.sqrt 2]
  invFun y := ![(y 0 - y 1) / Real.sqrt 2, (y 0 + y 1) / Real.sqrt 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Fin.isValue] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Fin.isValue] <;> ring
  left_inv x := by
    have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i <;> simp [Fin.isValue] <;> field_simp <;> nlinarith [congrArg (fun z => z * x 0) hs,
      congrArg (fun z => z * x 1) hs]
  right_inv x := by
    have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i <;> simp [Fin.isValue] <;> field_simp <;> nlinarith [congrArg (fun z => z * x 0) hs,
      congrArg (fun z => z * x 1) hs]

private theorem crossPairing_axes (i j : Fin 2) :
    crossPairing (normalizedAxes (Pi.single i 1)) (normalizedAxes (Pi.single j 1)) =
      if i = j then (if i.val < 1 then -1 else 1) else 0 := by
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [crossPairing, normalizedAxes] <;> field_simp <;> nlinarith

private abbrev Plane := Euclidean 2

section Frames

variable {M : Type} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private noncomputable def coord (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source) :
    TangentSpace S p ≃ₗ[ℝ] Plane :=
  (tangentStructure S).fiberCoordinates.equiv i.val i.property p hp

private noncomputable def frameMatrix (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (i : TangentIndex S) (p : M) : Plane →L[ℝ] Plane := by
  classical
  exact if hp : p ∈ i.val.source then
    ((coord i p hp).symm.trans (F p)).toContinuousLinearEquiv.toContinuousLinearMap else 0

private theorem frameMatrix_apply (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source) (v : Plane) :
    frameMatrix F i p v = F p ((coord i p hp).symm v) := by
  simp [frameMatrix, hp]

private theorem frameMatrix_invertible (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source) :
    (frameMatrix F i p).IsInvertible := by
  unfold frameMatrix
  rw [dite_eq_left hp]
  exact ⟨_, rfl⟩

private def IsSmoothFrame (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane) : Prop :=
  ∀ i : TangentIndex S, ∀ p ∈ i.val.source,
    VectorSmoothAt S.smoothStructure.val (frameMatrix F i) p

private theorem tangentBase (i : TangentIndex S) :
    (tangentBundle S).baseSet i = i.val.source :=
  (tangentRealization S).baseSet i

private theorem tangentCoordinates (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source)
    (v : TangentSpace S p) :
    ((tangentBundle S).trivialization i ⟨p, v⟩).2 = coord i p hp v :=
  (tangentRealization S).coordinates i p hp v

private theorem tangentCoordinates_symm (i : TangentIndex S) (p : M)
    (hp : p ∈ i.val.source) (v : Plane) :
    ((tangentBundle S).trivialization i).symm p v = (coord i p hp).symm v := by
  apply (coord i p hp).injective
  rw [LinearEquiv.apply_symm_apply, ← tangentCoordinates i p hp]
  exact congrArg Prod.snd (((tangentBundle S).trivialization i).apply_mk_symm
    (b := p) (by rwa [(tangentBundle S).trivialization_baseSet i, tangentBase]) v)

private noncomputable def framedMetric (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (hF : IsSmoothFrame F) : LorentzMetric S where
  toPseudoMetric :=
    { form := fun p => crossPairing.congr (F p).symm
      symmetric := by
        intro p v w
        change F p v 0 * F p w 1 + F p v 1 * F p w 0 =
          F p w 0 * F p v 1 + F p w 1 * F p v 0
        ring
      nondegenerate := fun p => crossPairing_nondegenerate.congr (F p).symm
      smooth := by
        intro i j k p hp
        rw [tangentBase] at hp
        let A := frameMatrix F i
        have hA := hF i p hp
        have hV : ∀ j : Fin 2, VectorSmoothAt S.smoothStructure.val
            (fun q => A q (Pi.single j 1)) p :=
          fun j => hA.clm_apply (VectorSmoothAt.const _ _ _)
        have hc : ContDiff ℝ (⊤ : ℕ∞)
            (fun z : Plane × Plane => z.1 0 * z.2 1 + z.1 1 * z.2 0) := by
          have hproj (s : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => x s) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) s).contDiff
          exact (((hproj 0).comp contDiff_fst).mul ((hproj 1).comp contDiff_snd)).add
            (((hproj 1).comp contDiff_fst).mul ((hproj 0).comp contDiff_snd))
        apply ((hV j).prod (hV k) |>.postcomp hc).congr
        filter_upwards [i.val.open_source.mem_nhds hp] with q hq
        simp only [A, frameMatrix_apply F i q hq, tangentCoordinates_symm i q hq]
        rfl }
  dimension := le_rfl
  signature := by
    refine ⟨by omega, fun p => ⟨(Pi.basisFun ℝ (Fin 2)).map
      (normalizedAxes.trans (F p).symm), ?_⟩⟩
    intro i j
    simpa only [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
      using (show crossPairing (normalizedAxes (Pi.single i 1))
        (normalizedAxes (Pi.single j 1)) = _ from crossPairing_axes i j)

private noncomputable def timeField (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (p : M) : TangentSpace S p :=
  (F p).symm ![1, -1]

private theorem timeField_timelike (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (hF : IsSmoothFrame F) (p : M) :
    IsTimelike (framedMetric F hF).toPseudoMetric (timeField F p) := by
  have h : (framedMetric F hF).toPseudoMetric.form p (timeField F p) (timeField F p) < 0 := by
    change crossPairing (F p ((F p).symm _)) (F p ((F p).symm _)) < 0
    simp only [LinearEquiv.apply_symm_apply]
    change (1 : ℝ) * (-1) + (-1) * 1 < 0
    norm_num
  exact ⟨fun hz => by simp [hz] at h, h⟩

private theorem timeField_smooth (F : ∀ p, TangentSpace S p ≃ₗ[ℝ] Plane)
    (hF : IsSmoothFrame F) :
    letI := (tangentStructure S).topology
    IsSmoothMap S (tangentStructure S).manifold (fun p => ⟨p, timeField F p⟩) := by
  let := (tangentStructure S).topology
  apply SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (tangentBundle S).totalManifold.smoothStructure.property.1.1
    (fun p => (⟨p, timeField F p⟩ : Bundle.TotalSpace Plane (TangentSpace S))) _ ?_
    (tangentRealization S).smooth_to_original
  intro p
  obtain ⟨i, hi, hp⟩ := S.smoothStructure.property.1.1 p
  let j : TangentIndex S := ⟨i, hi⟩
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates (tangentBundle S) j
    (by rwa [tangentBase])
  have h := ((hF j p hp).inverse (frameMatrix_invertible F j p hp)).clm_apply
    (VectorSmoothAt.const _ (![1, -1] : Plane) p)
  apply h.congr
  filter_upwards [i.open_source.mem_nhds hp] with q hq
  apply (frameMatrix_invertible F j q hq).inverse_apply_eq.mpr
  rw [tangentCoordinates j q hq, frameMatrix_apply F j q hq, LinearEquiv.symm_apply_apply]
  exact ((F q).apply_symm_apply _).symm

end Frames

open private chartDerivative_congr from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors

private theorem chartDerivative_smoothAt_of_smoothAt
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold 2 .euclidean M} {T : SmoothManifold 2 .euclidean N}
    {f : M → N} {p : M} (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p)
    (i : TangentIndex S) (j : TangentIndex T) (hp : p ∈ i.val.source)
    (hfp : f p ∈ j.val.source) :
    VectorSmoothAt S.smoothStructure.val (fun x => chartDerivative i.val j.val f x) p := by
  obtain ⟨U, hU, hpU, F, hF, hFeq⟩ := hf.2 i.val i.property j.val j.property hp hfp
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hFeq
  have hsmooth := (chartCoordinate_smoothAt S i.val i.property p hp).postcompOn hU hpU
    (hF.fderiv_of_isOpen hU (by simp))
  apply hsmooth.congr
  filter_upwards [i.val.open_source.mem_nhds hp, hV.mem_nhds hpV,
    (continuous_subtype_val.continuousAt.comp (i.val.continuousAt hp)).preimage_mem_nhds
      (hU.mem_nhds hpU)] with x hxe hxV hxU
  exact (SmoothManifolds.FiniteRegularity.coordinateDerivative_eq i.val _ x hxe _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt,
      Filter.mem_of_superset (hV.mem_nhds hxV) hVsub⟩).symm

section PlaneGeometry
variable {S : SmoothManifold 2 .euclidean PuncturedPlane}
  (e : TangentIndex S) (he : ∀ p, p ∈ e.val.source)
  (hval : ∀ p : PuncturedPlane, (e.val p).val = p.val)

include e he hval in
private theorem smooth_radius (p : PuncturedPlane) :
    VectorSmoothAt S.smoothStructure.val (fun q : PuncturedPlane => radius q.val) p := by
  have h := chartCoordinate_smoothAt S e.val e.property p (he p)
  have h' := h.postcomp (SmoothManifolds.SphereTorus.contDiff_squareSum 2)
  have h'' : VectorSmoothAt S.smoothStructure.val
      (fun q : PuncturedPlane => squareSum q.val) p :=
    h'.congr (Eventually.of_forall (fun q => congrArg squareSum (hval q)))
  exact h''.postcompOn isOpen_Ioi (squareSum_pos p)
    (fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt)

/-- Divide the usual tangent coordinates by the radius to cancel dilation. -/
private noncomputable def planeFrame (p : PuncturedPlane) : TangentSpace S p ≃ₗ[ℝ] Plane :=
  (coord e p (he p)).trans (LinearEquiv.smulOfNeZero ℝ Plane (radius p.val)⁻¹
    (inv_ne_zero (radius_pos p).ne'))

private theorem planeFrame_apply (p : PuncturedPlane) (v : TangentSpace S p) :
    planeFrame e he p v = (radius p.val)⁻¹ • coord e p (he p) v := rfl

include hval in
private theorem planeFrame_smooth : IsSmoothFrame (planeFrame e he) := by
  intro i p hp
  let hf := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) S.smoothStructure.val
    S.smoothStructure.property.1
  have hJ := chartDerivative_smoothAt S S id hf i.val e.val i.property e.property p hp (he p)
  have hR := (smooth_radius e he hval p).postcompOn isOpen_Ioi (radius_pos p)
    (fun _ hx => (contDiffAt_inv ℝ (ne_of_gt (show 0 < _ from hx))).contDiffWithinAt)
  apply ((hR.prod hJ).postcomp (contDiff_fst.smul contDiff_snd)).congr
  filter_upwards [i.val.open_source.mem_nhds hp] with q hq
  ext v : 1
  change (radius q.val)⁻¹ • chartDerivative i.val e.val id q v = frameMatrix _ _ _ v
  rw [frameMatrix_apply _ _ _ hq, planeFrame_apply]
  obtain h := S.smoothStructure.property.1.2 i.val i.property e.val e.property
  have hj := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S S id hf q _
    (SmoothManifolds.differential_id S q) i.val e.val i.property e.property hq (he q)
    (coord i q hq) (coord e q (he q))
    ((tangentStructure S).fiberCoordinates.isCoordinates i.val i.property q hq)
    ((tangentStructure S).fiberCoordinates.isCoordinates e.val e.property q (he q))
    ((coord i q hq).symm v)
  simpa using congrArg ((radius q.val)⁻¹ • ·) hj.symm

include e he hval in
private theorem dilation_smooth (k : ℤ) : IsSmoothMap S S (dilation k) := by
  intro p
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 S.smoothStructure.property.1 (dilation k) p).mpr
  refine ⟨(continuous_subtype_val.const_smul ((2 : ℝ)^k)).subtype_mk _ |>.continuousAt,
    e.val, e.property, e.val, e.property, he p, he _, univ, isOpen_univ, mem_univ _,
    fun v : Plane => (2 : ℝ)^k • v, (contDiff_id.const_smul _).contDiffOn, ?_⟩
  exact Eventually.of_forall fun q => by dsimp only; rw [hval, hval]; rfl

include he hval in
private theorem dilation_jacobian (k : ℤ) (p : PuncturedPlane) :
    chartDerivative e.val e.val (dilation k) p =
      ((2 : ℝ)^k : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e.val _ p (he p)
  refine ⟨fun v : Plane => (2 : ℝ)^k • v, ?_, ?_⟩
  · exact (hasFDerivAt_id _).const_smul ((2 : ℝ)^k)
  · exact Eventually.of_forall fun q => by dsimp only; rw [hval, hval]; rfl

private theorem dilation_frame (k : ℤ) (p : PuncturedPlane) (v : TangentSpace S p) :
    planeFrame e he (dilation k p) (differential S S (dilation k)
      (dilation_smooth e he hval k) p v) = planeFrame e he p v := by
  rw [planeFrame_apply, planeFrame_apply]
  have hj := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S S _
    (dilation_smooth e he hval k) p _ (differential_spec S S _ (dilation_smooth e he hval k) p)
    e.val e.val e.property e.property (he p) (he _)
    (coord e p (he p)) (coord e _ (he _))
    ((tangentStructure S).fiberCoordinates.isCoordinates e.val e.property p (he p))
    ((tangentStructure S).fiberCoordinates.isCoordinates e.val e.property _ (he _)) v
  rw [hj, dilation_jacobian e he hval, smul_apply,
    ContinuousLinearMap.id_apply]
  have hk : 0 < (2 : ℝ)^k := zpow_pos (by norm_num) _
  change (radius ((2 : ℝ)^k • p.val))⁻¹ • _ = _
  rw [radius_smul _ hk.le, mul_inv, smul_smul]
  congr 1
  field_simp [hk.ne']

end PlaneGeometry

private theorem branch_right {b : OpenPartialHomeomorph PuncturedPlane Torus}
    (hb : EqOn b projectionValue b.source) {q : Torus} (hq : q ∈ b.target) :
    projectionValue (b.symm q) = q :=
  (hb (b.map_target hq)).symm.trans (b.right_inv hq)

private theorem covering_local (S : SmoothManifold 2 .euclidean PuncturedPlane)
    (T : SmoothManifold 2 .euclidean Torus)
    (h : IsSmoothCovering S T projectionValue) :
    IsLocalDiffeomorphism S T projectionValue := by
  refine ⟨h.2.1, fun x => ?_⟩
  obtain ⟨b, hx, hb⟩ := h.1.isLocalHomeomorph x
  have hb' : EqOn b projectionValue b.source := fun p _ => (congrFun hb p).symm
  have hq : projectionValue x ∈ b.target := hb' hx ▸ b.map_source hx
  refine ⟨b.symm, h.2.2 b hb' _ hq, ?_, ?_, ?_⟩
  · rw [← hb' hx, b.left_inv hx]
  · filter_upwards [b.open_source.mem_nhds hx] with p hp
    exact (congrArg b.symm (hb' hp).symm).trans (b.left_inv hp)
  · filter_upwards [b.open_target.mem_nhds hq] with q hq'
    exact branch_right hb' hq'

section Descent

variable {S : SmoothManifold 2 .euclidean PuncturedPlane}
  {T : SmoothManifold 2 .euclidean Torus}
  (e : TangentIndex S) (he : ∀ p, p ∈ e.val.source)
  (hval : ∀ p : PuncturedPlane, (e.val p).val = p.val)
  (hp : IsLocalDiffeomorphism S T projectionValue)

private noncomputable def liftFrame (x : PuncturedPlane) (q : Torus)
    (hx : projectionValue x = q) : TangentSpace T q ≃ₗ[ℝ] Plane := by
  subst q
  exact (localDiffeomorphismDifferential S T projectionValue hp x).symm.trans
    (planeFrame e he x)

private theorem liftFrame_projection (x : PuncturedPlane) (v : TangentSpace S x) :
    liftFrame e he hp x (projectionValue x) rfl
      (differential S T projectionValue hp.1 x v) = planeFrame e he x v := by
  exact congrArg (planeFrame e he x)
    ((localDiffeomorphismDifferential S T projectionValue hp x).symm_apply_apply v)

/-- The projection Jacobian acting on radius-normalized tangent coordinates. -/
private noncomputable def pushChart (d : TangentIndex T) (x : PuncturedPlane) :
    Plane →L[ℝ] Plane :=
  radius x.val • chartDerivative e.val d.val projectionValue x

private theorem pushChart_apply (d : TangentIndex T) (x : PuncturedPlane)
    (hx : projectionValue x ∈ d.val.source) (v : TangentSpace S x) :
    pushChart e d x (planeFrame e he x v) =
      coord d _ hx (differential S T projectionValue hp.1 x v) := by
  rw [pushChart, planeFrame_apply, smul_apply, map_smul, smul_smul,
    mul_inv_cancel₀ (radius_pos x).ne', one_smul]
  exact (SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S T _
    hp.1 x _ (differential_spec S T _ hp.1 x)
    e.val d.val e.property d.property (he x) hx (coord e x (he x)) (coord d _ hx)
    ((tangentStructure S).fiberCoordinates.isCoordinates e.val e.property x (he x))
    ((tangentStructure T).fiberCoordinates.isCoordinates d.val d.property _ hx) v).symm

include he hp in
private theorem pushChart_invertible (d : TangentIndex T) (x : PuncturedPlane)
    (hx : projectionValue x ∈ d.val.source) : (pushChart e d x).IsInvertible := by
  let D := localDiffeomorphismDifferential S T projectionValue hp x
  let L := ((planeFrame e he x).symm.trans (D.trans (coord d _ hx))).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  ext v : 1
  change coord d _ hx (D ((planeFrame e he x).symm v)) = pushChart e d x v
  have h := pushChart_apply e he hp d x hx ((planeFrame e he x).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem liftFrame_chart (d : TangentIndex T) (x : PuncturedPlane) (q : Torus)
    (hx : projectionValue x = q) (hq : q ∈ d.val.source) (v : TangentSpace T q) :
    liftFrame e he hp x q hx v = ContinuousLinearMap.inverse (pushChart e d x) (coord d q hq v) := by
  subst q
  symm
  apply (pushChart_invertible e he hp d x hq).inverse_apply_eq.mpr
  symm
  change pushChart e d x (planeFrame e he x
    ((localDiffeomorphismDifferential S T projectionValue hp x).symm v)) = coord d _ hq v
  rw [pushChart_apply e he hp d x hq]
  congr 1
  exact (localDiffeomorphismDifferential S T projectionValue hp x).apply_symm_apply v

private theorem projection_dilation (k : ℤ) :
    projectionValue ∘ dilation k = projectionValue := by
  funext p
  exact (Geo0702.Causal.DilationQuotient.fibers p (dilation k p)).mpr ⟨k, rfl⟩ |>.symm

include he hval hp in
private theorem pushChart_dilation (d : TangentIndex T) (k : ℤ) (x : PuncturedPlane)
    (hx : projectionValue x ∈ d.val.source) :
    pushChart e d (dilation k x) = pushChart e d x := by
  have hxs : projectionValue (dilation k x) ∈ d.val.source := by
    simpa only [← Function.comp_apply (f := projectionValue) (g := dilation k),
      projection_dilation] using hx
  have hd := dilation_smooth e he hval k
  have h := SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp)
    e.val e.val d.val (dilation k) projectionValue x (he x) (hd x).1
    ((hd x).2 e.val e.property e.val e.property (he x) (he _))
    ((hp.1 (dilation k x)).2 e.val e.property d.val d.property (he _) hxs)
  rw [projection_dilation, dilation_jacobian e he hval] at h
  change radius ((2 : ℝ)^k • x.val) • _ = _
  rw [radius_smul _ (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le, pushChart, h]
  ext v : 1
  simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    ContinuousLinearMap.id_apply, mul_smul]
  rw [smul_comm ((2 : ℝ)^k)]

include hval in
private theorem liftFrame_independent (q : Torus) (x y : PuncturedPlane)
    (hx : projectionValue x = q) (hy : projectionValue y = q) :
    liftFrame e he hp x q hx = liftFrame e he hp y q hy := by
  obtain ⟨k, hk⟩ := (Geo0702.Causal.DilationQuotient.fibers x y).mp (hx.trans hy.symm)
  have hy' : dilation k x = y := Subtype.ext hk.symm
  subst y
  obtain ⟨d, hd, hq⟩ := T.smoothStructure.property.1.1 q
  let i : TangentIndex T := ⟨d, hd⟩
  ext v : 1
  rw [liftFrame_chart e he hp i x q hx hq, liftFrame_chart e he hp i _ q hy hq,
    pushChart_dilation e he hval hp i k x (hx.symm ▸ hq)]

private noncomputable def quotientFrame (q : Torus) : TangentSpace T q ≃ₗ[ℝ] Plane :=
  liftFrame e he hp (Classical.choose (Geo0702.Causal.DilationQuotient.surjective_projection q))
    q (Classical.choose_spec (Geo0702.Causal.DilationQuotient.surjective_projection q))

include hval in
private theorem quotientFrame_eq (q : Torus) (x : PuncturedPlane) (hx : projectionValue x = q) :
    quotientFrame e he hp q = liftFrame e he hp x q hx :=
  liftFrame_independent e he hval hp q _ x _ hx

include hval in
private theorem quotientFrame_projection (x : PuncturedPlane) (v : TangentSpace S x) :
    quotientFrame e he hp (projectionValue x)
      (differential S T projectionValue hp.1 x v) = planeFrame e he x v := by
  rw [quotientFrame_eq e he hval hp _ x rfl, liftFrame_projection]

include he hp in
private theorem branch_chart (h : IsSmoothCovering S T projectionValue)
    (b : OpenPartialHomeomorph PuncturedPlane Torus) (hb : EqOn b projectionValue b.source)
    (d : TangentIndex T) (q : Torus) (hq : q ∈ b.target) (hd : q ∈ d.val.source) :
    ContinuousLinearMap.inverse (pushChart e d (b.symm q)) =
      (radius (b.symm q).val)⁻¹ • chartDerivative d.val e.val b.symm q := by
  have hr := branch_right hb hq
  have hds : projectionValue (b.symm q) ∈ d.val.source := by rwa [hr]
  have hbs := h.2.2 b hb q hq
  have hcomp := SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp)
    d.val e.val d.val b.symm projectionValue q hd hbs.1
    (hbs.2 d.val d.property e.val e.property hd (he _))
    ((hp.1 (b.symm q)).2 e.val e.property d.val d.property (he _) hds)
  have hcs := SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
    hbs (hp.1 (b.symm q))
  have heq : (projectionValue ∘ b.symm) =ᶠ[𝓝 q] id :=
    Filter.mem_of_superset (b.open_target.mem_nhds hq) fun _ h => branch_right hb h
  rw [chartDerivative_congr d.val d.val hd
      (hcs.2 d.val d.property d.val d.property hd hds) heq,
    SmoothManifolds.FiniteRegularity.chartDerivative_id d.val q hd] at hcomp
  ext v : 1
  apply (pushChart_invertible e he hp d _ hds).inverse_apply_eq.mpr
  symm
  rw [pushChart, smul_apply, smul_apply, map_smul,
    smul_smul, mul_inv_cancel₀ (radius_pos (b.symm q)).ne', one_smul]
  exact (congrArg (fun L : Plane →L[ℝ] Plane => L v) hcomp).symm

include hval in
private theorem quotientFrame_smooth (h : IsSmoothCovering S T projectionValue) :
    IsSmoothFrame (quotientFrame e he hp) := by
  intro d q hd
  obtain ⟨x, hx⟩ := Geo0702.Causal.DilationQuotient.surjective_projection q
  obtain ⟨b, hxb, hb⟩ := h.1.isLocalHomeomorph x
  have hb' : EqOn b projectionValue b.source := fun p _ => (congrFun hb p).symm
  have hq : q ∈ b.target := ((hb' hxb).trans hx) ▸ b.map_source hxb
  have hsm := h.2.2 b hb' q hq
  have hR := VectorSmoothAt.comp S.smoothStructure.property.1.1
    (smooth_radius e he hval (b.symm q)) hsm
  have hRinv := hR.postcompOn isOpen_Ioi (radius_pos (b.symm q))
    (fun _ hx => (contDiffAt_inv ℝ (ne_of_gt (show 0 < _ from hx))).contDiffWithinAt)
  have hJ := chartDerivative_smoothAt_of_smoothAt hsm d e hd (he _)
  apply ((hRinv.prod hJ).postcomp (contDiff_fst.smul contDiff_snd)).congr
  filter_upwards [d.val.open_source.mem_nhds hd, b.open_target.mem_nhds hq] with y hy hy'
  have hr := branch_right hb' hy'
  ext v : 1
  change ((radius (b.symm y).val)⁻¹ • chartDerivative d.val e.val b.symm y) v =
    frameMatrix _ _ _ v
  rw [← branch_chart e he hp h b hb' d y hy' hy, frameMatrix_apply _ _ _ hy,
    quotientFrame_eq e he hval hp y _ hr, liftFrame_chart e he hp d _ y hr hy,
    LinearEquiv.apply_symm_apply]

end Descent

private noncomputable def fiberCoordHomeomorph {M : Type} [TopologicalSpace M]
    (S : SmoothManifold 2 .euclidean M) (p : M) :
    @Homeomorph (TangentSpace S p) Plane (fiberTopology S p) inferInstance := by
  letI := fiberTopology S p
  let cover := S.smoothStructure.property.1.1 p
  let c := Classical.choose cover
  let hc := Classical.choose_spec cover
  let d := (tangentStructure S).fiberCoordinates.equiv c hc.1 p hc.2
  exact d.toEquiv.toHomeomorphOfIsInducing (show @Topology.IsInducing _ _
    (fiberTopology S p) _ d from ⟨rfl⟩)

private noncomputable def fiberHomeomorph {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {S : SmoothManifold 2 .euclidean M}
    {T : SmoothManifold 2 .euclidean N} {p : M} {q : N}
    (D : TangentSpace S p ≃ₗ[ℝ] TangentSpace T q) :
    @Homeomorph (TangentSpace S p) (TangentSpace T q)
      (fiberTopology S p) (fiberTopology T q) := by
  letI := fiberTopology S p
  letI := fiberTopology T q
  let a := fiberCoordHomeomorph S p
  let b := fiberCoordHomeomorph T q
  let aL := (tangentStructure S).fiberCoordinates.equiv
    (Classical.choose (S.smoothStructure.property.1.1 p))
    (Classical.choose_spec (S.smoothStructure.property.1.1 p)).1 p
    (Classical.choose_spec (S.smoothStructure.property.1.1 p)).2
  let bL := (tangentStructure T).fiberCoordinates.equiv
    (Classical.choose (T.smoothStructure.property.1.1 q))
    (Classical.choose_spec (T.smoothStructure.property.1.1 q)).1 q
    (Classical.choose_spec (T.smoothStructure.property.1.1 q)).2
  exact a.trans (((aL.symm.trans D).trans bL).toContinuousLinearEquiv.toHomeomorph.trans b.symm)

private theorem fiberHomeomorph_apply {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {S : SmoothManifold 2 .euclidean M}
    {T : SmoothManifold 2 .euclidean N} {p : M} {q : N}
    (D : TangentSpace S p ≃ₗ[ℝ] TangentSpace T q) (v : TangentSpace S p) :
    fiberHomeomorph D v = D v := by
  simp [fiberHomeomorph, fiberCoordHomeomorph]

private theorem orientation_transport {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold 2 .euclidean M} {T : SmoothManifold 2 .euclidean N}
    {g : LorentzMetric S} {g' : LorentzMetric T} {p : M} {q : N}
    (D : TangentSpace S p ≃ₗ[ℝ] TangentSpace T q)
    (X : TangentSpace S p) (hX : IsTimelike g.toPseudoMetric X)
    (o : TimeOrientation g) (o' : TimeOrientation g')
    (h₀ : o.future p = @connectedComponentIn _ (fiberTopology S p)
      {v | IsTimelike g.toPseudoMetric v} X)
    (h₁ : o'.future q = @connectedComponentIn _ (fiberTopology T q)
      {v | IsTimelike g'.toPseudoMetric v} (D X))
    (hform : ∀ v, g'.toPseudoMetric.form q (D v) (D v) = g.toPseudoMetric.form p v v)
    (v : TangentSpace S p) :
    (D v ∈ o'.future q ↔ v ∈ o.future p) ∧
    (D v ∈ o'.futureCausal q ↔ v ∈ o.futureCausal p) := by
  let := fiberTopology S p
  let := fiberTopology T q
  let H := fiberHomeomorph D
  let A := {v : TangentSpace S p | IsTimelike g.toPseudoMetric v}
  let B := {v : TangentSpace T q | IsTimelike g'.toPseudoMetric v}
  have happly (w : TangentSpace S p) : H w = D w := fiberHomeomorph_apply D w
  have hA (w : TangentSpace S p) : H w ∈ B ↔ w ∈ A := by
    change IsTimelike g'.toPseudoMetric (H w) ↔ IsTimelike g.toPseudoMetric w
    rw [happly]
    unfold IsTimelike
    rw [hform, ne_eq, map_eq_zero_iff D D.injective]
  have himage : H '' A = B := by
    ext w
    obtain ⟨x, rfl⟩ := H.surjective w
    simpa only [H.injective.mem_set_image] using (hA x).symm
  have himage' : H.symm '' B = A := by
    rw [← himage, Set.image_image]
    simp
  have hX' : H X ∈ B := (hA X).mpr hX
  have hmaps := H.continuous.continuousOn.mapsTo_connectedComponentIn (show X ∈ A from hX)
  have hmaps' := H.symm.continuous.continuousOn.mapsTo_connectedComponentIn hX'
  rw [himage] at hmaps
  rw [himage', H.symm_apply_apply] at hmaps'
  have hpre : H ⁻¹' o'.future q = o.future p := by
    rw [h₀, h₁, ← happly X]
    ext x
    exact ⟨fun hx => by simpa using hmaps' hx, fun hx => hmaps hx⟩
  constructor
  · simpa only [mem_preimage, happly] using Set.ext_iff.mp hpre v
  · have hc : H ⁻¹' o'.closedFuture q = o.closedFuture p := by
      change H ⁻¹' closure (o'.future q) = closure (o.future p)
      rw [H.preimage_closure, hpre]
    have hv := Set.ext_iff.mp hc v
    change (H v ∈ o'.closedFuture q ↔ v ∈ o.closedFuture p) at hv
    rw [happly] at hv
    simp only [TimeOrientation.futureCausal, Set.mem_sdiff, mem_singleton_iff,
      map_eq_zero_iff D D.injective, hv]

set_option maxHeartbeats 1200000 in
theorem metricDescent : MetricDescent := by
  obtain ⟨hc, hconn, _, E, h, S, C, T, hE, hS, hT, hcover, _⟩ :=
    Geo0702.Causal.DilationQuotient.quotientGeometry
  have hP : planeChart ∈ S.smoothStructure.val := by
    rw [hS]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ E.smoothStructure.property.1 _ h)
      (planeChart_mem hE)
  let e : TangentIndex S := ⟨planeChart, hP⟩
  have he (p : PuncturedPlane) : p ∈ e.val.source := by
    change p ∈ planeChart.source
    rw [planeChart_source]
    exact mem_univ p
  have hval (p : PuncturedPlane) : (e.val p).val = p.val := planeChart_val p
  let F := planeFrame e he
  have hF : IsSmoothFrame F := planeFrame_smooth e he hval
  let hp := covering_local S T hcover
  let G := quotientFrame e he hp
  have hG : IsSmoothFrame G := quotientFrame_smooth e he hval hp hcover
  let g := framedMetric F hF
  let g' := framedMetric G hG
  let X := timeField F
  let Y := timeField G
  have hX := timeField_smooth F hF
  have hY := timeField_smooth G hG
  obtain ⟨o, ho⟩ := Geo0702.Causal.ConeTopology.timeOrientationOfField X hX
    (timeField_timelike F hF)
  obtain ⟨o', ho'⟩ := Geo0702.Causal.ConeTopology.timeOrientationOfField Y hY
    (timeField_timelike G hG)
  refine ⟨hc, hconn, E, h, S, C, T, hE, hS, hT, e.val, e.property, he, hval,
    g, g', o, o', X, Y, ?_, ?_, ?_, hX, hY, ?_, hp, ?_⟩
  · intro p v w
    change crossPairing (F p v) (F p w) = planePairing p (coord e p (he p) v)
      (coord e p (he p) w)
    simp only [F, planeFrame_apply, crossPairing, LinearMap.mk₂_apply, planePairing,
      Pi.smul_apply, smul_eq_mul]
    have hr : (radius p.val)^2 = squareSum p.val := Real.sq_sqrt (squareSum_pos p).le
    rw [← hr]
    field_simp [(radius_pos p).ne']
  · intro p
    refine ⟨?_, ?_⟩
    · apply (LinearEquiv.smulOfNeZero ℝ Plane (radius p.val)⁻¹ (inv_ne_zero (radius_pos p).ne')).injective
      change F p (X p) = (radius p.val)⁻¹ • planeField p
      rw [show F p (X p) = ![1, -1] from (F p).apply_symm_apply _,
        planeField, smul_smul, inv_mul_cancel₀ (radius_pos p).ne', one_smul]
    · rw [ho]
      exact @mem_connectedComponentIn _ (fiberTopology S p) _ _ (timeField_timelike F hF p)
  · intro q
    rw [ho']
    exact @mem_connectedComponentIn _ (fiberTopology T q) _ _ (timeField_timelike G hG q)
  · intro k
    refine ⟨dilation_smooth e he hval k, fun p v w => ⟨?_, ?_⟩⟩
    · change crossPairing (F _ (differential S S _ _ _ v))
        (F _ (differential S S _ _ _ w)) = crossPairing (F p v) (F p w)
      rw [dilation_frame e he hval, dilation_frame e he hval]
    · apply (F (dilation k p)).injective
      change F _ (differential S S _ _ _ (X p)) = F _ (X _)
      rw [dilation_frame e he hval]
      exact ((F p).apply_symm_apply _).trans ((F (dilation k p)).apply_symm_apply _).symm
  · intro p v w
    let D := localDiffeomorphismDifferential S T projectionValue hp p
    have hD (z : TangentSpace S p) : G _ (D z) = F p z :=
      quotientFrame_projection e he hval hp p z
    have hDY : D (X p) = Y (projectionValue p) := by
      apply (G _).injective
      rw [hD]
      exact ((F p).apply_symm_apply _).trans ((G _).apply_symm_apply _).symm
    have hform (v w : TangentSpace S p) :
        g'.toPseudoMetric.form _ (D v) (D w) = g.toPseudoMetric.form p v w := by
      change crossPairing (G _ (D v)) (G _ (D w)) = _
      rw [hD, hD]
      rfl
    have hoD := orientation_transport D (X p) (timeField_timelike F hF p) o o'
      (ho p) (by rw [hDY]; exact ho' (projectionValue p)) (fun v => hform v v) v
    exact ⟨hform v w, hDY, hoD⟩

end Geo0702.Causal.CliftonMetric
