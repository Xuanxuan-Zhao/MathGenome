import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ALLARD
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SlopeOscillation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HolderGradient
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GraphResidual
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodTiltGraph

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SlopeOscillation
noncomputable section
open MeasureTheory Metric Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise
namespace A056.Varifold
namespace Allard
variable {N m q : ℕ}

private lemma regular (D : Disk m) (u : E m → E q) (hu : LipschitzWith 1 u)
    (α C : ℝ) (ha : 0 < α) (ha' : α < 1) (hc : 0 ≤ C)
    (osc : ∀ z ∈ D.domain, ∀ s : ℝ, 0 < s → s ≤ 1/1024 →
      (∫ y in ball z (s/2), ‖Disk.jacobian u y -
        (⨍ w in ball z (s/2), Disk.jacobian u w)‖ ^ 2) ≤ C * s ^ ((m : ℝ) + 2 * α)) :
    D.LocalHolder 1 α.toNNReal u := by
  have ha0 : 0 < α.toNNReal := Real.toNNReal_pos.mpr ha
  have ha1 : α.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha.le, NNReal.coe_one]
    exact ha'
  suffices h : ∃ v : E m → E q, v =ᵐ[D.measure] u ∧ D.LocalHolder 1 α.toNNReal v ∧
      Disk.jacobian v =ᵐ[D.measure] Disk.jacobian u ∧
      D.LocalHolder 0 α.toNNReal (Disk.jacobian v) ∧
      (ContinuousOn u D.domain → EqOn u v D.domain ∧ D.LocalHolder 1 α.toNNReal u ∧
        EqOn (Disk.jacobian u) (Disk.jacobian v) D.domain) from
    (h.choose_spec.2.2.2.2 hu.continuous.continuousOn).2.1
  apply holderGradient D u (Disk.jacobian u) _ ha0 ha1
  · intro K hK _
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
    exact MemLp.of_bound hu.continuous.aestronglyMeasurable b
      ((ae_restrict_mem hK.measurableSet).mono (fun {x} hx => hb x hx))
  · intro K hK _
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact MemLp.of_bound (GraphResidual.jacobian_meas u).aestronglyMeasurable _
      (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le (GraphResidual.jacobian_le hu x))
  · intro i j φ hφ
    have ho : IsOpen D.domain := isOpen_ball
    let ψ : TestFunction ⟨D.domain, ho⟩ ℝ ⊤ := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
    have hw := ((rademacherPart ho (show LocallyLipschitzOn D.domain u from
      fun _ _ => ⟨1, univ, univ_mem, hu.lipschitzOnWith⟩)).2.1 j i).2.2 ψ
    simp only [EuclideanSpace.basisFun_apply] at hw
    exact neg_eq_iff_eq_neg.mp hw.symm
  · intro B hB
    refine ⟨C * (2:ℝ) ^ ((m:ℝ) + 2 * α), 1/2048, by positivity, by norm_num, ?_⟩
    intro y hy r hr hr' _
    have h := osc y (hB (subset_closure hy)) (2*r) (by positivity) (by linarith)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.mul_rpow (by norm_num) hr.le, ← mul_assoc] at h
    rwa [Real.coe_toNNReal _ ha.le]

open Rescaling
local notation "D₁" => ball (0 : E N) 1
local notation "IdE" => LinearIsometryEquiv.refl ℝ (E N)

private lemma tilt_eq (a : E N) {r : ℝ} (hr : 0 < r)
    (V : Varifold (ball a r) m) (B : Varifold D₁ m) (P : G N m)
    (i : D₁ ⊆ forward a r IdE '' ball a r)
    (hb : B.val = (V.push (simDiff a r IdE hr V.property.1)).comap
      (fun z : GrassmannBundle D₁ m => (inclusion i z.1,z.2))) :
    B.tilt P 0 1 = V.tilt P a r := by
  let L := simDiff a r IdE hr V.property.1
  let k := fun z : GrassmannBundle D₁ m => (inclusion i z.1,z.2)
  have hk : MeasurableEmbedding k :=
    ((IsOpenEmbedding.of_comp (inclusion i) L.property.2.1.isOpenEmbedding_subtypeVal
      B.property.1.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).measurableEmbedding
  have sur : Function.Surjective k := by
    rintro ⟨⟨_,x,hx,rfl⟩,S⟩
    exact ⟨(⟨_,(Good.forward_ball a x hr).mpr hx⟩,S),rfl⟩
  let g := fun z : GrassmannBundle (forward a r IdE '' ball a r) m =>
    ENNReal.ofReal (projectionGapSq z.2 P)
  have hg : Measurable g := ((continuous_projectionGapSq P).comp continuous_snd).measurable.ennreal_ofReal
  have he (z : GrassmannBundle (ball a r) m) : g (bundleMap L z) =
      ENNReal.ofReal (projectionGapSq z.2 P) := by
    have eq : (bundleMap L z).2 = z.2 :=
      Subtype.ext (ContinuousLinearMap.ext fun v => Rescaling.proj a r IdE hr z.1 z.2 v)
    simp only [g,eq]
  unfold tilt
  rw [show {z : GrassmannBundle D₁ m | z.1.val ∈ D₁} = univ from
        eq_univ_of_forall fun z => z.1.property,
      show {z : GrassmannBundle (ball a r) m | z.1.val ∈ ball a r} = univ from
        eq_univ_of_forall fun z => z.1.property,
      Measure.restrict_univ, Measure.restrict_univ, ENNReal.ofReal_one, one_pow, div_one]
  change (∫⁻ z, g (k z) ∂B.val) = _
  rw [← hk.lintegral_map,hb,hk.map_comap,sur.range_eq,Measure.restrict_univ,push_eq,
    lintegral_smul_measure,lintegral_map hg (GrassmannPush.bundle_continuous L).1.measurable,
    ENNReal.ofReal_pow (inv_pos.mpr hr).le,ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,
    div_eq_mul_inv,mul_comm]
  simp only [he,smul_eq_mul]

private lemma haus (a : E N) {r : ℝ} (hr : 0 < r) (s : Set (E N)) :
    H m (forward a r IdE '' s) = ENNReal.ofReal (r⁻¹ ^ m) * H m s := by
  have e : forward a r IdE '' s =
      (r⁻¹ • ·) '' (IsometryEquiv.vaddConst a).symm '' s := by
    rw [image_image]
    rfl
  rw [e,H,Measure.smul_apply,Measure.smul_apply,Set.image_smul,
    Measure.hausdorffMeasure_smul₀ (by positivity) (inv_pos.mpr hr).ne',
    IsometryEquiv.hausdorffMeasure_image,NNReal.rpow_natCast,ENNReal.smul_def,
    ENNReal.coe_pow,ENNReal.ofReal_pow (inv_pos.mpr hr).le]
  have e' : (↑‖r⁻¹‖₊ : ℝ≥0∞) = ENNReal.ofReal r⁻¹ := by
    change ‖r⁻¹‖ₑ = _
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  rw [e']
  simp only [smul_eq_mul]
  ac_rfl

private lemma scaled_ball (a x : E N) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    forward a r IdE x ∈ ball 0 s ↔ x ∈ ball a (s*r) := by
  change r⁻¹ • (x-a) ∈ ball (0 : E N) s ↔ _
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr,mem_ball,dist_eq_norm,mul_comm s]

private lemma normalize (a : E N) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hm : 1 ≤ m) (hn : m < N) (P : G N m) (V : Varifold (ball a r) m)
    (F : ↥(ball a r) → E N) (hi : V.IsIntegral) (hf : V.HasBoundedMeanCurvature F)
    (hx : a ∈ V.relativeSupport)
    (hmass : V.ballMass a r ≤ (ω m + ENNReal.ofReal ε) * ENNReal.ofReal r ^ m)
    (hc : ENNReal.ofReal r * V.curvatureBound F ≤ ENNReal.ofReal ε)
    (ht : V.tilt P a r ≤ ENNReal.ofReal ε) :
    ∃ (B : Varifold D₁ m) (K : ↥D₁ → E N), B.UnitScale P K ε ∧
      B.relativeSupport = forward a r IdE '' V.relativeSupport ∧
      ∀ s : Set (E N), MeasurableSet s →
        B.ambientWeight (forward a r IdE '' s) =
          ENNReal.ofReal (r⁻¹ ^ m) * V.ambientWeight s := by
  have i : D₁ ⊆ forward a r IdE '' ball a r := by
    intro y hy
    refine ⟨back a r IdE y,(Good.forward_ball _ _ hr).mp ?_,right a r IdE hr y⟩
    rwa [right a r IdE hr]
  obtain ⟨L,hL,h⟩ := transform V a r hr IdE
  have eq : L = simDiff a r IdE hr V.property.1 := Subtype.ext hL
  subst L
  obtain ⟨B,j,hb,hj,hw,hM,_,_,_,hcur,hnorm⟩ := h D₁ isOpen_ball i
  have ej : MeasurableEmbedding j := by
    apply IsOpenEmbedding.measurableEmbedding
    apply IsOpenEmbedding.of_comp j V.property.1.isOpenEmbedding_subtypeVal
    rw [show Subtype.val ∘ j = (simHomeo a r IdE hr).symm ∘ (Subtype.val : ↥D₁ → E N) from funext hj]
    exact (simHomeo a r IdE hr).symm.isOpenEmbedding.comp B.property.1.isOpenEmbedding_subtypeVal
  have hjf (y : ↥D₁) : forward a r IdE (j y).val = y.val := by
    rw [hj,right a r IdE hr]
  have hsur : Function.Surjective j := by
    intro x
    exact ⟨⟨_,(Good.forward_ball a x.val hr).mpr x.property⟩,
      Subtype.ext ((hj _).trans (left a r IdE hr _))⟩
  have supp : B.relativeSupport = forward a r IdE '' V.relativeSupport := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [hM] at hy
      exact ⟨_,⟨j y,hy,rfl⟩,hjf y⟩
    · rintro ⟨_,⟨x,hx',rfl⟩,rfl⟩
      obtain ⟨y,rfl⟩ := hsur x
      exact ⟨y,by rwa [hM,mem_preimage],(hjf y).symm⟩
  let K := fun y => r • IdE (F (j y))
  have small : B.curvatureBound K ≤ ENNReal.ofReal ε := by
    have norm := hnorm F univ ∞ MeasurableSet.univ ENNReal.top_ne_zero
    simp only [image_univ,hsur.range_eq,Measure.restrict_univ,ENNReal.toReal_top,
      div_zero,sub_zero,Real.rpow_one] at norm
    exact norm.le.trans hc
  refine ⟨B,K,⟨hm,hn,he.le,?_,?_,⟨hcur F hf.1,small.trans_lt ENNReal.ofReal_lt_top⟩,?_,small,(tilt_eq a hr V B P i hb).le.trans ht⟩,supp,?_⟩
  · obtain ⟨S,θ,T,hp,_⟩ := id hi
    obtain ⟨A,ha',_,_,hA⟩ := RectifiablePush.push hm hp (simDiff a r IdE hr V.property.1)
    exact Good.cutIntegral i A B (by rwa [ha']) (hA hi)
  · rw [supp]
    exact ⟨a,hx,by simp [forward,η]⟩
  · rw [← PlaneLimit.total,hw,Measure.smul_apply,ej.comap_apply,image_univ,hsur.range_eq,
      smul_eq_mul,ENNReal.ofReal_pow (inv_pos.mpr hr).le,ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,
      mul_comm,← div_eq_mul_inv,ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    unfold ballMass ambientWeight at hmass
    rwa [Measure.map_apply measurable_subtype_coe measurableSet_ball,
      show (Subtype.val : ↥(ball a r) → E N) ⁻¹' ball a r = univ from
        eq_univ_of_forall fun x => x.property] at hmass
  · intro s hs
    have em : MeasurableEmbedding (forward a r IdE) := (simHomeo a r IdE hr).measurableEmbedding
    unfold ambientWeight
    rw [Measure.map_apply measurable_subtype_coe (em.measurableSet_image.mpr hs),
      Measure.map_apply measurable_subtype_coe hs,hw,Measure.smul_apply,ej.comap_apply,smul_eq_mul]
    congr 2
    ext x
    obtain ⟨y,rfl⟩ := hsur x
    rw [ej.injective.mem_set_image,mem_preimage,← hjf y,em.injective.mem_set_image]
    rfl

private lemma weight (a : E N) {r : ℝ} (hr : 0 < r)
    (V : Varifold (ball a r) m) (B : Varifold D₁ m)
    (supp : B.relativeSupport = forward a r IdE '' V.relativeSupport)
    (mass : ∀ s : Set (E N), MeasurableSet s →
        B.ambientWeight (forward a r IdE '' s) =
          ENNReal.ofReal (r⁻¹ ^ m) * V.ambientWeight s)
    (unit : B.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (B.relativeSupport ∩ ball 0 (1/128))) :
    V.ambientWeight.restrict (ball a (1/4096*r)) =
      (H m).restrict (V.relativeSupport ∩ ball a (1/4096*r)) := by
  have em : MeasurableEmbedding (forward a r IdE) := (simHomeo a r IdE hr).measurableEmbedding
  ext s hs
  let t := s ∩ ball a (1/4096*r)
  have htm : MeasurableSet t := hs.inter measurableSet_ball
  have sub : forward a r IdE '' t ⊆ ball 0 (1/128) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ball_subset_ball (by norm_num : (1:ℝ)/4096 ≤ 1/128)
      ((scaled_ball a x hr _).mpr hx.2)
  have h := congrArg (fun μ : Measure (E N) => μ (forward a r IdE '' t)) unit
  rw [Measure.restrict_apply (em.measurableSet_image.mpr htm),
    Measure.restrict_apply (em.measurableSet_image.mpr htm),inter_eq_left.mpr sub,
    inter_left_comm,inter_eq_left.mpr sub,inter_comm,supp,← image_inter em.injective,
    mass t htm,haus a hr] at h
  have he := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr
    (pow_pos (inv_pos.mpr hr) m)).ne' ENNReal.ofReal_ne_top).mp h
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,inter_left_comm,
    inter_comm V.relativeSupport]
  exact he

private lemma graph_eq (a : E N) {r : ℝ} (hr : 0 < r)
    (V : Varifold (ball a r) m) (B : Varifold D₁ m)
    (supp : B.relativeSupport = forward a r IdE '' V.relativeSupport)
    (P : G N m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m))
    (f : planeSubspace P → ↥(planeSubspace P)ᗮ)
    (hsub : B.relativeSupport ∩ ball 0 (1/128) ⊆
          GraphTrace.graph (planeSubspace P) f '' planeDisk P (1/128))
    (hfull : GraphTrace.graph (planeSubspace P) f '' planeDisk P ((1/128)/8) ⊆
          B.relativeSupport ∩ ball 0 (1/128)) :
    V.relativeSupport ∩ ball a (1/4096*r) =
        (fun y => r • ((I y).val + (J.symm (J (f (I y)))).val) + a) ''
          ball 0 (1/2048) ∩ ball a (1/4096*r) := by
  simp only [LinearIsometryEquiv.symm_apply_apply]
  have hinj : Function.Injective (forward a r IdE) := (simHomeo a r IdE hr).injective
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    have hz := (scaled_ball a x hr _).mpr hb
    obtain ⟨z,_,he⟩ := hsub ⟨by rw [supp]; exact mem_image_of_mem _ hx,
      ball_subset_ball (by norm_num : (1:ℝ)/4096 ≤ 1/128) hz⟩
    have hn := (planeSubspace P).norm_orthogonalProjectionOnto_apply_le
      (GraphTrace.graph (planeSubspace P) f z)
    rw [← he,mem_ball,dist_zero_right] at hz
    simp only [GraphTrace.graph,map_add,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (f z).property,add_zero] at hn
    refine ⟨⟨I.symm z,?_,?_⟩,hb⟩
    · rw [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]
      exact (hn.trans_lt hz).trans (by norm_num)
    · simp only [LinearIsometryEquiv.apply_symm_apply]
      exact (congrArg (back a r IdE) he).trans (left a r IdE hr x)
  · rintro ⟨⟨y,hy,rfl⟩,hb⟩
    have hy' : I y ∈ planeDisk P ((1/128)/8) := by
      rw [planeDisk,mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]
      rw [mem_ball,dist_zero_right] at hy
      exact hy.trans (by norm_num)
    have h := (hfull (mem_image_of_mem _ hy')).1
    rw [supp] at h
    refine ⟨hinj.mem_set_image.mp ?_,hb⟩
    change forward a r IdE (back a r IdE (GraphTrace.graph (planeSubspace P) f (I y))) ∈ _
    rwa [right a r IdE hr]

end Allard

theorem allard_conditional (oscillation : SlopeOscillationSpec.slopeOscillation) :
    AllardSpec.allard := by
  intro N m hm hn
  obtain ⟨ε,α,C,he,ha,ha',hc,h⟩ := oscillation hm hn
  refine ⟨ε,1/4096,α.toNNReal,he,by norm_num,by norm_num,Real.toNNReal_pos.mpr ha,?_,?_⟩
  · rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ ha.le,NNReal.coe_one]
    exact ha'
  intro a R hr P V F hi hf hx hmass hcur ht
  obtain ⟨B,K,hu,supp,mass⟩ := Allard.normalize a hr he hm hn P V F hi hf hx hmass hcur ht
  obtain ⟨unit,_,f,hl,hzero,hsub,hfull,osc⟩ := h ε le_rfl P B K hu
  have hp : Module.finrank ℝ (planeSubspace P) = m := P.property.2
  have hp' : Module.finrank ℝ ↥(planeSubspace P)ᗮ = N-m := by
    have hsum := (planeSubspace P).finrank_add_finrank_orthogonal
    rw [hp, finrank_euclideanSpace_fin] at hsum
    omega
  let I : E m ≃ₗᵢ[ℝ] planeSubspace P :=
    ((stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hp)).repr.symm
  let J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m) :=
    ((stdOrthonormalBasis ℝ ↥(planeSubspace P)ᗮ).reindex (finCongr hp')).repr
  let D : Disk m := ⟨hm,0,1/2048,by norm_num⟩
  let u := fun y => J (f (I y))
  have lip : LipschitzWith 1 u := by
    simpa only [one_mul,mul_one] using! J.isometry.lipschitzWith.comp (hl.comp I.isometry.lipschitzWith)
  exact ⟨Allard.weight a hr V B supp mass unit,D,I,J,u,rfl,by norm_num [D],
    by simp [u,hzero],Allard.regular D u lip α (C*ε) ha ha' (by positivity) (osc I J),
    Allard.graph_eq a hr V B supp P I J f hsub hfull⟩

end A056.Varifold

theorem _root_.«A056».«Varifold».«allard» : _root_.«A056».«Varifold».«AllardSpec».«allard» :=
  @_root_.«A056».«Varifold».«allard_conditional» (@_root_.«A056».«Varifold».«slopeOscillation»)
