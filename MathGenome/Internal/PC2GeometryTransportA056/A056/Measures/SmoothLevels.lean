import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothLevels
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_COAREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace A056.SmoothLevels
variable {n : ℕ} {U : Set (E n)} {v : E n → ℝ}

def axis : ℝ ≃ₗᵢ[ℝ] E 1 :=
  ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by simp : Module.finrank ℝ ℝ = 1))).repr

lemma jac {x : E n} (hv : DifferentiableAt ℝ v x) :
    rowJacobianAt (axis ∘ v) x = ‖gradient v x‖ := by
  let A := (axis.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ v x)).toLinearMap
  have ha (t : ℝ) : LinearMap.adjoint A (axis t) = t • gradient v x := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, real_inner_smul_left, inner_gradient_left]
    change ⟪axis t, axis (fderiv ℝ v x y)⟫ = _
    rw [axis.inner_map_map, Real.inner_apply, mul_comm]
  have he : A.comp (LinearMap.adjoint A) = ‖gradient v x‖ ^ 2 • LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := axis.surjective z
    rw [LinearMap.comp_apply, ha, map_smul]
    change t • axis (fderiv ℝ v x (gradient v x)) = ‖gradient v x‖ ^ 2 • axis t
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq, ← map_smul, ← map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have hd := axis.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hv.hasFDerivAt
  change HasFDerivAt (axis ∘ v) _ x at hd
  rw [rowJacobianAt, if_pos hd.differentiableAt, hd.fderiv]
  change Real.sqrt (LinearMap.det (A.comp (LinearMap.adjoint A))) = _
  rw [he, LinearMap.det_smul]
  simp [E, Real.sqrt_sq (norm_nonneg _)]

lemma lip (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    LocallyLipschitzOn U (axis ∘ v) := by
  intro x hx
  obtain ⟨K,t,ht,hl⟩ := ((axis.contDiff.contDiffAt).comp x
    ((hv.contDiffAt (ho.mem_nhds hx)).of_le (by simp))).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩

lemma gradCont (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    ContinuousOn (gradient v) U :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen ho (by simp))


lemma levelMass (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {B : Set (E n)} (hB : MeasurableSet B) :
    let m := fun t : ℝ => H (↑(n-1) : ℝ) (B ∩ fiber U v t)
    AEMeasurable m volume ∧
    (∫⁻ t, m t) = ∫⁻ x in U, B.indicator (fun _ => (1 : ℝ≥0∞)) x *
      ENNReal.ofReal ‖gradient v x‖ ∂euclideanVolume n := by
  let w := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator hB
  have hl := lip ho hv
  let F := sliceLIntegral (↑(n-1) : ℝ) U (axis ∘ v) w
  have hm : AEMeasurable F volume :=
    ((coarea (by decide : 1 ≤ 1) hn ho hl).1 w hw.aemeasurable).2.1
  have he : (fun t => H (↑(n-1) : ℝ) (B ∩ fiber U v t)) = F ∘ axis := by
    funext t
    have hf : fiber U (axis ∘ v) (axis t) = fiber U v t := by
      ext x
      simp [fiber, axis.injective.eq_iff]
    simp only [Function.comp_apply,F,sliceLIntegral,w,hf,lintegral_indicator_const hB,
      one_mul, Measure.restrict_apply hB]
  dsimp only
  rw [he]
  refine ⟨(axis.measurePreserving.aemeasurable_comp_iff
    axis.toHomeomorph.measurableEmbedding).mpr hm, ?_⟩
  change (∫⁻ t, F (axis t)) = _
  rw [axis.measurePreserving.lintegral_comp_emb axis.toHomeomorph.measurableEmbedding]
  refine (coarea_lintegral (by decide : 1 ≤ 1) hn ho hl hw.aemeasurable).symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [rowJacobianAtENNReal, jac ((hv.differentiableOn (by simp)).differentiableAt
    (ho.mem_nhds hx))]

lemma critical (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    ∀ᵐ t : ℝ ∂volume, H (↑(n-1) : ℝ) {x ∈ U | v x = t ∧ gradient v x = 0} = 0 := by
  let B := U \ (U ∩ gradient v ⁻¹' ({0}ᶜ : Set (E n)))
  have hB : MeasurableSet B := ho.measurableSet.diff
    ((gradCont ho hv).isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet
  obtain ⟨hm,he⟩ := levelMass hn ho hv hB
  have hz : (∫⁻ t, H (↑(n-1) : ℝ) (B ∩ fiber U v t)) = 0 := by
    rw [he]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    by_cases hg : gradient v x = 0 <;> simp [B,indicator,hx,hg]
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz] with t ht
  have eq : {x ∈ U | v x = t ∧ gradient v x = 0} = B ∩ fiber U v t := by
    ext x
    simp [B,fiber]
    tauto
  rw [eq]
  exact ht


def regular (U : Set (E n)) (v : E n → ℝ) (t : ℝ) :=
  {x ∈ U | v x = t ∧ gradient v x ≠ 0}

lemma regularMass (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    let m := fun t : ℝ => H (↑(n-1) : ℝ) (regular U v t)
    AEMeasurable m volume ∧
    (∫⁻ t, m t) = ∫⁻ x in U, ENNReal.ofReal ‖gradient v x‖ ∂euclideanVolume n := by
  let B := U ∩ gradient v ⁻¹' ({0}ᶜ : Set (E n))
  have hB : MeasurableSet B :=
    ((gradCont ho hv).isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet
  have he (t : ℝ) : regular U v t = B ∩ fiber U v t := by
    ext x
    simp [regular,B,fiber]
    tauto
  simp only [he]
  obtain ⟨hm,hi⟩ := levelMass hn ho hv hB
  refine ⟨hm, hi.trans (lintegral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  by_cases hg : gradient v x = 0 <;> simp [B,indicator,hx,hg]

lemma regularMeas (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (t : ℝ) :
    MeasurableSet (regular U v t) := by
  have he : regular U v t = (U ∩ gradient v ⁻¹' ({0}ᶜ : Set (E n))) \
      (U ∩ v ⁻¹' ({t}ᶜ : Set ℝ)) := by
    ext x
    simp [regular]
    tauto
  rw [he]
  exact ((gradCont ho hv).isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet.diff
    (hv.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet

def normal (v : E n → ℝ) (x : E n) := ‖gradient v x‖⁻¹ • gradient v x

lemma assemble (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (t : ℝ)
    (hf : H (↑(n-1) : ℝ) (regular U v t) < ⊤)
    (ht : ∀ X, IsBVTest U X →
      (∫ x in regular U v t, ⟪X x, normal v x⟫ ∂H (↑(n-1) : ℝ)) =
        distributionalGradient U (characteristic (superlevel U v t)) X) :
    perimeter (superlevel U v t) U = H (↑(n-1) : ℝ) (regular U v t) ∧
    ∃ D : LocalVectorMeasure U (E n),
      RepresentsGradient U (characteristic (superlevel U v t)) D ∧
      D.variation.map Subtype.val = (H (↑(n-1) : ℝ)).restrict (regular U v t) ∧
      ∀ W : RCOpen U, D.val W = (D.variation.restrict W.val).withDensityᵥ
        (fun x : U => normal v x.val) := by
  let μ := (H (↑(n-1) : ℝ)).restrict (regular U v t)
  let ν := μ.comap (Subtype.val : U → E n)
  have emb := MeasurableEmbedding.subtype_coe ho.measurableSet
  have he : ν.map Subtype.val = μ := by
    rw [show ν = _ from rfl, emb.map_comap, Subtype.range_coe]
    have hs : regular U v t ⊆ U := fun _ hx => hx.1
    unfold μ
    rw [Measure.restrict_restrict ho.measurableSet, inter_eq_right.mpr hs]
  have hm : ν univ = H (↑(n-1) : ℝ) (regular U v t) := by
    simpa [μ, Measure.map_apply measurable_subtype_coe] using congrArg (fun m : Measure (E n) => m univ) he
  haveI : IsFiniteMeasure ν := ⟨hm.symm ▸ hf⟩
  haveI := ho.locallyCompactSpace
  have hr : IsRadon ν := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hg := (continuousOn_iff_continuous_domRestrict.mp (gradCont ho hv)).measurable
  have ha : Measurable (fun x : U => normal v x.val) := hg.norm.inv.smul hg
  have hb : ∀ᵐ x : U ∂ν, ‖normal v x.val‖ = 1 := by
    have h : ∀ᵐ x ∂ν.map Subtype.val, x ∈ regular U v t := by
      rw [he]
      exact ae_restrict_mem (regularMeas ho hv t)
    filter_upwards [emb.ae_map_iff.mp h] with x hx
    rw [normal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2.2)]
  obtain ⟨D,hD,hp⟩ := BV.unitDensity ho hr ha hb
  rw [← hD] at hp hb he hm
  have hL : L1Loc U (characteristic (superlevel U v t)) := by
    have hs : MeasurableSet (superlevel U v t) :=
      (hv.continuousOn.isOpen_inter_preimage ho (isOpen_Ioi (a := t))).measurableSet
    exact fun K hK _ => (integrableOn_const hK.measure_lt_top.ne).indicator hs
  have hrep : RepresentsGradient U (characteristic (superlevel U v t)) D := by
    refine ⟨hL, fun X hX W hW => ?_⟩
    have hs : tsupport (BV.testOf ho hX).val ⊆ W.val :=
      (BV.suppEq ho X).symm ▸ hW
    refine (BV.polarPair ha hb hp (BV.testOf ho hX).val W hs).trans ?_
    rw [← ht X hX]
    change _ = ∫ x, ⟪X x, normal v x⟫ ∂μ
    rw [← he, emb.integral_map]
    rfl
  refine ⟨?_, D,hrep,he,hp⟩
  unfold perimeter
  rw [BV.massEq ho hL hrep ha hb hp ho (Subset.refl U), Subtype.coe_preimage_self]
  exact hm


lemma finish (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hi : IntegrableOn (gradient v) U (euclideanVolume n))
    (ht : ∀ᵐ t : ℝ ∂volume, ∀ X, IsBVTest U X →
      (∫ x in regular U v t, ⟪X x, normal v x⟫ ∂H (↑(n-1) : ℝ)) =
        distributionalGradient U (characteristic (superlevel U v t)) X) :
    (∀ᵐ t : ℝ ∂volume,
      H (↑(n-1) : ℝ) {x ∈ U | v x = t ∧ gradient v x = 0} = 0 ∧
      perimeter (superlevel U v t) U = H (↑(n-1) : ℝ) (regular U v t) ∧
      H (↑(n-1) : ℝ) (regular U v t) < ⊤ ∧
      ∃ D : LocalVectorMeasure U (E n),
        RepresentsGradient U (characteristic (superlevel U v t)) D ∧
        D.variation.map Subtype.val = (H (↑(n-1) : ℝ)).restrict (regular U v t) ∧
        ∀ W : RCOpen U, D.val W = (D.variation.restrict W.val).withDensityᵥ
          (fun x : U => normal v x.val)) ∧
    (∫⁻ t : ℝ, perimeter (superlevel U v t) U) =
      ∫⁻ x in U, ENNReal.ofReal ‖gradient v x‖ ∂euclideanVolume n := by
  obtain ⟨hm,he⟩ := regularMass hn ho hv
  have hf := ae_lt_top' hm (he.trans_lt (by
    simp only [ofReal_norm_eq_enorm]
    exact hi.2)).ne
  constructor
  · filter_upwards [hf,ht,critical hn ho hv] with t hft htt hct
    obtain ⟨hp,hD⟩ := assemble ho hv t hft htt
    exact ⟨hct,hp,hft,hD⟩
  · refine (lintegral_congr_ae ?_).trans he
    filter_upwards [hf,ht] with t hft htt
    exact (assemble ho hv t hft htt).1


def pairing (U : Set (E n)) (v : E n → ℝ) (t : ℝ) (X : E n → E n) : Prop :=
  (∫ x in regular U v t, ⟪X x, normal v x⟫ ∂H (↑(n-1) : ℝ)) =
    distributionalGradient U (characteristic (superlevel U v t)) X

lemma normNormal (v : E n → ℝ) (x : E n) : ‖normal v x‖ ≤ 1 := by
  by_cases h : gradient v x = 0
  · simp [normal,h]
  · rw [normal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

set_option maxHeartbeats 700000 in
lemma simultaneous (hn : 1 ≤ n) (ho : IsOpen U) (hc : IsCompact (closure U))
    (hv : ContDiffOn ℝ ∞ v U) (hi : IntegrableOn (gradient v) U (euclideanVolume n))
    (ht : ∀ X, IsBVTest U X → ∀ᵐ t : ℝ ∂volume, pairing U v t X) :
    ∀ᵐ t : ℝ ∂volume, ∀ X, IsBVTest U X → pairing U v t X := by
  letI : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hc
  let J (X : {X // IsBVTest U X}) : C(↥(closure U), E n × ℝ) :=
    ⟨fun x => (X.val x, divergence X.val x),
      (X.property.1.continuous.prodMk (BV.divCont X.property.1)).comp continuous_subtype_val⟩
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense (range J)
  choose Y hY using fun z : range J => z.property
  have hall : ∀ᵐ t : ℝ ∂volume, ∀ z ∈ S, pairing U v t (Y z).val :=
    (ae_ball_iff hs).mpr fun z _ => ht _ (Y z).property
  obtain ⟨hm,he⟩ := regularMass hn ho hv
  have hf := ae_lt_top' hm (he.trans_lt (by simp only [ofReal_norm_eq_enorm]; exact hi.2)).ne
  filter_upwards [hall,hf] with t hS hft
  intro X hX
  let z : range J := ⟨J ⟨X,hX⟩,⟨⟨X,hX⟩,rfl⟩⟩
  obtain ⟨u,hu,htend⟩ := mem_closure_iff_seq_limit.mp (hd z)
  let F (i : ℕ) := (Y (u i)).val
  have hF (i : ℕ) : IsBVTest U (F i) := (Y (u i)).property
  have hvu : Tendsto (fun i => (u i).val) atTop (𝓝 z.val) := continuous_subtype_val.continuousAt.tendsto.comp htend
  have pt (x : E n) (hx : x ∈ U) :
      Tendsto (fun i => (F i x, divergence (F i) x)) atTop (𝓝 (X x, divergence X x)) := by
    have Hc : Continuous (fun f : C(↥(closure U), E n × ℝ) => f ⟨x,subset_closure hx⟩) := continuous_eval_const _
    have h := Hc.continuousAt.tendsto.comp hvu
    simp only [Function.comp_def, ← fun i => hY (u i)] at h
    exact h
  have b : ∀ᶠ i in atTop, ∀ x ∈ U, ‖(F i x, divergence (F i) x)‖ ≤ ‖z.val‖ + 1 := by
    filter_upwards [(hvu.norm).eventually
      (gt_mem_nhds (lt_add_one ‖z.val‖))] with i hi'
    intro x hx
    have h := (u i).val.norm_coe_le_norm (⟨x,subset_closure hx⟩ : closure U)
    rw [← hY] at h
    exact h.trans (by rw [hY]; exact le_of_lt hi')
  haveI : IsFiniteMeasure ((H (↑(n-1) : ℝ)).restrict (regular U v t)) :=
    isFiniteMeasure_restrict.mpr hft.ne
  haveI : IsFiniteMeasure ((euclideanVolume n).restrict U) :=
    isFiniteMeasure_restrict.mpr (measure_mono subset_closure |>.trans_lt hc.measure_lt_top).ne
  let a := characteristic (superlevel U v t)
  have ha : Measurable a := measurable_const.indicator
    (hv.continuousOn.isOpen_inter_preimage ho (isOpen_Ioi (a := t))).measurableSet
  have L : Tendsto (fun i => ∫ x in regular U v t, ⟪F i x, normal v x⟫ ∂H (↑(n-1) : ℝ))
      atTop (𝓝 (∫ x in regular U v t, ⟪X x, normal v x⟫ ∂H (↑(n-1) : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖z.val‖ + 1)
      (.of_forall fun i => ?_) ?_ (integrable_const _) ?_
    · have h := ((gradCont ho hv).mono (show regular U v t ⊆ U from fun _ hx => hx.1)).aestronglyMeasurable
        (regularMeas ho hv t) (μ := H (↑(n-1) : ℝ))
      have hN : AEMeasurable (normal v) ((H (↑(n-1) : ℝ)).restrict (regular U v t)) := h.aemeasurable.norm.inv.smul h.aemeasurable
      exact ((hF i).1.continuous.aemeasurable.inner hN).aestronglyMeasurable
    · filter_upwards [b] with i bi
      filter_upwards [ae_restrict_mem (regularMeas ho hv t)] with x hx
      exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (normNormal v x)).trans
        ((le_max_left _ _).trans (bi x hx.1)))
    · filter_upwards [ae_restrict_mem (regularMeas ho hv t)] with x hx
      have p : Tendsto (fun i => F i x) atTop (𝓝 (X x)) := (pt x hx.1).fst_nhds
      exact p.inner (tendsto_const_nhds (x := normal v x))
  have R : Tendsto (fun i => distributionalGradient U a (F i)) atTop
      (𝓝 (distributionalGradient U a X)) := by
    unfold distributionalGradient
    apply Tendsto.neg
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖z.val‖ + 1)
      (.of_forall fun i => (ha.mul (BV.divCont (hF i).1).measurable).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [b] with i bi
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have ha' : ‖a x‖ ≤ 1 := by simp [a,characteristic,indicator]; split <;> simp
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans ((le_max_right _ _).trans (bi x hx))
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have p : Tendsto (fun i => divergence (F i) x) atTop (𝓝 (divergence X x)) := (pt x hx).snd_nhds
      exact (tendsto_const_nhds (x := a x)).mul p
  exact tendsto_nhds_unique (L.congr (fun i => hS _ (hu i))) R


lemma integralDiv {X : E n → E n} (h : IsBVTest U X) :
    (∫ x in U, divergence X x ∂euclideanVolume n) = 0 := by
  have hd := h.1.continuous_fderiv one_ne_zero
  have hi : Integrable (fderiv ℝ X) (euclideanVolume n) :=
    hd.integrable_of_hasCompactSupport (h.2.1.fderiv ℝ)
  have hz : (∫ x, fderiv ℝ X x ∂euclideanVolume n) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.integral_apply hi]
    have hy : Integrable (fun x => fderiv ℝ X x y) (euclideanVolume n) :=
      (hd.clm_apply continuous_const).integrable_of_hasCompactSupport (h.2.1.fderiv_apply ℝ y)
    have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := euclideanVolume n) (f := fun _ => (1 : ℝ)) (g := X) (v := y)
      (by simp) (by simpa using hy)
      (by simpa using (h.1.continuous.integrable_of_hasCompactSupport (μ := euclideanVolume n) h.2.1))
      (fun _ _ => differentiableAt_const _) (fun x _ => h.1.differentiable one_ne_zero x)
    simpa using he
  let T : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E n) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E n)) A.toLinearMap B.toLinearMap
      map_smul' := fun c A => map_smul (LinearMap.trace ℝ (E n)) c A.toLinearMap }
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => BV.divZero (mt (@h.2.2 x) hx))]
  exact (T.toContinuousLinearMap.integral_comp_comm hi).trans (by rw [hz,map_zero])

lemma ibp (ho : IsOpen U) (hv : ContDiffOn ℝ 1 v U) {X : E n → E n} (h : IsBVTest U X) :
    (∫ x in U, ⟪X x, gradient v x⟫ ∂euclideanVolume n) = distributionalGradient U v X := by
  have hs := tsupport_smul_subset_right v X
  have hy : IsBVTest U (v • X) := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
      h.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.2.2⟩
    by_cases hx : x ∈ U
    · exact (hv.contDiffAt (ho.mem_nhds hx)).smul h.1.contDiffAt
    · apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
      have hn : x ∉ tsupport (v • X) := fun hh => hx (h.2.2 (hs hh))
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  have hu : L1Loc U v := fun K hk hK => (hv.continuousOn.mono hK).integrableOn_compact hk
  have hi := (BV.intTest hu h).integrableOn (s := U)
  have hj : IntegrableOn (divergence (v • X)) U (euclideanVolume n) :=
    ((BV.divCont hy.1).integrable_of_hasCompactSupport
      (hy.2.1.mono' (fun x hx => by
        by_contra hh
        exact hx (BV.divZero hh)))).integrableOn
  unfold distributionalGradient
  calc
    _ = ∫ x in U, divergence (v • X) x - v x * divergence X x ∂euclideanVolume n := by
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      dsimp only
      rw [real_inner_comm, inner_gradient_left, divergence, fderiv_smul
        ((hv.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx))
        (h.1.differentiable one_ne_zero x)]
      change _ = LinearMap.trace ℝ (E n) (v x • (fderiv ℝ X x).toLinearMap +
        (fderiv ℝ v x).toLinearMap.smulRight (X x)) - _
      rw [map_add,map_smul,LinearMap.trace_smulRight,smul_eq_mul]
      unfold divergence
      exact (add_sub_cancel_left _ _).symm
    _ = _ := by rw [integral_sub hj hi, integralDiv hy, zero_sub]

lemma gradInt (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (hw : MemW11 U v) :
    IntegrableOn (gradient v) U (euclideanVolume n) := by
  obtain ⟨_,g,hg,hweak⟩ := hw
  have h1 : LocallyIntegrableOn (gradient v) U (euclideanVolume n) :=
    (locallyIntegrableOn_iff ho.isLocallyClosed).mpr fun K hs hk =>
      ((gradCont ho hv).mono hs).integrableOn_compact hk
  have h2 := hg.locallyIntegrableOn
  have he : ∀ᵐ x ∂euclideanVolume n, x ∈ U → (gradient v - g) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h1.sub h2)
    intro φ hφ hk hs
    have aux (a : E n → E n) (ha : LocallyIntegrableOn a U (euclideanVolume n)) :
        Integrable (fun x => φ x • a x) (euclideanVolume n) := by
      apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
      · exact (ha.continuousOn_smul ho.isLocallyClosed hφ.continuous.continuousOn).integrableOn_compact_subset hs hk
      · intro x hx
        by_contra hn
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (aux _ h1) (aux _ h2),sub_eq_zero]
    apply ext_inner_left ℝ
    intro y
    let X := fun x => φ x • y
    have hX : IsBVTest U X := by
      have hsub : tsupport X ⊆ tsupport φ := tsupport_smul_subset_left φ (fun _ => y)
      exact ⟨(hφ.of_le (by simp)).smul contDiff_const,
        hk.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs⟩
    have hp (a : E n → E n) (ha : LocallyIntegrableOn a U (euclideanVolume n)) :
        ⟪y, ∫ x, φ x • a x ∂euclideanVolume n⟫ = ∫ x in U, ⟪X x,a x⟫ ∂euclideanVolume n := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [X,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
      refine ((innerSL ℝ y).integral_comp_comm (aux _ ha)).symm.trans ?_
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change ⟪y,φ x • a x⟫ = ⟪φ x • y,a x⟫
        rw [real_inner_smul_left, real_inner_smul_right]
    rw [hp _ h1,hp _ h2,ibp ho (hv.of_le (by simp)) hX,hweak.2.2 X hX]
  apply hg.congr
  filter_upwards [ae_restrict_mem ho.measurableSet, ae_restrict_of_ae he] with x hx hx'
  exact (sub_eq_zero.mp (hx' hx)).symm


def weighted (U : Set (E n)) (v : E n → ℝ) :=
  ((euclideanVolume n).restrict U).withDensity (fun x => ENNReal.ofReal ‖gradient v x‖)

lemma signed (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {g : E n → ℝ} (hg : Integrable g (weighted U v)) :
    Integrable (sliceIntegral (↑(n-1) : ℝ) U v g) volume ∧
    (∫ t, sliceIntegral (↑(n-1) : ℝ) U v g t) = ∫ x, g x ∂weighted U v := by
  have hw : weighted U v = ((euclideanVolume n).restrict U).withDensity
      (rowJacobianAtENNReal (axis ∘ v)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact congrArg ENNReal.ofReal (jac ((hv.differentiableOn (by simp)).differentiableAt
        (ho.mem_nhds hx))).symm
  rw [hw] at hg ⊢
  obtain ⟨_,hi,he⟩ := (coarea (by decide : 1 ≤ 1) hn ho (lip ho hv)).2.2 g hg
  let F := sliceIntegral (↑(n-1) : ℝ) U (axis ∘ v) g
  have eq : sliceIntegral (↑(n-1) : ℝ) U v g = F ∘ axis := by
    funext t
    have hf : fiber U (axis ∘ v) (axis t) = fiber U v t := by
      ext x
      simp [fiber,axis.injective.eq_iff]
    simp only [Function.comp_apply,F,sliceIntegral,hf]
  rw [eq]
  exact ⟨(axis.measurePreserving.integrable_comp_emb axis.toHomeomorph.measurableEmbedding).mpr hi,
    (axis.measurePreserving.integral_comp axis.toHomeomorph.measurableEmbedding F).trans he.symm⟩

lemma bound {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W] {f : V → W}
    (hf : Continuous f) (hk : HasCompactSupport f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hk.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

def flux (v : E n → ℝ) (X : E n → E n) (x : E n) := ⟪X x,normal v x⟫

lemma fluxInt (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hi : IntegrableOn (gradient v) U (euclideanVolume n))
    {X : E n → E n} (h : IsBVTest U X) : Integrable (flux v X) (weighted U v) := by
  haveI : IsFiniteMeasure (weighted U v) := by
    constructor
    unfold weighted
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    simp only [ofReal_norm_eq_enorm]
    exact hi.2
  obtain ⟨C,hC⟩ := bound h.1.continuous h.2.1
  have hg := (gradCont ho hv).aestronglyMeasurable ho.measurableSet (μ := euclideanVolume n)
  have ha : AEMeasurable (normal v) (weighted U v) :=
    (hg.aemeasurable.norm.inv.smul hg.aemeasurable).mono_ac (withDensity_absolutelyContinuous _ _)
  apply (integrable_const C).mono' ((h.1.continuous.aemeasurable.inner ha).aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (normNormal v x)).trans (hC x))

lemma testFlux (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hi : IntegrableOn (gradient v) U (euclideanVolume n))
    {X : E n → E n} (h : IsBVTest U X) {η : ℝ → ℝ} (hc : Continuous η) (hk : HasCompactSupport η) :
    (∫ t, η t * sliceIntegral (↑(n-1) : ℝ) U v (flux v X) t) =
      ∫ x in U, η (v x) * ⟪X x,gradient v x⟫ ∂euclideanVolume n := by
  obtain ⟨C,hC⟩ := bound hc hk
  have hm : AEMeasurable (η ∘ v) (weighted U v) :=
    ((hc.comp_continuousOn hv.continuousOn).aestronglyMeasurable ho.measurableSet).aemeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hw := (fluxInt ho hv hi h).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun x => hC (v x))
  refine Eq.trans ?_ ((signed hn ho hv hw).2.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    unfold sliceIntegral
    rw [← integral_const_mul]
    have hs : MeasurableSet (fiber U v t) := by
      have e : fiber U v t = U \ (U ∩ v ⁻¹' ({t}ᶜ : Set ℝ)) := by
        ext x
        simp [fiber]
      rw [e]
      exact ho.measurableSet.diff
        (hv.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet
    apply setIntegral_congr_fun hs
    intro x hx
    simp [hx.2]
  · unfold weighted
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (hi.1.aemeasurable.norm.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Function.comp_apply,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,flux,normal,real_inner_smul_right]
    by_cases h0 : gradient v x = 0
    · simp [h0]
    · field_simp [norm_ne_zero_iff.mpr h0]


def primitive (η : ℝ → ℝ) (s : ℝ) := ∫ t in Iio s, η t

lemma primDeriv {η : ℝ → ℝ} (hc : Continuous η) (hi : Integrable η volume) (s : ℝ) :
    HasDerivAt (primitive η) (η s) s := by
  have he : primitive η = fun s => (∫ t in (0 : ℝ)..s, η t) + ∫ t in Iic (0 : ℝ), η t := by
    funext x
    rw [primitive,← integral_Iic_eq_integral_Iio,← intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic 0)) (hi.integrableOn (s := Iic x)),sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

def layer (U : Set (E n)) (v : E n → ℝ) (X : E n → E n) (t : ℝ) (x : E n) :=
  characteristic (superlevel U v t) x * divergence X x

lemma layerInt (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {X : E n → E n} (h : IsBVTest U X) {η : ℝ → ℝ} (hi : Integrable η volume) :
    Integrable (Function.uncurry (fun t x => η t * layer U v X t x))
      (volume.prod ((euclideanVolume n).restrict U)) := by
  have hd : Integrable (divergence X) (euclideanVolume n) :=
    (BV.divCont h.1).integrable_of_hasCompactSupport
      (h.2.1.mono' (fun x hx => by
        by_contra hh
        exact hx (BV.divZero hh)))
  let S : Set (ℝ × E n) := Prod.snd ⁻¹' U
  have hs : IsOpen S := ho.preimage continuous_snd
  have hc : ContinuousOn (fun p : ℝ × E n => v p.2 - p.1) S :=
    (hv.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx)).sub continuous_fst.continuousOn
  have hm := (hc.isOpen_inter_preimage hs (isOpen_Ioi (a := 0))).measurableSet
  refine ((hi.mul_prod (hd.integrableOn (s := U))).indicator hm).congr ?_
  filter_upwards with p
  by_cases hx : p.2 ∈ U ∧ p.1 < v p.2 <;>
    simp [Function.uncurry,layer,characteristic,indicator,S,superlevel,sub_pos,hx]

def response (U : Set (E n)) (v : E n → ℝ) (X : E n → E n) (t : ℝ) :=
  distributionalGradient U (characteristic (superlevel U v t)) X

lemma layerLeft (U : Set (E n)) (v : E n → ℝ) (X : E n → E n) (η : ℝ → ℝ) (t : ℝ) :
    η t * response U v X t = -(∫ x in U, η t * layer U v X t x ∂euclideanVolume n) := by
  rw [integral_const_mul, response,distributionalGradient,mul_neg]
  rfl

lemma responseLoc (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {X : E n → E n} (h : IsBVTest U X) : LocallyIntegrable (response U v X) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have hi : Integrable (K.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  apply ((layerInt ho hv h hi).integral_prod_left.neg.integrableOn (s := K)).congr
  filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
  simpa only [indicator_of_mem ht,one_mul,Function.uncurry,Pi.neg_apply] using
    (layerLeft U v X (K.indicator (fun _ => (1 : ℝ))) t).symm

lemma testResponse (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {X : E n → E n} (h : IsBVTest U X) {η : ℝ → ℝ} (hc : Continuous η) (hi : Integrable η volume) :
    (∫ t, η t * response U v X t) =
      ∫ x in U, η (v x) * ⟪X x,gradient v x⟫ ∂euclideanVolume n := by
  simp_rw [layerLeft U v X η]
  rw [integral_neg, integral_integral_swap (layerInt ho hv h hi)]
  have hp : ContDiff ℝ 1 (primitive η) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (primDeriv hc hi x).differentiableAt, by
      rw [show deriv (primitive η) = η from funext fun x => (primDeriv hc hi x).deriv]
      exact hc⟩
  calc
    _ = distributionalGradient U (primitive η ∘ v) X := by
      unfold distributionalGradient
      congr 1
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      dsimp only [Function.comp_apply, primitive]
      rw [← integral_mul_const, ← integral_indicator measurableSet_Iio]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t < v x <;> simp [layer,characteristic,indicator,superlevel,hx,ht]
    _ = _ := by
      rw [← ibp ho (hp.comp_contDiffOn (hv.of_le (by simp))) h]
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      have hd := (hv.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
      have he := (primDeriv hc hi (v x)).comp_hasFDerivAt x hd.hasFDerivAt
      dsimp only
      rw [real_inner_comm, inner_gradient_left, he.fderiv, real_inner_comm,inner_gradient_left]
      rfl

lemma singleTest (hn : 1 ≤ n) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hi : IntegrableOn (gradient v) U (euclideanVolume n))
    (X : E n → E n) (h : IsBVTest U X) : ∀ᵐ t : ℝ ∂volume, pairing U v t X := by
  have he : ∀ᵐ t : ℝ ∂volume, sliceIntegral (↑(n-1) : ℝ) U v (flux v X) t = response U v X t := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (signed hn ho hv (fluxInt ho hv hi h)).1.locallyIntegrable (responseLoc ho hv h)
    intro η hη hk
    exact (testFlux hn ho hv hi h hη.continuous hk).trans
      (testResponse ho hv h hη.continuous (hη.continuous.integrable_of_hasCompactSupport hk)).symm
  filter_upwards [he] with t ht
  have hs : MeasurableSet (fiber U v t) := by
    have e : fiber U v t = U \ (U ∩ v ⁻¹' ({t}ᶜ : Set ℝ)) := by
      ext x
      simp [fiber]
    rw [e]
    exact ho.measurableSet.diff
      (hv.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet
  unfold pairing
  refine Eq.trans ?_ ht
  unfold sliceIntegral
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs
    (show regular U v t ⊆ fiber U v t from fun _ hx => ⟨hx.1,hx.2.1⟩)
  intro x hx
  have h0 : gradient v x = 0 := by
    by_contra hh
    exact hx.2 ⟨hx.1.1,hx.1.2,hh⟩
  simp [flux,normal,h0]

end A056.SmoothLevels

namespace A056
open SmoothLevels

theorem smoothLevels : SmoothLevelsSpec.statement := by
  intro n hn U ho hc v hv hw
  have hi := gradInt ho hv hw
  exact finish hn ho hv hi (simultaneous hn ho hc hv hi (singleTest hn ho hv hi))

end A056
