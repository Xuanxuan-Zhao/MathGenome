import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_VOLUME_PERIMETER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace CompactlySupported
namespace A056
open Smoothing
namespace VolumePerimeter
variable {n : ℕ}

lemma gradient_length (f : E n → ℝ) (x : E n) :
    ‖gradient f x‖ₑ = ‖fderiv ℝ f x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, gradient, LinearIsometryEquiv.norm_map]

lemma endpoint {p : ℝ≥0} (hp : NNReal.HolderConjugate n p)
    (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f p volume ≤ eLpNormLESNormFDerivOneConst (euclideanVolume n) p *
      ∫⁻ x, ‖gradient f x‖ₑ := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h := eLpNorm_le_eLpNorm_fderiv_one volume h1 hc (p := p)
    (by simpa [E] using hp)
  rw [eLpNorm_one_eq_lintegral_enorm
    (h1.continuous_fderiv one_ne_zero).aestronglyMeasurable] at h
  simp only [gradient_length]
  exact h

local notation "Space" => (Set.univ : Set (E n))

lemma pairing {u : E n → ℝ} {μ : LocalVectorMeasure Space (E n)}
    (hg : RepresentsGradient Space u μ)
    {X : E n → E n} (hX : IsBVTest Space X) :
    ‖distributionalGradient Space u X‖ₑ ≤ ∫⁻ y, ‖X y.val‖ₑ ∂μ.variation := by
  obtain ⟨_,⟨σ,ha,hb,hp⟩,_⟩ := (bvVariation_theorem isOpen_univ hg.1).2.1 μ hg
  let f := BV.testOf isOpen_univ hX
  have := (isOpen_univ (X := E n)).locallyCompactSpace
  obtain ⟨s,hs,hfs,hsc⟩ :=
    exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
  let W : RCOpen Space := ⟨s,hs,hsc⟩
  have hsub : (Subtype.val ⁻¹' tsupport X : Set Space) ⊆ W.val := by
    rw [← BV.suppEq isOpen_univ]
    exact hfs
  rw [← hg.2 X hX W hsub]
  change ‖∫ᵛ x, f.val x ∂[innerSL ℝ; μ.val W]‖ₑ ≤ _
  rw [BV.polarPair ha hb hp f.val W hfs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hb] with y hy
  simp only [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  change ‖⟪X y.val, σ y⟫‖ ≤ ‖X y.val‖
  simpa only [hy, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (X y.val) (σ y)

lemma directional {u : E n → ℝ} (hr : regularizes Space (byFunction Space u))
    {t : ℝ} (ht : 0 < t) (x v : E n) :
    fderiv ℝ (smooth (byFunction Space u) t) x v =
      distributionalGradient Space u (fun y => scaledMollifier n t (x-y) • v) := by
  have hk := (scaledMollifier_properties n t ht).1
  let φ := fun y => scaledMollifier n t (x-y)
  have hc : ContDiff ℝ ∞ φ := hk.comp (contDiff_const.sub contDiff_id)
  have hd (y : E n) : divergence (fun z => φ z • v) y =
      -fderiv ℝ (scaledMollifier n t) (x-y) v := by
    rw [divergence, ((hc.differentiable (by simp) y).hasFDerivAt.smul_const v).fderiv]
    change LinearMap.trace ℝ (E n) ((fderiv ℝ φ y).toLinearMap.smulRight v) = _
    rw [LinearMap.trace_smulRight]
    simpa [diff, φ] using congrFun (diff_reflect [v] hk x) y
  have e := (hr t ht).2 [v] x (subset_univ _)
  simp only [diff, byFunction, smul_eq_mul] at e
  rw [e, distributionalGradient, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change _ = -(u y * divergence (fun z => φ z • v) y)
  rw [hd, mul_neg, neg_neg, mul_comm]

lemma smooth_bound {u : E n → ℝ} (hr : regularizes Space (byFunction Space u))
    {μ : LocalVectorMeasure Space (E n)} (hg : RepresentsGradient Space u μ)
    [IsFiniteMeasure μ.variation] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ‖gradient (smooth (byFunction Space u) t) x‖ₑ) ≤ μ.variation univ := by
  obtain ⟨hk,_,hn,_,_,_,hi,hm⟩ := scaledMollifier_properties n t ht
  let K := fun (x : E n) (y : Space) => ‖scaledMollifier n t (x-y.val)‖ₑ
  have mk : Measurable (Function.uncurry K) :=
    (hk.continuous.comp (continuous_fst.sub
      (continuous_subtype_val.comp continuous_snd))).measurable.enorm
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, K x y ∂μ.variation := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [gradient_length]
      apply ContinuousLinearMap.opENorm_le_bound
      intro v
      rw [directional hr ht, ← lintegral_mul_const' ‖v‖ₑ (K x) enorm_ne_top]
      have hc : HasCompactSupport (fun y => scaledMollifier n t (x-y)) :=
        (isCompact_closedBall x t).of_isClosed_subset isClosed_closure (kernel_support ht x)
      have hd : ContDiff ℝ ∞ (fun y => scaledMollifier n t (x-y)) :=
        hk.comp (contDiff_const.sub contDiff_id)
      have hx : IsBVTest Space (fun y => scaledMollifier n t (x-y) • v) :=
        ⟨(hd.smul contDiff_const).of_le (by simp),
          hc.smul_right (f' := fun _ => v),subset_univ _⟩
      refine (pairing hg hx).trans (lintegral_mono fun y => ?_)
      exact enorm_smul_le
    _ = ∫⁻ y, ∫⁻ x, K x y ∂volume ∂μ.variation :=
      lintegral_lintegral_swap mk.aemeasurable
    _ = μ.variation univ := by
      have h (y : Space) : (∫⁻ x, K x y) = 1 := by
        rw [show (∫⁻ x, K x y) = ∫⁻ x, ‖scaledMollifier n t x‖ₑ from
          lintegral_sub_right_eq_self (fun x => ‖scaledMollifier n t x‖ₑ) y.val,
          lintegral_enorm_of_nonneg hn,
          ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), hm,
          ENNReal.ofReal_one]
      simp_rw [h]
      simp

lemma bv_of_finite {u : E n → ℝ} (hu : Integrable u)
    (hp : bvVariation u univ < ⊤) : IsBVLoc Space u := by
  refine ⟨fun _ _ _ => hu.integrableOn, fun U _ _ _ => lt_of_le_of_lt ?_ hp⟩
  unfold bvVariation
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun hb => ?_
  refine le_iSup_of_le X (le_iSup_of_le (show IsBVTest Space X from
    ⟨hX.1,hX.2.1,subset_univ _⟩) (le_iSup_of_le hb ?_))
  rw [BV.action_eq _ hX.2.2, BV.action_eq _ (subset_univ _)]

lemma bv_endpoint {p : ℝ≥0} (hp : NNReal.HolderConjugate n p)
    {u : E n → ℝ} (hi : Integrable u) (hl : MemLp u p) (hc : HasCompactSupport u)
    (hf : bvVariation u univ < ⊤) :
    eLpNorm u p volume ≤ eLpNormLESNormFDerivOneConst (euclideanVolume n) p *
      bvVariation u univ := by
  have hb := bv_of_finite hi hf
  have H := bvVariation_theorem isOpen_univ hb.1
  obtain ⟨μ,hg⟩ := H.1.mp hb
  have he : bvVariation u univ = μ.variation univ := by
    simpa using (H.2.1 μ hg).2.2 univ isOpen_univ (subset_univ _)
  have : IsFiniteMeasure μ.variation := ⟨he ▸ hf⟩
  have hr := (functionSmooth univ u isOpen_univ
    (hi.locallyIntegrable.locallyIntegrableOn _)).1
  have hp1 : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.symm.lt.le
  have htend := (globalLp u p hp1 ENNReal.coe_lt_top hl).2
  let B : ℝ≥0∞ := eLpNormLESNormFDerivOneConst (euclideanVolume n) p *
      bvVariation u univ
  have hlim := (tendsto_const_nhds (x := B)).add htend
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let f := smooth (byFunction univ u) t
  have hdf : ContDiff ℝ ∞ f := by
    have h := (hr t ht).1
    rwa [show inside Space t = univ from Set.eq_univ_of_forall fun _ => subset_univ _,
      contDiffOn_univ] at h
  have hcf : HasCompactSupport f := by
    unfold f
    rw [smooth_eq_conv _ MeasurableSet.univ, indicator_univ]
    exact HasCompactSupport.convolution _ (scaledMollifier_properties n t ht).2.2.2.2.2.1 hc
  have hbound : eLpNorm f p volume ≤ B := by
    apply (endpoint hp f hdf hcf).trans
    apply mul_le_mul_right
    rw [he]
    exact smooth_bound hr hg ht
  calc
    _ = eLpNorm (f - (f - u)) p volume := by rw [sub_sub_cancel]
    _ ≤ _ := (eLpNorm_sub_le hp1).trans (add_le_add_left hbound _)

end VolumePerimeter

theorem volumePerimeter : volumePerimeterSpec := by
  intro n hn
  have hn' : 1 < (n : ℝ≥0) := by exact_mod_cast (show 1 < n by omega)
  let p := NNReal.conjExponent n
  have hp : NNReal.HolderConjugate n p := NNReal.HolderConjugate.conjExponent hn'
  refine ⟨_, VolumePerimeter.endpoint hp, ?_⟩
  intro s hb hs hf
  have hl (q : ℝ≥0∞) : MemLp (characteristic s) q volume :=
    memLp_indicator_const q hs 1 (.inr hb.measure_lt_top.ne)
  have hc : HasCompactSupport (characteristic s) := by
    apply hb.isCompact_closure.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (indicator_of_notMem h _)
  have h := VolumePerimeter.bv_endpoint hp (memLp_one_iff_integrable.mp (hl 1)) (hl p) hc hf
  have he : 1 / (p : ℝ≥0∞).toReal = ((n : ℝ) - 1) / n := by
    rw [ENNReal.coe_toReal, hp.coe.conjugate_eq, one_div, inv_div, NNReal.coe_natCast]
  rw [characteristic, eLpNorm_indicator_const₀ hs (by exact_mod_cast hp.symm.pos.ne')
    ENNReal.coe_ne_top, enorm_one, one_mul, he] at h
  exact h

end A056
