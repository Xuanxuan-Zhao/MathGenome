import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEuclideanArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInteriorPotential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace A056.OTTransportData

variable {n : ℕ} {G R : E n → E n} {O : Set (E n)} {x : E n}

private lemma positive_det (L : E n →L[ℝ] E n)
    (hL : ∀ v, 0 ≤ ⟪L v, v⟫) (hin : ∀ v, L v = 0 → v = 0) :
    0 < LinearMap.det L.toLinearMap := by
  let P : ℝ → E n →L[ℝ] E n := fun t => (1-t) • ContinuousLinearMap.id ℝ (E n) + t • L
  have hc : Continuous (fun t => LinearMap.det (P t).toLinearMap) :=
    ContinuousLinearMap.continuous_det.comp (show Continuous P by unfold P; fun_prop)
  by_contra! hn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Icc (LinearMap.det (P 1).toLinearMap)
      (LinearMap.det (P 0).toLinearMap) from ⟨by simpa [P] using hn, by simp [P]⟩)
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro v hv
  change P t v = 0 at hv
  rcases ht.2.eq_or_lt with rfl | h
  · exact hin v (by simpa [P] using hv)
  by_contra hv0
  have hp := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr h) (real_inner_self_pos.mpr hv0)) (mul_nonneg ht.1 (hL v))
  have hz := congrArg (fun w => ⟪w, v⟫) hv
  simp only [P, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left, inner_zero_left] at hz
  exact hp.ne' hz

private lemma branch_det (ho : IsOpen O) (hx : x ∈ O)
    (hd : DifferentiableAt ℝ G x) (hi : LeftInvOn R G O)
    (hr : ContDiffOn ℝ 1 R (G '' O))
    (hm : ∀ y ∈ O, 0 ≤ ⟪G y - G x, y - x⟫) :
    0 < LinearMap.det (fderiv ℝ G x).toLinearMap := by
  apply positive_det
  · intro v
    have ht : Tendsto (fun c : ℝ => x + c⁻¹ • v) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x) (f := atTop (α := ℝ))).add
        (tendsto_inv_atTop_zero.smul_const v)
    apply ge_of_tendsto ((hd.hasFDerivAt.lim_real v).inner tendsto_const_nhds)
    filter_upwards [ht.eventually (ho.mem_nhds hx), eventually_gt_atTop (0:ℝ)] with c hc hp
    have h := hm _ hc
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    rw [real_inner_smul_left]
    exact mul_nonneg hp.le (nonneg_of_mul_nonneg_right h (inv_pos.mpr hp))
  · have dr := (hr.differentiableOn one_ne_zero _ (mem_image_of_mem G hx)).hasFDerivWithinAt
    have dc := (dr.comp x hd.hasFDerivAt.hasFDerivWithinAt (mapsTo_image G O)).hasFDerivAt
      (ho.mem_nhds hx)
    have he : R ∘ G =ᶠ[𝓝 x] id := Eventually.mono (ho.mem_nhds hx) fun _ hy => hi hy
    have heq := (dc.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
    intro v hv
    have e := DFunLike.congr_fun heq v
    simpa [hv] using e.symm

theorem branchEquation : Spec.branchEquation := by
  intro n μ ν f g Λ u T S O hi hs ho hu G hG hR J
  obtain ⟨R, hleft, hr⟩ := hR
  let φ : E n → EReal := fun x => u x
  have hdom : OTPotential.finiteDomain φ = univ := by
    ext x
    simp [OTPotential.finiteDomain, φ]
  have hp : OTPotential.ProperConvex φ := by
    refine ⟨fun _ => EReal.coe_ne_bot _, hdom.symm ▸ univ_nonempty, ?_⟩
    simpa [OTPotential.epigraph, φ] using hs.1.convex_epigraph
  have he : OTPotential.realPart φ = u := by
    funext x
    simp [OTPotential.realPart, φ]
  have hsing (x) (hx : x ∈ O) : OTPotential.subdifferential φ x = {G x} := by
    have hd : OTPotential.DifferentiableAt φ x := by
      refine ⟨by simp [hdom], ?_⟩
      rw [he]
      exact (hu.differentiableOn (by decide) x hx).differentiableAt (ho.mem_nhds hx)
    rw [OTPotential.subdifferential_eq_singleton hp hd, OTPotential.gradient, he]
  have hsup (x) (hx : x ∈ O) (y) : u x + ⟪G x, y - x⟫ ≤ u y := by
    have hm : G x ∈ OTPotential.subdifferential φ x := by rw [hsing x hx]; exact rfl
    simpa only [φ, ← EReal.coe_add, EReal.coe_le_coe_iff] using hm.2 y
  have hpos (x) (hx : x ∈ O) : 0 < LinearMap.det (fderiv ℝ G x).toLinearMap := by
    apply branch_det ho hx ((hG.differentiableOn one_ne_zero x hx).differentiableAt
      (ho.mem_nhds hx)) hleft hr
    intro y hy
    have h := hsup y hy x
    rw [← neg_sub y x, inner_neg_right] at h
    rw [inner_sub_left]
    linarith [hsup x hx y]
  have hl : LocallyLipschitzOn O G := by
    intro x hx
    rw [ho.nhdsWithin_eq hx]
    exact (hG.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  have hc : ContinuousOn (fun x => ENNReal.ofReal
      (LinearMap.det (fderiv ℝ G x).toLinearMap)) O :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hG.continuousOn_fderiv_of_isOpen ho le_rfl))
  have hae : J =ᵐ[(euclideanVolume n).restrict O] f := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((hi.2.1.comp_aemeasurable (hG.continuousOn.aemeasurable ho.measurableSet)).mul
        (hc.aemeasurable ho.measurableSet)) hi.1.aemeasurable ?_
    intro A hA _
    rw [Measure.restrict_restrict hA]
    have hb := hA.inter ho.measurableSet
    have hm := ((alexandrov hi hs).2 _ hb).2.2.1
    have him : OTPotential.subgradientImage φ (A ∩ O) = G '' (A ∩ O) := by
      rw [image_eq_iUnion, OTPotential.subgradientImage]
      exact iUnion_congr fun x => iUnion_congr fun hx => hsing x hx.2
    rw [him, (OTEuclideanArea.changeOfVariables ho hl inter_subset_right hb
      (hleft.injOn.mono inter_subset_right)).2 hi.2.1] at hm
    refine Eq.trans (setLIntegral_congr_fun hb ?_) hm
    intro x hx
    simp only [J, abs_of_pos (hpos x hx.2)]
  refine ⟨hae, fun hf hg => Measure.eqOn_open_of_ae_eq hae ho ?_ hf⟩
  exact (hg.comp hG.continuousOn (mapsTo_image G O)).ennreal_mul hc
    (fun _ _ => Or.inr ENNReal.ofReal_ne_top)
    (fun x hx => Or.inl (ENNReal.ofReal_pos.mpr (hpos x hx)).ne')

end A056.OTTransportData
