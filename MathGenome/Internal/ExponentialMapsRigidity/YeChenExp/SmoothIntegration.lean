import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothIntegration
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PrincipalDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set Topology Complex
open scoped ContDiff unitInterval

namespace YeChenExp

open Specs.YeChenExp.SmoothIntegration
open Specs.YeChenExp.Winding (ComplexCurve IsLogLift turn)
open Specs.YeChenExp.Beurling (dz dbar)

open private complex_differentiable_of_dbar_zero potential_tendsTo_zero
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PrincipalDerivative

private theorem homeomorphOfCocompactJac {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hproper : Tendsto f (cocompact ℂ) (cocompact ℂ))
    (hjac : ∀ z, 0 < Jac f z) :
    ∃ h : ℂ ≃ₜ ℂ, (h : ℂ → ℂ) = f ∧ ContDiff ℝ ∞ h.symm := by
  let e (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofIsUnitDet (v := Complex.basisOneI) (v' := Complex.basisOneI)
      (f := (fderiv ℝ f z).toLinearMap) (by
        rw [LinearMap.det_toMatrix]
        exact isUnit_iff_ne_zero.mpr (hjac z).ne')).toContinuousLinearEquiv
  have he (z : ℂ) : (e z : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := by
    apply ContinuousLinearMap.coe_injective
    rfl
  have hd (z : ℂ) : HasFDerivAt f (e z : ℂ →L[ℝ] ℂ) z := by
    rw [he]
    exact (hf.differentiable (by simp) z).hasFDerivAt
  let U (z : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
    hf.contDiffAt.toOpenPartialHomeomorph f (hd z) (by simp)
  have hz (z : ℂ) : z ∈ (U z).source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source (hd z) (by simp)
  have hUf (z : ℂ) : (U z : ℂ → ℂ) = f := rfl
  have hl : IsLocalHomeomorph f := fun z => ⟨U z, hz z, hUf z⟩
  have hp : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr ⟨hf.continuous, hproper⟩
  have hc : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro y _
      exact (hp.isCompact_preimage isCompact_singleton).finite (by
        apply hl.isLocalHomeomorphOn.isDiscrete_of_image
        exact (Set.finite_singleton y).isDiscrete.mono (image_preimage_subset _ _))
    · exact hl.isLocalHomeomorphOn
  obtain ⟨G, ⟨hG0, hG⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (f 0) 0 rfl
  let F : C(ℂ, ℂ) := ⟨f, hf.continuous⟩
  have hleft : G ∘ f = id := by
    obtain ⟨Q, _, hQ⟩ := hc.existsUnique_continuousMap_lifts F 0 0 rfl
    have h1 : G.comp F = Q := hQ _ ⟨hG0, by
      funext z
      exact congrFun hG (f z)⟩
    have h2 : ContinuousMap.id ℂ = Q := hQ _ ⟨rfl, rfl⟩
    exact congrArg (fun q : C(ℂ, ℂ) => (q : ℂ → ℂ)) (h1.trans h2.symm)
  let h : ℂ ≃ₜ ℂ := ⟨⟨f, G, congrFun hleft, congrFun hG⟩, hf.continuous, G.continuous⟩
  refine ⟨h, rfl, contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let z := h.symm y
  have hy : f z = y := h.apply_symm_apply y
  have hyt : y ∈ (U z).target := hy ▸ (U z).map_source (hz z)
  have hs : ContDiffAt ℝ ∞ (U z).symm y := by
    rw [← hy]
    exact hf.contDiffAt.to_localInverse (hd z) (by simp)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(U z).open_target.mem_nhds hyt] with w hw
  apply h.injective
  symm
  change f ((U z).symm w) = h (h.symm w)
  rw [h.apply_symm_apply, ← hUf z]
  exact (U z).right_inv hw

private theorem principalCocompact {p : ℂ → ℂ} (hp : Tendsto p (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z => z + p z) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 fun b => ?_
  rw [Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (b + 1),
    (tendsto_norm_zero.comp hp).eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with z hz hpz
  have hh := norm_add_le (z + p z) (-p z)
  rw [add_neg_cancel_right, norm_neg] at hh
  change b ≤ ‖z + p z‖
  change ‖p z‖ < 1 at hpz
  linarith

private theorem differentiableAt_of_dbar_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hb : dbar f z = 0) : DifferentiableAt ℂ f z := by
  let A := fderiv ℝ f z
  have hbar : dbar (fun w => A w) = 0 := by
    funext w
    change Specs.YeChenExp.WeakData.wirtingerBar (fderiv ℝ (⇑A) w 1)
      (fderiv ℝ (⇑A) w Complex.I) = 0
    simpa only [dbar, Specs.YeChenExp.Beurling.dbar, A.fderiv] using hb
  have hA := (complex_differentiable_of_dbar_zero A.differentiable hbar) z
  exact (differentiableAt_iff_restrictScalars ℝ hf).mpr
    ⟨_, (hA.hasFDerivAt.restrictScalars ℝ).fderiv.symm.trans A.fderiv⟩

private theorem hasDerivAt_reciprocal_of_affine {f p : ℂ → ℂ} {c b : ℂ} (hc : c ≠ 0)
    (hf : ∀ z, f z = c * z + p z) (hp : Tendsto p (cocompact ℂ) (𝓝 b)) :
    HasDerivAt (reciprocal f) c⁻¹ 0 := by
  have hi : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have hlim : Tendsto (fun u : ℂ => c + u * p u⁻¹) (𝓝[≠] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (hp.comp hi))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((tendsto_inv₀ hc).comp hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  simp only [comp_apply, slope_def_field, reciprocal, ite_eq_right hu0, ↓reduceIte, sub_zero]
  rw [hf, div_eq_mul_inv, ← mul_inv]
  congr 1
  field_simp

private theorem reciprocalAnalytic {f : ℂ → ℂ} {c : ℂ}
    (hd : HasDerivAt (reciprocal f) c 0)
    (hf : ∀ᶠ z in cocompact ℂ, DifferentiableAt ℂ f z ∧ f z ≠ 0) :
    AnalyticAt ℂ (reciprocal f) 0 := by
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hd.continuousAt
  have hi : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  filter_upwards [hi.eventually hf, self_mem_nhdsWithin] with u hu hu0
  have h0 : u ≠ 0 := hu0
  have h := (hu.1.comp u (differentiableAt_inv h0)).inv hu.2
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw
  exact ite_eq_right hw

open private winding_translate turn_cast_injective exists_logLift from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding

private def centered (h : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) : ComplexCurve :=
  degreeLoop h h.continuous x r - ContinuousMap.const I (h x)

private theorem centered_closed (h : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) :
    centered h x r 1 = centered h x r 0 := by
  simp [centered, degreeLoop, circleMap, exp_two_pi_mul_I]

private theorem centered_ne (h : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) (t : I) :
    centered h x r t ≠ 0 :=
  sub_ne_zero.mpr fun he => circleMap_ne_center hr.ne' (h.injective he)

private theorem winding_centered (h : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    winding (centered h x r) 0 = winding (degreeLoop h h.continuous x r) (h x) :=
  winding_translate _ _ (by simp [degreeLoop, circleMap, exp_two_pi_mul_I])
    (fun t he => centered_ne h x hr t (sub_eq_zero.mpr he))

private theorem winding_close (γ δ : ComplexCurve)
    (hγ : γ 1 = γ 0) (hδ : δ 1 = δ 0)
    (hclose : ∀ t, ‖δ t - γ t‖ < ‖γ t‖) : winding γ 0 = winding δ 0 := by
  let H : C(I × I, ℂ) := ⟨fun p => γ p.1 + (p.2 : ℝ) • (δ p.1 - γ p.1), by fun_prop⟩
  refine winding_homotopy γ δ 0 H ?_ ?_ ?_ ?_
  · rintro ⟨t, s⟩ he
    change γ t + (s : ℝ) • (δ t - γ t) = 0 at he
    have hh := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg s.2.1] at hh
    have hm := mul_le_of_le_one_left (norm_nonneg (δ t - γ t)) s.2.2
    linarith [hclose t]
  · intro s
    simp [H, hγ, hδ]
  · intro t
    simp [H]
  · intro t
    simp [H]

private theorem winding_scale (γ : ComplexCurve) (hγ : γ 1 = γ 0)
    (hγ₀ : ∀ t, γ t ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    winding (ContinuousMap.const I c * γ) 0 = winding γ 0 := by
  obtain ⟨L, hL⟩ := exists_logLift γ 0 hγ₀
  let M := ContinuousMap.const I (Complex.log c) + L
  have hM : IsLogLift (ContinuousMap.const I c * γ) 0 M := by
    intro t
    change exp (log c + L t) = c * γ t - 0
    rw [exp_add, exp_log hc, hL, sub_zero, sub_zero]
  have h1 := winding_log_jump _ _ M (by simp [hγ]) hM
  have h2 := winding_log_jump _ _ L hγ hL
  apply turn_cast_injective
  rw [← h1, ← h2]
  simp [M]

private theorem winding_centered_radius (h : ℂ ≃ₜ ℂ) (x : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    winding (centered h x r) 0 = winding (centered h x R) 0 := by
  let radius (s : I) : ℝ := (1 - (s : ℝ)) * r + (s : ℝ) * R
  have hrad (s : I) : 0 < radius s := by
    by_cases hs : (s : ℝ) = 0
    · simpa [radius, hs]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) hr.le)
        (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) hR)
  let K : C(I × I, ℂ) :=
    ⟨fun p => h (circleMap x (radius p.2) (2 * Real.pi * (p.1 : ℝ))) - h x, by
      dsimp only [radius, circleMap]
      fun_prop⟩
  refine winding_homotopy _ _ 0 K (fun p => centered_ne h x (hrad p.2) p.1) ?_ ?_ ?_
  · simp [K, circleMap, exp_two_pi_mul_I]
  · intro t
    simp [K, radius, centered, degreeLoop]
  · intro t
    simp [K, radius, centered, degreeLoop]

private theorem positiveDegree_affineAtInfinity (h : ℂ ≃ₜ ℂ) {c : ℂ} (hc : c ≠ 0)
    (p : ℂ → ℂ) (hp : ∀ z, h z = c * z + p z)
    {B : ℝ} (hB : ∀ z, ‖p z‖ ≤ B) : PositiveDegree h := by
  intro x r hr
  let R := (2 * B + 1) / ‖c‖
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hR : 0 < R := by dsimp [R]; positivity
  let γ := centered (Homeomorph.refl ℂ) x R
  let δ := ContinuousMap.const I c * γ
  have hδ : δ 1 = δ 0 := by simp [δ, γ, centered_closed]
  have hn (t : I) : ‖δ t‖ = ‖c‖ * R := by
    change ‖c * (circleMap x R _ - x)‖ = _
    rw [norm_mul, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
  have hw := winding_close δ (centered h x R) hδ (centered_closed h x R) (fun t => by
    rw [hn, mul_div_cancel₀ _ hcn.ne']
    change ‖(h (circleMap x R _) - h x) - c * (circleMap x R _ - x)‖ < _
    simp only [hp]
    have ha (z : ℂ) : c * z + p z - (c * x + p x) - c * (z - x) = p z - p x := by ring
    rw [ha]
    exact (norm_sub_le _ _).trans_lt (by linarith [hB (circleMap x R (2 * Real.pi * (t : ℝ))), hB x]))
  change winding (degreeLoop h h.continuous x r) (h x) = 1
  rw [← winding_centered h x hr, winding_centered_radius h x hr hR, ← hw,
    winding_scale γ (centered_closed _ _ _) (centered_ne _ _ hR) hc, winding_centered _ _ hR]
  exact winding_circle x R hR

private theorem eventually_nonzero_homeomorph (h : ℂ ≃ₜ ℂ) :
    ∀ᶠ z in cocompact ℂ, h z ≠ 0 := by
  have hh := (isProperMap_iff_tendsto_cocompact.mp h.isProperMap).2
  exact hh.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact

private theorem reciprocalAnalytic_symm (h : ℂ ≃ₜ ℂ)
    (ha : AnalyticAt ℂ (reciprocal h) 0) (hd : deriv (reciprocal h) 0 ≠ 0) :
    AnalyticAt ℂ (reciprocal h.symm) 0 := by
  have hi : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have he : reciprocal h.symm ∘ reciprocal h =ᶠ[𝓝[≠] 0] id := by
    filter_upwards [hi.eventually (eventually_nonzero_homeomorph h), self_mem_nhdsWithin]
      with u hu hu0
    have hn : u ≠ 0 := hu0
    simp [reciprocal, hn, inv_ne_zero hu]
  have he' : reciprocal h.symm ∘ reciprocal h =ᶠ[𝓝 0] id := by
    rw [← nhdsNE_sup_pure (0 : ℂ)]
    exact eventually_sup.mpr ⟨he, by simp [reciprocal]⟩
  have haa := (analyticAt_comp_iff_of_deriv_ne_zero (g := reciprocal h.symm) ha hd).mp
    (analyticAt_id.congr he'.symm)
  simpa [reciprocal] using haa

private theorem eventually_complexDifferentiable {f β : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport β) (he : ∀ z, dbar f z = β z * dz f z) :
    ∀ᶠ z in cocompact ℂ, DifferentiableAt ℂ f z := by
  filter_upwards [hc.isCompact.compl_mem_cocompact] with z hz
  exact differentiableAt_of_dbar_zero (hf.differentiable (by simp) z) (by
    rw [he, image_eq_zero_of_notMem_tsupport hz, zero_mul])

private theorem equation_affine {f β : ℂ → ℂ} (hf : Differentiable ℝ f)
    (he : ∀ z, dbar f z = β z * dz f z) (c b : ℂ) (z : ℂ) :
    dbar (fun w => c * (f w - b)) z = β z * dz (fun w => c * (f w - b)) z := by
  have hfd := fderiv_const_mul ((hf z).sub_const b) c
  rw [fderiv_sub_const] at hfd
  have e₁ : dbar (fun w => c * (f w - b)) z = c * dbar f z := by
    simp only [dbar, Specs.YeChenExp.Beurling.dbar, Specs.YeChenExp.WeakData.wirtingerBar,
      hfd, smul_apply, smul_eq_mul]
    ring
  have e₂ : dz (fun w => c * (f w - b)) z = c * dz f z := by
    simp only [dz, Specs.YeChenExp.Beurling.dz, Specs.YeChenExp.WeakData.wirtinger,
      hfd, smul_apply, smul_eq_mul]
    ring
  rw [e₁, e₂, he]
  ring

theorem smoothIntegration : Specs.YeChenExp.SmoothIntegration.smoothIntegration_type := by
  intro β k hβ hc hk hk'
  obtain ⟨u, _, v, _, hu, _, hv, hvc, hvu, _, _, _, hF, _, hder⟩ :=
    principalDerivative β k hβ hc hk hk'
  let p := cauchyPotential v
  have hp : Tendsto p (cocompact ℂ) (𝓝 0) := potential_tendsTo_zero hv hvc
  obtain ⟨h, hval, hs⟩ := homeomorphOfCocompactJac hF (principalCocompact hp)
    (fun z => (hder z).2.2.2.2)
  have hf : ContDiff ℝ ∞ h := hval.symm ▸ hF
  have he : ∀ z, dbar h z = β z * dz h z := by
    rw [hval]
    exact fun z => (hder z).1
  have hturn : turn ≠ 0 := by
    unfold turn
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsep : h turn - h 0 ≠ 0 := sub_ne_zero.mpr (fun e => hturn (h.injective e))
  let c := turn / (h turn - h 0)
  have hcn : c ≠ 0 := div_ne_zero hturn hsep
  let H := (h.trans (Homeomorph.subRight (h 0))).trans (Homeomorph.mulLeft₀ c hcn)
  have hH (z : ℂ) : H z = c * (h z - h 0) := rfl
  have hHinv (z : ℂ) : H.symm z = h.symm (c⁻¹ * z + h 0) := rfl
  have hHf : ContDiff ℝ ∞ H := contDiff_const.mul (hf.sub contDiff_const)
  have hHs : ContDiff ℝ ∞ H.symm :=
    hs.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hHe : ∀ z, dbar H z = β z * dz H z :=
    equation_affine (hf.differentiable (by simp)) he c (h 0)
  have haff (z : ℂ) : h z = 1 * z + p z := by simp [p, hval]
  let q := fun z => c * (p z - h 0)
  have hHaff (z : ℂ) : H z = c * z + q z := by rw [hH, haff]; simp [q]; ring
  have hq : Tendsto q (cocompact ℂ) (𝓝 (c * (0 - h 0))) :=
    (hp.sub tendsto_const_nhds).const_mul c
  have hd : HasDerivAt (reciprocal h) 1 0 := by
    simpa using hasDerivAt_reciprocal_of_affine one_ne_zero haff hp
  have hHd := hasDerivAt_reciprocal_of_affine hcn hHaff hq
  have ha := reciprocalAnalytic hd
    ((eventually_complexDifferentiable hf hc he).and (eventually_nonzero_homeomorph h))
  have hHa := reciprocalAnalytic hHd
    ((eventually_complexDifferentiable hHf hc hHe).and (eventually_nonzero_homeomorph H))
  have hai := reciprocalAnalytic_symm h ha (by rw [hd.deriv]; exact one_ne_zero)
  have hHai := reciprocalAnalytic_symm H hHa (by rw [hHd.deriv]; exact inv_ne_zero hcn)
  have hbdd {g : ℂ → ℂ} {b : ℂ} (hg : Continuous g)
      (ht : Tendsto g (cocompact ℂ) (𝓝 b)) : ∃ B, ∀ z, ‖g z‖ ≤ B := by
    obtain ⟨x, hx⟩ := (hg.norm.max continuous_const).exists_forall_ge' 0
      ((ht.norm.eventually_lt_const (lt_add_one ‖b‖)).mono
        (fun _ h => (max_eq_right h.le).le.trans (le_max_right _ _)))
    exact ⟨_, fun z => (le_max_left _ _).trans (hx z)⟩
  obtain ⟨B, hB⟩ := hbdd (cauchyPotential_smooth v hv hvc).continuous hp
  obtain ⟨Q, hQ⟩ := hbdd (continuous_const.mul
    ((cauchyPotential_smooth v hv hvc).continuous.sub continuous_const)) hq
  refine ⟨u, v, h, H, hu, hv, hvc, hvu, congrFun hval, hH, ?_, ?_, ?_, ?_,
    ha, hd, hHa, ?_, ?_, he, hHe⟩
  · exact ⟨hf, hs, ha.contDiffAt.restrict_scalars ℝ, hai.contDiffAt.restrict_scalars ℝ⟩
  · exact ⟨hHf, hHs, hHa.contDiffAt.restrict_scalars ℝ, hHai.contDiffAt.restrict_scalars ℝ⟩
  · exact positiveDegree_affineAtInfinity h one_ne_zero p haff hB
  · exact positiveDegree_affineAtInfinity H hcn q hHaff hQ
  · simp [hH]
  · rw [hH, show c = turn / (h turn - h 0) from rfl, div_mul_cancel₀ _ hsep]

private theorem finite_close_of_chordal_close {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℂ, y ∈ K →
      chordal (D12Complex.sphereFinite x) (D12Complex.sphereFinite y) < δ → ‖x - y‖ < ε := by
  let w := D12Complex.Chordal.weight
  have hw : Continuous w := by unfold w D12Complex.Chordal.weight; fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hw.continuousOn
  let C := max B 1
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC (y : ℂ) (hy : y ∈ K) : w y ≤ C := (hB (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  obtain ⟨m, _, hm, _, _⟩ := chordal_metric
  let _ : MetricSpace Sphere := m
  refine ⟨min (1 / (2 * C)) (ε / (2 * C * C)), lt_min (by positivity) (by positivity), ?_⟩
  intro x y hy hxy
  have hxw : 0 < w x := D12Complex.Chordal.weight_pos _
  have hyw : 0 < w y := D12Complex.Chordal.weight_pos _
  have hd := dist_triangle (D12Complex.sphereFinite y) (D12Complex.sphereFinite x)
    D12Complex.sphereInfty
  rw [hm, hm, hm] at hd
  change D12Complex.Chordal.chordal (D12Complex.sphereFinite y) D12Complex.sphereInfty ≤
    D12Complex.Chordal.chordal (D12Complex.sphereFinite y) (D12Complex.sphereFinite x) +
      D12Complex.Chordal.chordal (D12Complex.sphereFinite x) D12Complex.sphereInfty at hd
  rw [D12Complex.Chordal.chordal_comm (D12Complex.sphereFinite y)
    (D12Complex.sphereFinite x)] at hd
  have hd' : 1 / w y ≤ chordal (D12Complex.sphereFinite x) (D12Complex.sphereFinite y)
      + 1 / w x := hd
  have hCy : 1 / C ≤ 1 / w y := one_div_le_one_div_of_le hyw (hC y hy)
  have h₁ := hxy.trans_le (min_le_left _ _)
  have h₂ := hxy.trans_le (min_le_right _ _)
  have hxC : w x ≤ 2 * C := by
    by_contra! hn
    have hsmall := one_div_lt_one_div_of_lt (by positivity : 0 < 2 * C) hn
    have hhalf : 1 / C = 2 * (1 / (2 * C)) := by ring
    linarith
  change ‖x - y‖ / (w x * w y) < ε / (2 * C * C) at h₂
  have hab := mul_le_mul hxC (hC y hy) hyw.le (by positivity : 0 ≤ 2 * C)
  have hb := (div_lt_div_iff₀ (mul_pos hxw hyw) (by positivity : 0 < 2 * C * C)).mp h₂
  exact lt_of_mul_lt_mul_right (hb.trans_le (mul_le_mul_of_nonneg_left hab hε.le)) (by positivity)

theorem positiveDegree_of_uniform_limit :
    Specs.YeChenExp.SmoothIntegration.positiveDegree_of_uniform_limit_type := by
  intro ι l hl h H hp hu x r hr
  let γ := centered H x r
  have hγ (t : I) : γ t ≠ 0 := centered_ne H x hr t
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α := I)) γ.continuous.norm.continuousOn
  let η := ‖γ t₀‖ / 2
  have hη : 0 < η := half_pos (norm_pos_iff.mpr (hγ t₀))
  let G := degreeLoop H H.continuous x r
  let K := insert (H x) (range G)
  have hK : IsCompact K := (isCompact_range G.continuous).insert _
  obtain ⟨δ, hδ, hd⟩ := finite_close_of_chordal_close hK hη
  obtain ⟨i, hi⟩ := (hu δ hδ).exists
  have hv (z : ℂ) (hz : H z ∈ K) : ‖h i z - H z‖ < η := by
    exact hd _ _ hz (hi (D12Complex.sphereFinite z))
  have hh := winding_close γ (centered (h i) x r) (centered_closed _ _ _)
    (centered_closed _ _ _) (fun t => by
      let z := circleMap x r (2 * Real.pi * (t : ℝ))
      have hz : H z ∈ K := mem_insert_of_mem _ ⟨t, rfl⟩
      have hx : H x ∈ K := mem_insert _ _
      change ‖(h i z - h i x) - (H z - H x)‖ < ‖γ t‖
      have he : h i z - h i x - (H z - H x) = (h i z - H z) - (h i x - H x) := by ring
      rw [he]
      have hb := norm_sub_le (h i z - H z) (h i x - H x)
      have hm := ht₀ (mem_univ t)
      dsimp [η] at *
      linarith [hv z hz, hv x hx])
  change winding (degreeLoop H H.continuous x r) (H x) = 1
  rw [← winding_centered H x hr, hh, winding_centered (h i) x hr]
  exact hp i x r hr


/-- The reciprocal expression is the one-point extension written in the
shared coordinate at infinity. -/
theorem reciprocal_eq_infinityChart (h : ℂ ≃ₜ ℂ) (u : ℂ) :
    reciprocal h u = infinityChart (h.onePointCongr (infinityChart.symm u)) := by
  change (if u = 0 then 0 else (h u⁻¹)⁻¹) =
    D12Complex.infinityCoordinate
      (h.onePointCongr (if u = 0 then D12Complex.sphereInfty else D12Complex.sphereFinite u⁻¹))
  split <;> rfl

/-- Positive finite local degree also gives local degree one in the
reciprocal coordinate at infinity. -/
theorem positiveDegree_at_infinity (h : ℂ ≃ₜ ℂ) (hh : PositiveDegree h)
    (R : ℝ) (hR : ‖h.symm 0‖ < R) :
    ∃ γ : ComplexCurve,
      (∀ t, γ t = reciprocal h (circleMap 0 R⁻¹ (2 * Real.pi * (t : ℝ)))) ∧
      γ 1 = γ 0 ∧ (∀ t, γ t ≠ 0) ∧ winding γ 0 = 1 := by
  let a := h.symm 0
  have ha : h a = 0 := h.apply_symm_apply 0
  have hRp : 0 < R := (norm_nonneg _).trans_lt hR
  let γ := degreeLoop h h.continuous 0 R
  let γa := degreeLoop h h.continuous a R
  let K : C(I × I, ℂ) :=
    ⟨fun p => h (circleMap ((p.2 : ℝ) • a) R (2 * Real.pi * (p.1 : ℝ))), by
      unfold circleMap
      fun_prop⟩
  have hK (p : I × I) : K p ≠ 0 := by
    intro he
    have hz : circleMap ((p.2 : ℝ) • a) R (2 * Real.pi * (p.1 : ℝ)) = a :=
      h.injective (he.trans ha.symm)
    have hn : ‖a - (p.2 : ℝ) • a‖ = R := by
      calc
        _ = ‖circleMap ((p.2 : ℝ) • a) R (2 * Real.pi * (p.1 : ℝ)) - (p.2 : ℝ) • a‖ :=
          congrArg (fun z : ℂ => ‖z - (p.2 : ℝ) • a‖) hz.symm
        _ = R := by rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hRp]
    have hl : ‖(1 - (p.2 : ℝ)) • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (unitInterval.one_sub_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (unitInterval.one_sub_le_one _)
    have hn' : a - (p.2 : ℝ) • a = (1 - (p.2 : ℝ)) • a := by
      rw [sub_smul, one_smul]
    have hle : ‖a - (p.2 : ℝ) • a‖ ≤ ‖a‖ := hn'.symm ▸ hl
    exact hR.not_ge (hn ▸ hle)
  have hclosed : γ 1 = γ 0 := by simp [γ, degreeLoop, circleMap, exp_two_pi_mul_I]
  have hγ (t : I) : γ t ≠ 0 := by simpa [K, γ, degreeLoop] using hK (t, 0)
  have hwind : winding γ 0 = 1 := by
    rw [winding_homotopy γ γa 0 K hK (by simp [K, circleMap, exp_two_pi_mul_I])
      (by simp [K, γ, degreeLoop]) (by simp [K, γa, degreeLoop]), ← ha]
    exact hh a R hRp
  obtain ⟨L, hL⟩ := exists_logLift γ 0 hγ
  let M : ComplexCurve :=
    ⟨fun t => -L (unitInterval.symm t), L.continuous.comp unitInterval.continuous_symm |>.neg⟩
  let η : ComplexCurve := ⟨fun t => exp (M t), by fun_prop⟩
  have hM (t : I) : η t = (γ (unitInterval.symm t))⁻¹ := by
    change exp (-L (unitInterval.symm t)) = _
    rw [exp_neg, hL, sub_zero]
  have hc : η 1 = η 0 := by
    simp only [hM, unitInterval.symm_one, unitInterval.symm_zero, hclosed]
  refine ⟨η, ?_, hc, fun t => exp_ne_zero (M t), ?_⟩
  · intro t
    rw [hM]
    have hz : circleMap 0 R⁻¹ (2 * Real.pi * (t : ℝ)) ≠ 0 :=
      circleMap_ne_center (inv_ne_zero hRp.ne')
    simp only [reciprocal, ite_eq_right hz]
    change (h (circleMap 0 R (2 * Real.pi * (unitInterval.symm t : ℝ))))⁻¹ = _
    congr 2
    simp only [circleMap, zero_add, ofReal_mul, ofReal_inv, ofReal_sub, ofReal_one,
      ofReal_ofNat, unitInterval.coe_symm_eq, mul_inv]
    rw [show ((2 : ℂ) * (Real.pi : ℂ) * (1 - ((t : ℝ) : ℂ)) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I - (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I) by ring,
      exp_sub, exp_two_pi_mul_I, one_div, inv_inv]
  · have hj := winding_log_jump η 0 M hc (fun t => by simp [η])
    have hLjump := winding_log_jump γ 0 L hclosed hL
    rw [hwind] at hLjump
    apply turn_cast_injective
    rw [← hj, ← hLjump]
    simp [M]
    ring

end YeChenExp
