import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtStraightGraph
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ContDiff

namespace YeChenII

open DiskSpec CoefficientSpec QcSpec QcIntegrationSpec RtCylDataSpec RtStraightGraphSpec
open D12Complex (SphereCoordinate)
open private sphere_chart_quasiMeasurePreserving from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass

private theorem cylinderFixedTriple_injective : Function.Injective cylinderFixedTriple := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [cylinderFixedTriple, DiskSpec.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereFinite, D12Complex.sphereInfty]

private theorem cylinder_fixes_infinity {β : SphereCoefficient univ} {H : S ≃ₜ S}
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    H sphereInfty = sphereInfty :=
  hH.1.2.2 2

private theorem cylinder_fixes_zero {β : SphereCoefficient univ} {H : S ≃ₜ S}
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    H (sphereFinite 0) = sphereFinite 0 :=
  hH.1.2.2 0

private theorem cylinder_fixes_one {β : SphereCoefficient univ} {H : S ≃ₜ S}
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    H (sphereFinite 1) = sphereFinite 1 :=
  hH.1.2.2 1

private theorem cylinder_sphere_plane {H : S ≃ₜ S}
    (hInf : H sphereInfty = sphereInfty) (z : ℂ) :
    sphereFinite (cylinderPlaneMap H z) = H (sphereFinite z) :=
  finiteChart.left_inv (fun h => OnePoint.coe_ne_infty z (H.injective (h.trans hInf.symm)))

private theorem cylinder_plane_inverse {H : S ≃ₜ S}
    (hInf : H sphereInfty = sphereInfty) (z : ℂ) :
    cylinderPlaneMap H.symm (cylinderPlaneMap H z) = z := by
  change DiskSpec.finiteChart (H.symm (sphereFinite (cylinderPlaneMap H z))) = z
  rw [cylinder_sphere_plane hInf z, H.symm_apply_apply]
  exact finiteChart.right_inv (by simp [D12Complex.finiteChart])

private theorem cylinder_plane_period {k : ℝ} {μ : ℂ → ℂ}
    {β : SphereCoefficient univ} {H : S ≃ₜ S} (hk : k < 1)
    (hβ : ∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ k)
    (hμ : CylinderSphereCoefficient μ β) (hp : Function.Periodic μ 1)
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    ∀ z : ℂ, cylinderPlaneMap H (z + 1) = cylinderPlaneMap H z + 1 := by
  have hcoe : (fun z : ℂ => β (sphereFinite z)) =ᵐ[planeArea] μ := by
    exact (sphere_chart_quasiMeasurePreserving SphereCoordinate.finite).ae hμ
  have hshift : (fun z : ℂ => β (sphereFinite (z + 1))) =ᵐ[planeArea]
      (fun z => μ (z + 1)) := by
    exact (measurePreserving_add_right (volume : Measure ℂ) (1 : ℂ)).quasiMeasurePreserving.ae_eq_comp hcoe
  have hper : ∀ᵐ z ∂planeArea, β (sphereFinite (z + 1)) = β (sphereFinite z) := by
    filter_upwards [hcoe, hshift] with z hz hz'
    exact hz'.trans ((hp z).trans hz.symm)
  obtain ⟨b, _, hb⟩ := beltrami_conjugates_period hk hβ hH
    (cylinder_fixes_infinity hH) one_ne_zero hper
  have h1 := hb 0
  rw [zero_add, cylinder_fixes_one hH, cylinder_fixes_zero hH] at h1
  have hb1 : b = 1 := by
    simpa [DiskSpec.finiteChart, D12Complex.finiteChart, DiskSpec.sphereFinite] using
      (OnePoint.coe_injective h1).symm
  intro z
  rw [hb1] at hb
  change finiteChart (H (sphereFinite (z + 1))) = cylinderPlaneMap H z + 1
  rw [hb z]
  simp [cylinderPlaneMap, DiskSpec.finiteChart, D12Complex.finiteChart, DiskSpec.sphereFinite]

private theorem cylinder_window_subset {T : CylinderTrajectory} {H : S ≃ₜ S}
    {t : ℝ} (ht : t ∈ T.time.withEnds) (hInf : H sphereInfty = sphereInfty)
    (he : CylinderIncrementBounds H (1 / 2)) :
    closedBall (cylinderPlaneMap H (imaginaryTime t)) 12 ⊆
      cylinderPlaneMap H '' interpolationRectangle T := by
  intro z hz
  let p := imaginaryTime t
  let u := z - cylinderPlaneMap H p
  have hu : ‖u‖ ≤ 12 := by
    simpa [u, p, mem_closedBall, dist_eq_norm] using hz
  have he' := (he p u (by rw [mem_closedBall_zero_iff]; linarith)).2
  rw [show cylinderPlaneMap H p + u = z by simp [u]] at he'
  let v := cylinderPlaneMap H.symm z - p
  have hv : ‖v‖ ≤ 25 / 2 := by
    have h := norm_add_le (v - u) u
    rw [sub_add_cancel] at h
    change ‖v - u‖ ≤ (1 : ℝ) / 2 at he'
    linarith
  have hre : (cylinderPlaneMap H.symm z).re = v.re := by
    simp [v, p, imaginaryTime, Complex.mul_re]
  have him : (cylinderPlaneMap H.symm z).im = t + v.im := by
    simp [v, p, imaginaryTime, Complex.mul_im]
  have hr := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv))
  have hi := (abs_le.mp ((Complex.abs_im_le_norm v).trans hv))
  refine ⟨cylinderPlaneMap H.symm z, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [him]
    exact ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [hi.1]))
  · rw [him]
    exact (EReal.coe_lt_coe_iff.mpr (by linarith [hi.2])).trans_le ht.2
  · rw [hre]
    linarith [hr.1]
  · rw [hre]
    linarith [hr.2]
  · exact cylinder_plane_inverse (H.symm_apply_eq.mpr hInf.symm) z

open private sphere_uniform_limit_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass

private theorem cylinder_small_solutions_tendsto
    (β : ℕ → SphereCoefficient univ) (H : ℕ → S ≃ₜ S) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hb' : ∀ n, b n ≤ 1 / 2)
    (hβ : ∀ n, ∀ᵐ p ∂sphericalArea, ‖β n p‖ ≤ b n)
    (hH : ∀ n, NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple (β n) (H n))
    (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => cylinderPlaneMap (H n)) id atTop K ∧
      TendstoUniformlyOn (fun n => cylinderPlaneMap (H n).symm) id atTop K := by
  have hm : TendstoInMeasure sphericalArea (fun n p => β n p) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, b n < ε := hb.eventually (gt_mem_nhds hε)
    refine tendsto_const_nhds.congr' (hsmall.mono fun n hn => ?_)
    have hz : ∀ᵐ p ∂sphericalArea, p ∉ {p | ε ≤ ‖β n p - 0‖} := by
      filter_upwards [hβ n] with p hp
      exact not_le.mpr (by simpa using hp.trans_lt hn)
    symm
    simpa only [ae_iff, not_not, mem_ofPred_eq] using hz
  have hzero : (fun _ : S => (0 : ℂ)) =ᵐ[sphericalArea]
      (fun p => (0 : SphereCoefficient univ) p) := by
    change (0 : S → ℂ) =ᵐ[sphericalArea] (fun p => (0 : SphereCoefficient univ) p)
    simpa only [Measure.restrict_univ] using
      (AEEqFun.coeFn_zero (α := S) (β := ℂ) (μ := sphericalArea.restrict univ)).symm
  obtain ⟨L, hL, hlim, hlim'⟩ := normalized_beltrami_continuity
    (1 / 2) cylinderFixedTriple cylinderFixedTriple β 0 H (by norm_num)
    (fun n => (hβ n).mono fun p hp => hp.trans (hb' n)) (hm.congr_right hzero) hH
  have hLid := normalized_zero_beltrami hL
  have hLinv : (⇑L.symm : S → S) = id := by
    funext x
    exact (congrFun hLid (L.symm x)).symm.trans (L.apply_symm_apply x)
  rw [hLid] at hlim
  rw [hLinv] at hlim'
  have hdom : K ⊆ sphereMapCoordinateDomain univ (id : S → S) .finite .finite := by
    intro z hz
    exact ⟨⟨mem_univ _, mem_univ _⟩, OnePoint.coe_ne_infty z⟩
  constructor
  · have h := (sphere_uniform_limit_chart (fun n => (H n).continuous) hlim
      .finite .finite hK hdom).2
    exact h
  · have h := (sphere_uniform_limit_chart (fun n => (H n).symm.continuous) hlim'
      .finite .finite hK hdom).2
    exact h

private theorem cylinder_windows_value {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {H : S ≃ₜ S} {t η e : ℝ} (ht : t ∈ T.time.withEnds)
    (hJ : StraightGraphInput r T J η) (he : CylinderIncrementBounds H e)
    (hsmall : e ≤ 1) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 13) :
    ‖(J (cylinderPlaneMap H.symm (cylinderPlaneMap H (imaginaryTime t) + u)) -
      T.w t) / T.d r t - u‖ ≤ η + e := by
  let p := imaginaryTime t
  let v := cylinderPlaneMap H.symm (cylinderPlaneMap H p + u) - p
  have hv : ‖v - u‖ ≤ e := (he p u hu).2
  have hv14 : v ∈ closedBall (0 : ℂ) 14 := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    have h := norm_add_le (v - u) u
    rw [sub_add_cancel] at h
    linarith
  let j := fun x : ℂ => (J (p + x) - T.w t) / T.d r t
  have hj : ‖j v - v‖ ≤ η := (hJ.2.2.2.2.2.2 t ht).2 v hv14 |>.1
  have h := norm_add_le (j v - v) (v - u)
  rw [sub_add_sub_cancel] at h
  have ht' := h.trans (add_le_add hj hv)
  simpa [j, v, p] using ht'

private theorem cylinder_near_id_injOn {f : ℂ → ℂ} {B : Set ℂ} {e : ℝ}
    (hB : Convex ℝ B) (hf : ∀ z ∈ B, DifferentiableAt ℂ f z)
    (he : ∀ z ∈ B, ‖deriv f z - 1‖ ≤ e) (he' : e < 1) :
    InjOn f B := by
  intro x hx y hy hxy
  have hdiff : ∀ z ∈ B, DifferentiableAt ℂ (fun z => f z - z) z :=
    fun z hz => (hf z hz).sub differentiableAt_id
  have hderiv : ∀ z ∈ B, ‖deriv (fun z => f z - z) z‖ ≤ e := by
    intro z hz
    rw [show (fun z => f z - z) = f - id by rfl, deriv_sub (hf z hz) differentiableAt_id, deriv_id]
    exact he z hz
  have h := hB.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hx hy
  have hnorm : ‖(f y - y) - (f x - x)‖ = ‖y - x‖ := by
    rw [hxy]
    rw [show f y - y - (f y - x) = -(y - x) by ring, norm_neg]
  rw [hnorm] at h
  by_contra hn
  exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))) he')) h

private theorem cylinder_derivative_estimate {f : ℂ → ℂ} {p : ℂ} {r e : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall p r))
    (hb : ∀ z ∈ sphere p r, ‖f z - f p - (z - p)‖ ≤ e) :
    ‖deriv f p - 1‖ ≤ e / r := by
  let g := fun z => f z - f p - (z - p)
  have hg : DifferentiableOn ℂ g (closedBall p r) :=
    (hf.sub_const _).sub (differentiableOn_id.sub_const _)
  have hdc : DiffContOnCl ℂ g (ball p r) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hb
  have hfp : DifferentiableAt ℂ f p :=
    (hf.mono ball_subset_closedBall p (mem_ball_self hr)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hD : HasDerivAt g (deriv f p - 1) p :=
    (hfp.hasDerivAt.sub_const _).sub ((hasDerivAt_id p).sub_const _)
  rwa [hD.deriv] at h

private theorem cylinder_axis_derivative {H : S ≃ₜ S}
    {e : ℝ} (he : CylinderIncrementBounds H e)
    (hhol : ∀ t : ℝ, DifferentiableOn ℂ (cylinderPlaneMap H)
      (closedBall (imaginaryTime t) (1 / 8))) :
    ∀ t : ℝ, ‖deriv (cylinderPlaneMap H) (imaginaryTime t) - 1‖ ≤ 8 * e := by
  intro t
  let p := imaginaryTime t
  have h := cylinder_derivative_estimate (by norm_num : (0 : ℝ) < 1 / 8) (hhol t)
    (e := e) (fun z hz => ?_)
  · convert h using 1
    ring
  · let u := z - p
    have hu : u ∈ closedBall (0 : ℂ) 13 := by
      rw [mem_closedBall_zero_iff]
      rw [mem_sphere, dist_eq_norm] at hz
      change ‖z - p‖ ≤ 13
      linarith
    have hz' : p + u = z := by simp [u]
    simpa only [hz'] using (he p u hu).1

private theorem cylinder_window_translation {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {H : S ≃ₜ S} {η : ℝ} (hJ : StraightGraphInput r T J η)
    (hInf : H sphereInfty = sphereInfty) (he : CylinderIncrementBounds H (1 / 2))
    (hH : ∀ z : ℂ, cylinderPlaneMap H (z + 1) = cylinderPlaneMap H z + 1)
    {t : ℝ} (ht : t ∈ T.time.withEnds) {z : ℂ}
    (hz : z ∈ ball (cylinderPlaneMap H (imaginaryTime t)) 9) :
    r.iterate r.k (J (cylinderPlaneMap H.symm z)) =
      sphereFinite (J (cylinderPlaneMap H.symm (z + 1))) := by
  let U := interpolationRectangle T
  let p := cylinderPlaneMap H (imaginaryTime t)
  have hInv := cylinder_plane_inverse hInf
  have hInv' (v : ℂ) : cylinderPlaneMap H (cylinderPlaneMap H.symm v) = v :=
    cylinder_plane_inverse (H.symm_apply_eq.mpr hInf.symm) v
  have hz' : z ∈ closedBall p 12 := by
    have h₁ : dist z p < 9 := hz
    exact mem_closedBall.2 (by linarith)
  have hz₁ : z + 1 ∈ closedBall p 12 := by
    have h₁ : dist z p < 9 := hz
    have hh := dist_triangle (z + 1) z p
    rw [show dist (z + 1) z = 1 by rw [dist_eq_norm, add_sub_cancel_left, norm_one]] at hh
    exact mem_closedBall.2 (by linarith)
  have hin (w : ℂ) (hw : w ∈ closedBall p 12) : cylinderPlaneMap H.symm w ∈ U := by
    obtain ⟨v, hv, rfl⟩ := cylinder_window_subset ht hInf he hw
    simpa [hInv] using hv
  have hperiod : cylinderPlaneMap H.symm z + 1 = cylinderPlaneMap H.symm (z + 1) := by
    have h := congrArg (cylinderPlaneMap H.symm) (hH (cylinderPlaneMap H.symm z))
    rwa [hInv, hInv'] at h
  have hz₂ : cylinderPlaneMap H.symm z + 1 ∈ U := hperiod.symm ▸ hin (z + 1) hz₁
  simpa only [hperiod] using hJ.2.2.2.2.2.1 _ (hin z hz') hz₂

open Germs
open GermSpec (Model Holomorphic)
open private coefficient_in_chart_congr weak_eq_congr_coefficient inverse_coordinate_holomorphic
  inverse_coordinate_inj nonconstant_plane_source_of_inj pull_inverse_coordinate sphere_translation
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
open private chart_open chart_inverse_open_preimage holomorphic_restrict holomorphic_id
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private ae_sphericalArea_of_ae_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private holomorphic_homeomorph_eq_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration

private theorem cylinder_precompose_weak {β γ : SphereCoefficient univ} {F T : S → S}
    (hF : QcSpec.SphereWeakBeltrami univ β F) (hT : DiskSpec.SphereUnivalentOn univ T)
    (hγ : CoefficientSpec.sphereBeltramiPull T β =ᵐ[sphericalArea.restrict univ] γ) :
    QcSpec.SphereWeakBeltrami univ γ (F ∘ T) := by
  have hTo := (holomorphic_iff (M := .sphere) (N := .sphere) univ T).1 hT.1
  have hTc : ContinuousOn T univ := fun z hz => (hTo.2 z hz).1.continuousWithinAt
  refine ⟨isOpen_univ, hF.2.1.comp hTc (mapsTo_univ _ _), fun c d => ?_⟩
  let V := QcSpec.sourceCoordinateDomain univ c
  let Y := T ∘ (D12Complex.sphereCoordinate c).symm
  have hV : IsOpen V := chart_inverse_open_preimage (M := .sphere) c isOpen_univ
  have hc : Holomorphic (M := .plane) (N := .sphere) V (D12Complex.sphereCoordinate c).symm :=
    holomorphic_restrict (inverse_coordinate_holomorphic c) hV (subset_univ _)
  have hY : DiskSpec.PlaneSphereUnivalentOn V Y := by
    refine ⟨holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hc hT.1
      (mapsTo_univ _ _), ?_⟩
    exact fun _ _ _ _ h => inverse_coordinate_inj c (hT.2 trivial trivial h)
  have hp := beltrami_in_local_coordinate hF hY (mapsTo_univ _ _)
  let B := QcSpec.sphereMapCoordinateDomain univ (F ∘ T) c d
  have hpull := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
    (β : S → ℂ) hc (nonconstant_plane_source_of_inj (N := .sphere) hV
      (inverse_coordinate_inj c).injOn) hT.1 (mapsTo_univ _ _)
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1,
    coefficientPull_coordinates.2.2, pull_inverse_coordinate] at hpull
  have he := coefficient_in_chart_congr isOpen_univ hγ c hV Subset.rfl
  exact weak_eq_congr_coefficient (hp.2.2 d)
    ((hpull.trans he).filter_mono (ae_mono (Measure.restrict_mono
      (show B ⊆ V from inter_subset_left) le_rfl)))

private theorem cylinder_translation_homeomorph (a : ℂ) :
    ∃ T : S ≃ₜ S, DiskSpec.SphereUnivalentOn univ T ∧
      T sphereInfty = sphereInfty ∧ ∀ z, T (sphereFinite z) = sphereFinite (z + a) := by
  obtain ⟨T, hT, hbij, hinf, hfin⟩ := sphere_translation a
  have hTo := (holomorphic_iff (M := .sphere) (N := .sphere) univ T).1 hT.1
  have hc : Continuous T := continuousOn_univ.mp fun x hx =>
    (hTo.2 x hx).1.continuousWithinAt
  let E : S ≃ S := Equiv.ofBijective T hbij
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := E) hc, hT, hinf, hfin⟩

private theorem cylinder_translate_coefficient {β : SphereCoefficient univ}
    {k : ℝ} (hβ : ∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ k) {T : S ≃ₜ S} {a : ℂ}
    (hfin : ∀ z, T (sphereFinite z) = sphereFinite (z + a)) :
    ∃ γ : SphereCoefficient univ,
      (∀ᵐ p ∂sphericalArea, ‖γ p‖ ≤ k) ∧
      CoefficientSpec.sphereBeltramiPull T β =ᵐ[sphericalArea.restrict univ] γ := by
  classical
  let γ : SphereCoefficient univ :=
    AEEqFun.mk (fun p => β (T p)) (β.measurable.comp T.continuous.measurable).aestronglyMeasurable
  have hγ : (γ : S → ℂ) =ᵐ[sphericalArea] (fun p => β (T p)) := by
    simpa only [Measure.restrict_univ] using (AEEqFun.coeFn_mk _ _ :
      (γ : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun p => β (T p)))
  have hshift : ∀ᵐ z ∂planeArea, ‖β (sphereFinite (z + a))‖ ≤ k :=
    (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae
      ((sphere_chart_quasiMeasurePreserving .finite).ae hβ)
  have hshift' : ∀ᵐ p ∂sphericalArea, ‖β (T p)‖ ≤ k :=
    ae_sphericalArea_of_ae_finite (hshift.mono fun z hz => by rwa [hfin])
  refine ⟨γ, ?_, ?_⟩
  · filter_upwards [hγ, hshift'] with p hp hbound
    rwa [hp]
  · suffices h : CoefficientSpec.sphereBeltramiPull T β =ᵐ[sphericalArea] γ by
      simpa only [Measure.restrict_univ] using h
    have hFactor : CoefficientSpec.sphereBeltramiPull T β =ᵐ[sphericalArea] (fun p => β (T p)) := by
      apply ae_sphericalArea_of_ae_finite
      have hcomp : DiskSpec.finiteChart ∘ (T ∘ DiskSpec.sphereFinite) = fun z => z + a := by
        funext z
        change DiskSpec.finiteChart (T (sphereFinite z)) = _
        rw [hfin]
        rfl
      exact Eventually.of_forall fun z => by
        change β (T (sphereFinite z)) * CoefficientSpec.planeSphereBeltramiFactor
          (T ∘ DiskSpec.sphereFinite) z = β (T (sphereFinite z))
        unfold CoefficientSpec.planeSphereBeltramiFactor
        change β (T (sphereFinite z)) * (if T (sphereFinite z) = sphereInfty then 0 else
          CoefficientSpec.beltramiPullValue (deriv (DiskSpec.finiteChart ∘
            (T ∘ DiskSpec.sphereFinite)) z) 1) = _
        have hd : deriv (fun w : ℂ => w + a) z = 1 := by
          simpa only [id_eq] using ((hasDerivAt_id z).add_const a).deriv
        rw [hcomp, hd, hfin]
        simp [OnePoint.coe_ne_infty, CoefficientSpec.beltramiPullValue, D12Complex.sphereFinite,
          D12Complex.sphereInfty]
    exact hFactor.trans hγ.symm

private theorem cylinder_recenter_solution {β : SphereCoefficient univ} {H : S ≃ₜ S} {k : ℝ}
    (hk : k < 1) (hb : ∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ k)
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H)
    (hper : ∀ z : ℂ, cylinderPlaneMap H (z + 1) = cylinderPlaneMap H z + 1) (a : ℂ) :
    ∃ (γ : SphereCoefficient univ) (K : S ≃ₜ S),
      (∀ᵐ p ∂sphericalArea, ‖γ p‖ ≤ k) ∧
      NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple γ K ∧
      ∀ u, cylinderPlaneMap K u = cylinderPlaneMap H (a + u) - cylinderPlaneMap H a := by
  obtain ⟨T, hT, hTi, hTf⟩ := cylinder_translation_homeomorph a
  obtain ⟨Q, hQ, hQi, hQf⟩ := cylinder_translation_homeomorph (-cylinderPlaneMap H a)
  obtain ⟨γ, hγ, hγeq⟩ := cylinder_translate_coefficient hb hTf
  obtain ⟨K, hK, _⟩ := normalized_beltrami k cylinderFixedTriple cylinderFixedTriple γ
    hk cylinderFixedTriple_injective cylinderFixedTriple_injective hγ
  let B := (K.symm.trans T |>.trans H).trans Q
  have hweak := cylinder_precompose_weak hH.2.2 hT hγeq
  have hrestr := (AEEqFun.coeFn_mk _ _ : (TransitionSpec.restrictCoefficient γ univ : S → ℂ)
    =ᵐ[sphericalArea.restrict univ] γ)
  have hwe' : QcSpec.SphereWeakBeltrami univ (TransitionSpec.restrictCoefficient γ univ)
      (H ∘ T) := by
    refine ⟨hweak.1, hweak.2.1, fun c d => ?_⟩
    have hv : IsOpen (QcSpec.sourceCoordinateDomain univ c) :=
      chart_inverse_open_preimage (M := .sphere) c isOpen_univ
    exact weak_eq_congr_coefficient (hweak.2.2 c d)
      ((coefficient_in_chart_congr isOpen_univ hrestr.symm c hv Subset.rfl).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))
  have hhol := normalized_beltrami_sphere_transition k cylinderFixedTriple cylinderFixedTriple
    γ K hk hγ hK univ (H ∘ T) hwe'
  rw [image_univ, K.surjective.range_eq] at hhol
  have hBhol : DiskSpec.SphereHolomorphicOn univ B := by
    change DiskSpec.SphereHolomorphicOn univ (Q ∘ ((H ∘ T) ∘ K.symm))
    exact holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere) hhol hQ.1 (mapsTo_univ _ _)
  have hB : ∀ u, B (K (sphereFinite u)) =
      sphereFinite (cylinderPlaneMap H (u + a) - cylinderPlaneMap H a) := by
    intro u
    change Q (H (T (K.symm (K (sphereFinite u))))) = _
    rw [K.symm_apply_apply, hTf, ← cylinder_sphere_plane (cylinder_fixes_infinity hH), hQf, sub_eq_add_neg]
  have hBid := holomorphic_homeomorph_eq_id B hBhol cylinderFixedTriple
    cylinderFixedTriple_injective (fun i => by
      fin_cases i
      · change B (sphereFinite 0) = sphereFinite 0
        calc
          B (sphereFinite 0) = B (K (sphereFinite 0)) := congrArg B (cylinder_fixes_zero hK).symm
          _ = sphereFinite 0 := by rw [hB, zero_add, sub_self]
      · change B (sphereFinite 1) = sphereFinite 1
        calc
          B (sphereFinite 1) = B (K (sphereFinite 1)) := congrArg B (cylinder_fixes_one hK).symm
          _ = sphereFinite 1 := by rw [hB, add_comm (1 : ℂ), hper]; simp
      · change Q (H (T (K.symm sphereInfty))) = sphereInfty
        rw [K.symm_apply_eq.mpr (cylinder_fixes_infinity hK).symm, hTi,
          cylinder_fixes_infinity hH, hQi])
  refine ⟨γ, K, hγ, hK, fun u => ?_⟩
  have he := (congrFun hBid (K (sphereFinite u))).symm.trans (hB u)
  rw [← cylinder_sphere_plane (cylinder_fixes_infinity hK)] at he
  simpa [add_comm a u] using (OnePoint.coe_injective he)

theorem cylinder_periodic_increment_bounds : cylinder_periodic_increment_bounds_type := by
  intro ε hε
  by_contra h
  push Not at h
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hb (n : ℕ) : b n ∈ Ioo (0 : ℝ) 1 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  choose β H hbβ hH hper hbad using (fun n => h (b n) (hb n))
  have hbad' (n : ℕ) : ∃ a, ∃ u ∈ closedBall (0 : ℂ) 13,
      ¬ (‖cylinderPlaneMap (H n) (a + u) - cylinderPlaneMap (H n) a - u‖ ≤ ε ∧
      ‖cylinderPlaneMap (H n).symm (cylinderPlaneMap (H n) a + u) - a - u‖ ≤ ε) := by
    simpa only [CylinderIncrementBounds, not_forall, Classical.not_imp, exists_prop] using hbad n
  choose a u hu hu' using hbad'
  choose γ K hγ hK hcenter using fun n =>
    cylinder_recenter_solution (hb n).2 (hbβ n) (hH n) (hper n) (a n)
  have hbLim : Tendsto b atTop (𝓝 0) := by
    simpa [b, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbHalf (n : ℕ) : b n ≤ 1 / 2 := by
    dsimp [b]
    have hn : (0 : ℝ) ≤ n := by positivity
    gcongr
    linarith
  obtain ⟨hKlim, hKinvlim⟩ := cylinder_small_solutions_tendsto γ K b hbLim hbHalf hγ hK
    (closedBall 0 13) (isCompact_closedBall _ _)
  have hidinv (n : ℕ) (v : ℂ) :
      cylinderPlaneMap (K n).symm v =
      cylinderPlaneMap (H n).symm (cylinderPlaneMap (H n) (a n) + v) - a n := by
    let u' := cylinderPlaneMap (K n).symm v
    have hc := hcenter n u'
    have hInvK : cylinderPlaneMap (K n) u' = v :=
      cylinder_plane_inverse ((K n).symm_apply_eq.mpr (cylinder_fixes_infinity (hK n)).symm) v
    rw [hInvK, eq_sub_iff_add_eq, add_comm v] at hc
    have hc' := congrArg (cylinderPlaneMap (H n).symm) hc
    rw [cylinder_plane_inverse (cylinder_fixes_infinity (hH n))] at hc'
    rw [hc']
    change u' = a n + u' - a n
    ring
  have hf := Metric.tendstoUniformlyOn_iff.mp hKlim ε hε
  have hg := Metric.tendstoUniformlyOn_iff.mp hKinvlim ε hε
  obtain ⟨n, hn, hn'⟩ := (hf.and hg).exists
  apply hu' n
  constructor
  · have h := (hn (u n) (hu n)).le
    rw [dist_comm, dist_eq_norm, id_eq, hcenter] at h
    exact h
  · have h := (hn' (u n) (hu n)).le
    rw [dist_comm, dist_eq_norm, id_eq, hidinv] at h
    exact h

private theorem cylinder_strip_open (T : CylinderTrajectory) :
    IsOpen (T.time.strip 16) :=
  (isOpen_lt continuous_const
    (continuous_coe_real_ereal.comp (Complex.continuous_im.add_const _))).inter
    (isOpen_lt (continuous_coe_real_ereal.comp (Complex.continuous_im.sub continuous_const)) continuous_const)

private theorem interpolationRectangle_open (T : CylinderTrajectory) :
    IsOpen (interpolationRectangle T) :=
  (cylinder_strip_open T).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

private theorem cylinder_dilatation_continuous {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {η : ℝ} (hJ : StraightGraphInput r T J η) :
    ContinuousOn (interpolationDilatation J) (interpolationRectangle T) := by
  have hD := hJ.2.2.1.continuousOn_fderiv_of_isOpen (interpolationRectangle_open T)
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hx : ContinuousOn (QcSpec.planePartial 1 J) (interpolationRectangle T) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hD
  have hy : ContinuousOn (QcSpec.planePartial Complex.I J) (interpolationRectangle T) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hD
  have hIy := (continuousOn_const (c := Complex.I)).mul hy
  exact ((hx.add hIy).div_const _).div ((hx.sub hIy).div_const _) (fun z hz => (hJ.2.2.2.1 z hz).1)

private theorem cylinder_rect_shift {T : CylinderTrajectory} {z : ℂ} (hz : z ∈ T.time.strip 16)
    {x : ℝ} (hlo : -16 < x) (hhi : x < 17) :
    (x : ℂ) + (z.im : ℂ) * Complex.I ∈ interpolationRectangle T := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [RtCylDataSpec.CylinderInterval.strip, Complex.mul_im] using hz
  · simpa [Complex.mul_re] using hlo
  · simpa [Complex.mul_re] using hhi

private theorem cylinder_extension_of_local_period {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {η : ℝ} (hJ : StraightGraphInput r T J η) (hη : 0 ≤ η)
    (hp : ∀ z ∈ interpolationRectangle T, z + 1 ∈ interpolationRectangle T →
      interpolationDilatation J (z + 1) = interpolationDilatation J z) :
    ∃ μ, CylinderCoefficientExtension T J μ ∧ ∀ z, ‖μ z‖ ≤ η := by
  classical
  let red (z : ℂ) : ℂ := (Int.fract z.re : ℝ) + (z.im : ℂ) * Complex.I
  let U := interpolationRectangle T
  let m := interpolationDilatation J
  let μ := (U.indicator m) ∘ red
  have hrm : Measurable red :=
    (Complex.continuous_ofReal.measurable.comp (measurable_fract.comp
      Complex.continuous_re.measurable)).add
      ((Complex.continuous_ofReal.measurable.comp Complex.continuous_im.measurable).mul_const _)
  have hU := interpolationRectangle_open T
  have hinside {z : ℂ} (hz : z ∈ T.time.strip 16) : red z ∈ U :=
    cylinder_rect_shift hz (lt_of_lt_of_le (by norm_num) (Int.fract_nonneg z.re))
      ((Int.fract_lt_one z.re).trans (by norm_num))
  have houtside {z : ℂ} (hz : z ∉ T.time.strip 16) : red z ∉ U := by
    intro h
    apply hz
    simpa [red, RtCylDataSpec.CylinderInterval.strip, Complex.mul_im] using h.1
  have hp' (z : ℂ) : red (z + 1) = red z := by
    simp [red, Int.fract_add_one]
  have hs {z : ℂ} (hz : z ∈ U) : m z = m (red z) := by
    let x := Int.fract z.re
    have hx₀ : 0 ≤ x := Int.fract_nonneg _
    have hx₁ : x < 1 := Int.fract_lt_one _
    have he : z.re = x + (⌊z.re⌋ : ℤ) := (Int.fract_add_floor z.re).symm
    let v (n : ℤ) : ℂ := ((x + n : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
    have huv (n : ℤ) (hn₁ : -(16 : ℝ) < x + n) (hn₂ : x + n < 17) : v n ∈ U :=
      cylinder_rect_shift hz.1 hn₁ hn₂
    have hv (n : ℤ) : v (n + 1) = v n + 1 := by
      dsimp [v]
      push_cast
      ring
    have hm (n : ℤ) (hn₁ : -(16 : ℝ) < x + n) (hn₂ : x + n < 17) :
        m (v n) = m (v 0) := by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        have hn : (0 : ℝ) ≤ n := by positivity
        have hl : -(16 : ℝ) < x + (n : ℝ) := by linarith
        have hu' : x + (n : ℝ) < 17 := by
          push_cast at hn₂
          linarith
        have hprev : v n ∈ U := huv n (by push_cast; exact hl) (by push_cast; exact hu')
        rw [hv]
        exact (hp _ hprev (hv (n : ℤ) ▸ huv (n + 1) hn₁ hn₂)).trans
          (ih (by push_cast; exact hl) (by push_cast; exact hu'))
      | pred n ih =>
        have hn : (0 : ℝ) ≤ n := by positivity
        have hl : -(16 : ℝ) < x - (n : ℝ) := by
          push_cast at hn₁
          linarith
        have hu' : x - (n : ℝ) < 17 := by linarith
        have hl' : -(16 : ℝ) < x + (↑(-(n : ℤ)) : ℝ) := by
          simpa [sub_eq_add_neg] using hl
        have hu'' : x + (↑(-(n : ℤ)) : ℝ) < 17 := by
          simpa [sub_eq_add_neg] using hu'
        have hshift : v (-(n : ℤ) - 1) + 1 = v (-(n : ℤ)) := by
          rw [← hv, sub_add_cancel]
        have hh := hp _ (huv _ hn₁ hn₂) (hshift.symm ▸ huv (-(n : ℤ)) hl' hu'')
        rw [hshift] at hh
        exact hh.symm.trans (ih hl' hu'')
    have he' : v ⌊z.re⌋ = z := by
      rw [show v ⌊z.re⌋ = ((x + ⌊z.re⌋ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I by rfl, ← he]
      exact Complex.re_add_im z
    simpa only [he', show v 0 = red z by simp [v, red, x]] using hm ⌊z.re⌋
      (by rw [← he]; exact hz.2.1) (by rw [← he]; exact hz.2.2)
  have hmμ : Measurable μ := ((cylinder_dilatation_continuous hJ).measurable_piecewise
    (continuousOn_const (c := 0)) hU.measurableSet).comp hrm
  refine ⟨μ, ⟨hmμ, fun z => congrArg (U.indicator m) (hp' z), ?_, ?_⟩, ?_⟩
  · intro z hz
    exact (indicator_of_mem (hinside hz.1) m).trans (hs hz).symm
  · intro z hz
    exact indicator_of_notMem (houtside hz) m
  · intro z
    by_cases hz : z ∈ T.time.strip 16
    · simpa [μ, indicator_of_mem (hinside hz)] using (hJ.2.2.2.1 _ (hinside hz)).2
    · simpa [μ, indicator_of_notMem (houtside hz)] using hη

private theorem cylinder_local_dilatation_period {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {η : ℝ} (hJ : StraightGraphInput r T J η) :
    ∀ z ∈ interpolationRectangle T, z + 1 ∈ interpolationRectangle T →
      interpolationDilatation J (z + 1) = interpolationDilatation J z := by
  intro z hz hz₁
  let f := r.affineMap.map.val
  have hf : DiskSpec.SphereHolomorphicOn univ f := rat_holomorphic r.affineMap.map
  have hfₙ (n : ℕ) : DiskSpec.SphereHolomorphicOn univ (f^[n]) := by
    induction n with
    | zero => exact holomorphic_id (M := .sphere)
    | succ n ih =>
      rw [Function.iterate_succ]
      exact holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
        hf ih (mapsTo_univ _ _)
  have hstep := hJ.2.2.2.2.2.1 _ hz hz₁
  have htarget : (f^[r.k]) (sphereFinite (J z)) ∈
      (D12Complex.sphereCoordinate .finite).source := by
    change r.iterate r.k (J z) ≠ sphereInfty
    rw [hstep]
    exact OnePoint.coe_ne_infty _
  let G := r.finiteIterate r.k
  have hG : DifferentiableAt ℂ G (J z) := by
    have h := (D12Complex.sphereHolomorphicAt_iff_charts _ (sphereFinite (J z)) .finite .finite
      (OnePoint.coe_ne_infty _) htarget).1 ((hfₙ r.k).2 _ (mem_univ _))
    exact h.2.differentiableAt
  have hU := interpolationRectangle_open T
  have hregular (p : ℂ) (hp : p ∈ interpolationRectangle T) : DifferentiableAt ℝ J p :=
    (hJ.2.2.1.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
  have he : (fun w => J (w + 1)) =ᶠ[𝓝 z] (G ∘ J) := by
    filter_upwards [hU.mem_nhds hz, (continuous_id.add_const (1 : ℂ)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hz₁)] with w hw hw'
    have h := hJ.2.2.2.2.2.1 _ hw hw'
    exact (congrArg DiskSpec.finiteChart h).symm
  have hd : HasFDerivAt (fun w => J (w + 1)) ((fderiv ℝ J (z + 1))) z := by
    simpa [Function.comp_def] using (hregular (z + 1) hz₁).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (1 : ℂ))
  have hg := (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z (hregular z hz).hasFDerivAt
  have hpartial (v : ℂ) : QcSpec.planePartial v J (z + 1) =
      deriv G (J z) * QcSpec.planePartial v J z := by
    have hder := congrArg (fun A : ℂ →L[ℝ] ℂ => A v)
      (hd.fderiv.symm.trans (he.fderiv_eq.trans hg.fderiv))
    simpa [QcSpec.planePartial, mul_comm] using hder
  have hzEq : QcSpec.planeDz J (z + 1) = deriv G (J z) * QcSpec.planeDz J z := by
    simp only [QcSpec.planeDz, QcSpec.wirtingerZ, hpartial]
    ring
  have hbEq : QcSpec.planeDbar J (z + 1) = deriv G (J z) * QcSpec.planeDbar J z := by
    simp only [QcSpec.planeDbar, QcSpec.wirtingerBar, hpartial]
    ring
  have hne : deriv G (J z) ≠ 0 := left_ne_zero_of_mul
    (hzEq ▸ (hJ.2.2.2.1 (z + 1) hz₁).1)
  unfold interpolationDilatation
  rw [hbEq, hzEq, mul_div_mul_left _ _ hne]

open private liftedCoefficient liftedCoefficient_ae lifted_coefficient_bound
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private solution_approximation from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration
open private smooth_hasW12Derivatives from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private weak_dbar_test from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Transition
open private weak_eq_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
open private locallyIntegrable_of_l2 from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem cylinder_plane_continuous {H : S ≃ₜ S} (hInf : H sphereInfty = sphereInfty) :
    Continuous (cylinderPlaneMap H) := by
  apply continuousOn_univ.mp
  exact D12Complex.continuousOn_finiteCoordinate.comp
    (H.continuous.comp OnePoint.continuous_coe).continuousOn fun z hz =>
      fun h => OnePoint.coe_ne_infty z (H.injective (h.trans hInf.symm))

private theorem cylinder_finite_coefficient_ae {μ : ℂ → ℂ} {β : SphereCoefficient univ}
    (hβ : CylinderSphereCoefficient μ β) :
    CoefficientSpec.sphereCoefficientIn .finite β =ᵐ[planeArea] μ :=
  (sphere_chart_quasiMeasurePreserving .finite).ae hβ

private theorem cylinder_straightened_holomorphic {r : CylinderReturn} {T : CylinderTrajectory}
    {J μ : ℂ → ℂ} {η : ℝ} {β : SphereCoefficient univ} {H : S ≃ₜ S}
    (hJ : StraightGraphInput r T J η) (hμ : CylinderCoefficientExtension T J μ)
    (hβ : CylinderSphereCoefficient μ β) (hη : η < 1) (hb : ∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ η)
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    DiskSpec.HolomorphicOn (cylinderPlaneMap H '' interpolationRectangle T)
      (J ∘ cylinderPlaneMap H.symm) := by
  let U := interpolationRectangle T
  have hU := interpolationRectangle_open T
  have hInv : LeftInverse (cylinderPlaneMap H.symm) (cylinderPlaneMap H) :=
    cylinder_plane_inverse (cylinder_fixes_infinity hH)
  have hInv' : RightInverse (cylinderPlaneMap H.symm) (cylinderPlaneMap H) :=
    cylinder_plane_inverse (H.symm_apply_eq.mpr (cylinder_fixes_infinity hH).symm)
  have he : cylinderPlaneMap H '' U = (cylinderPlaneMap H.symm) ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change cylinderPlaneMap H.symm (cylinderPlaneMap H z) ∈ U
      rwa [hInv z]
    · intro hw
      exact ⟨cylinderPlaneMap H.symm w, hw, hInv' w⟩
  have hC : Continuous (cylinderPlaneMap H.symm) :=
    cylinder_plane_continuous (H.symm_apply_eq.mpr (cylinder_fixes_infinity hH).symm)
  refine ⟨by rw [he]; exact hU.preimage hC, fun w hw => ?_⟩
  let dx := QcSpec.planePartial 1 J
  let dy := QcSpec.planePartial Complex.I J
  have hD : QcSpec.HasW12Derivatives U J dx dy := smooth_hasW12Derivatives hU hJ.2.2.1
  have hβU := (cylinder_finite_coefficient_ae hβ).filter_mono
    (ae_mono (Measure.restrict_le_self (s := U)))
  have hp : ∀ᵐ z ∂planeArea.restrict U,
      QcSpec.wirtingerBar (dx z) (dy z) =
        CoefficientSpec.sphereCoefficientIn .finite β z * QcSpec.wirtingerZ (dx z) (dy z) := by
    filter_upwards [hβU, ae_restrict_mem hU.measurableSet] with z hz hzU
    change QcSpec.planeDbar J z = _ * QcSpec.planeDz J z
    rw [hz, hμ.2.2.1 hzU]
    exact (div_mul_cancel₀ _ (hJ.2.2.2.1 z hzU).1).symm
  obtain ⟨b, F, ha⟩ := solution_approximation hη hb hH
  have hfin : H.symm ((D12Complex.sphereCoordinate .finite).symm w) ∈
      (D12Complex.sphereCoordinate .finite).source :=
    fun h => OnePoint.coe_ne_infty w ((H.symm_apply_eq.mp h).trans (cylinder_fixes_infinity hH))
  rw [he] at hw
  obtain ⟨R, hR, K, hK, hKU, hrest⟩ := local_conformal_transition ha .finite .finite
    hJ.2.2.1.continuousOn hD hp w (mem_univ w) hfin hw
  exact (hrest.2 R hR le_rfl).1.2 w (mem_ball_self hR)

private def cylinderAxisBand : Set ℂ :=
  {z | |z.re| < 1 / 4}

private theorem cylinderAxisBand_open : IsOpen cylinderAxisBand :=
  isOpen_lt Complex.continuous_re.abs continuous_const

private theorem cylinder_axis_holomorphic {r : CylinderReturn} {T : CylinderTrajectory}
    {J μ : ℂ → ℂ} {η : ℝ} {β : SphereCoefficient univ} {H : S ≃ₜ S}
    (hJ : StraightGraphInput r T J η) (hμ : CylinderCoefficientExtension T J μ)
    (hβ : CylinderSphereCoefficient μ β)
    (hH : NormalizedBeltramiSolution cylinderFixedTriple cylinderFixedTriple β H) :
    DiskSpec.HolomorphicOn cylinderAxisBand (cylinderPlaneMap H) := by
  let V := cylinderAxisBand
  have hV : IsOpen V := cylinderAxisBand_open
  have hdom : V ⊆ QcSpec.sphereMapCoordinateDomain univ H .finite .finite := by
    intro z hz
    refine ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
    exact fun h => OnePoint.coe_ne_infty z (H.injective (h.trans (cylinder_fixes_infinity hH).symm))
  obtain ⟨dx, dy, hd, he⟩ := weak_eq_mono (hH.2.2.2.2 .finite .finite) hV hdom
  have hμ0 (z : ℂ) (hz : z ∈ V) : μ z = 0 := by
    have hx : |z.re| < 1 / 4 := hz
    by_cases h : z ∈ T.time.strip 16
    · have h' := abs_lt.mp hx
      have hU : z ∈ interpolationRectangle T := ⟨h, by linarith [h'.1], by linarith [h'.2]⟩
      exact (hμ.2.2.1 hU).trans (hJ.2.2.2.2.1 z hU hx)
    · exact hμ.2.2.2 h
  have he' : (fun z => QcSpec.wirtingerBar (dx z) (dy z)) =ᵐ[planeArea.restrict V]
      (0 : ℂ → ℂ) := by
    filter_upwards [he, ae_restrict_mem hV.measurableSet,
      (cylinder_finite_coefficient_ae hβ).filter_mono
        (ae_mono (Measure.restrict_le_self (s := V)))] with z hz hzV hzβ
    change QcSpec.wirtingerBar (dx z) (dy z) = 0
    rw [hz, hzβ, hμ0 z hzV, zero_mul]
  apply Weyl.holomorphic_of_continuous ?_
    (cylinder_plane_continuous (cylinder_fixes_infinity hH)).continuousOn
  refine ⟨hV, locallyIntegrable_of_l2 hV hd.1,
    locallyIntegrable_of_l2 hV (fun _ _ _ => MemLp.zero), fun φ hφ => ?_⟩
  refine (integral_congr_ae (he'.mono fun z hz => ?_)).trans (weak_dbar_test hd φ hφ)
  exact congrArg (fun v : ℂ => v * φ z) hz.symm

private theorem cylinder_axis_ball (t : ℝ) :
    closedBall (imaginaryTime t) (1 / 8) ⊆ cylinderAxisBand := by
  intro z hz
  let v := z - imaginaryTime t
  have hv : ‖v‖ ≤ 1 / 8 := by simpa [v, dist_eq_norm, mem_closedBall] using hz
  have hre : z.re = v.re := by simp [v, imaginaryTime, Complex.mul_re]
  change |z.re| < 1 / 4
  rw [hre]
  exact ((Complex.abs_re_le_norm v).trans hv).trans_lt (by norm_num)

private theorem cylinderInterval_uniqueDiff {L : CylinderInterval} (h0 : 0 ∈ L.interior) :
    UniqueDiffOn ℝ L.withEnds := by
  have hconv : Convex ℝ L.withEnds := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro x hx z hz y hy
    exact ⟨hx.1.trans (EReal.coe_le_coe hy.1), (EReal.coe_le_coe hy.2).trans hz.2⟩
  apply uniqueDiffOn_convex hconv
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ho : IsOpen L.interior :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).inter
      (isOpen_lt continuous_coe_real_ereal continuous_const)
  exact mem_of_superset (ho.mem_nhds h0) fun _ ht => ⟨ht.1.le, ht.2.le⟩

private def cylinderHeightInterval (T : CylinderTrajectory) (E : ℝ ≃o ℝ) : CylinderInterval :=
  let E' : EReal ≃o EReal := E.withTopCongr.withBotCongr
  ⟨E' T.time.lower, E' T.time.upper⟩

private theorem cylinderHeight_mem {T : CylinderTrajectory} {E : ℝ ≃o ℝ} {t : ℝ} :
    (E t ∈ (cylinderHeightInterval T E).interior ↔ t ∈ T.time.interior) ∧
    (E t ∈ (cylinderHeightInterval T E).withEnds ↔ t ∈ T.time.withEnds) := by
  let E' : EReal ≃o EReal := E.withTopCongr.withBotCongr
  change ((E' T.time.lower < E' (t : EReal) ∧ E' (t : EReal) < E' T.time.upper) ↔ _) ∧
    ((E' T.time.lower ≤ E' (t : EReal) ∧ E' (t : EReal) ≤ E' T.time.upper) ↔ _)
  simp [RtCylDataSpec.CylinderInterval.interior, RtCylDataSpec.CylinderInterval.withEnds]

private theorem cylinderHeight_endpoints (T : CylinderTrajectory) (E : ℝ ≃o ℝ)
    (s : CylinderEnd) :
    ((cylinderHeightInterval T E).infinite s ↔ T.time.infinite s) ∧
      ∀ t : ℝ, T.time.endpoint s = (t : EReal) →
        (cylinderHeightInterval T E).endpoint s = (E t : EReal) := by
  let E' : EReal ≃o EReal := E.withTopCongr.withBotCongr
  cases s
  · change (E' T.time.lower = ⊥ ↔ T.time.lower = ⊥) ∧
      ∀ t : ℝ, T.time.lower = (t : EReal) → E' T.time.lower = E' (t : EReal)
    exact ⟨by nth_rw 1 [← E'.map_bot]; exact E'.injective.eq_iff, fun _ h => congrArg E' h⟩
  · change (E' T.time.upper = ⊤ ↔ T.time.upper = ⊤) ∧
      ∀ t : ℝ, T.time.upper = (t : EReal) → E' T.time.upper = E' (t : EReal)
    exact ⟨by nth_rw 1 [← E'.map_top]; exact E'.injective.eq_iff, fun _ h => congrArg E' h⟩

private theorem cylinder_height_coordinates {H : S ≃ₜ S} {e : ℝ}
    (hH : DiskSpec.HolomorphicOn cylinderAxisBand (cylinderPlaneMap H))
    (he : CylinderIncrementBounds H e) (he₀ : 0 ≤ e) (he' : 8 * e < 1 / 2) :
    ∃ E : ℝ ≃o ℝ, ∀ t : ℝ,
      let a := deriv (cylinderPlaneMap H) (imaginaryTime t)
      let x := fun y : ℝ => (cylinderPlaneMap H (imaginaryTime (E.symm y))).re
      E t = (cylinderPlaneMap H (imaginaryTime t)).im ∧
      ContDiff ℝ ∞ (E : ℝ → ℝ) ∧ ContDiff ℝ ∞ x ∧
      HasDerivAt (E : ℝ → ℝ) a.re t ∧
      |a.re - 1| ≤ 8 * e ∧
      HasDerivAt x (-a.im / a.re) (E t) ∧
      |-a.im / a.re| ≤ 16 * e := by
  let A := cylinderPlaneMap H
  let L := A ∘ imaginaryTime
  let g := fun t : ℝ => (L t).im
  let X := fun t : ℝ => (L t).re
  let a := fun t : ℝ => deriv A (imaginaryTime t)
  have hd (t : ℝ) : DifferentiableAt ℂ A (imaginaryTime t) :=
    hH.2 _ (cylinder_axis_ball t (mem_closedBall_self (by norm_num)))
  have ha (t : ℝ) : ‖a t - 1‖ ≤ 8 * e :=
    cylinder_axis_derivative he (fun t z hz => (hH.2 z (cylinder_axis_ball t hz)).differentiableWithinAt) t
  have hg (t : ℝ) : HasDerivAt g (a t).re t := by
    have hI : HasDerivAt imaginaryTime Complex.I t := by
      change HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const Complex.I
    have hL := ((hd t).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hI
    simpa [g, L, a, Function.comp_def, Complex.mul_im, mul_comm] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hL
  have hX (t : ℝ) : HasDerivAt X (-(a t).im) t := by
    have hI : HasDerivAt imaginaryTime Complex.I t := by
      change HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const Complex.I
    have hL := ((hd t).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hI
    simpa [X, L, a, Function.comp_def, Complex.mul_re, mul_comm] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hL
  have hRe (t : ℝ) : |(a t).re - 1| ≤ 8 * e := by
    simpa using (Complex.abs_re_le_norm (a t - 1)).trans (ha t)
  have hIm (t : ℝ) : |(a t).im| ≤ 8 * e := by
    simpa using (Complex.abs_im_le_norm (a t - 1)).trans (ha t)
  have hpos (t : ℝ) : 1 / 2 < (a t).re := by
    linarith [(abs_le.mp (hRe t)).1]
  have hs : StrictMono g := strictMono_of_hasDerivAt_pos hg fun t => by linarith [hpos t]
  have hsl : StrictMono (fun t : ℝ => g t - t / 2) :=
    strictMono_of_hasDerivAt_pos
      (fun t => (hg t).sub ((hasDerivAt_id t).div_const 2))
      (fun t => by linarith [hpos t])
  have hgCont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hsS : Surjective g := by
    intro y
    let d := 2 * |y - g 0| + 2
    have hdp : 0 < d := by dsimp [d]; positivity
    have hl := hsl (show -d < 0 by linarith)
    have hu := hsl hdp
    dsimp at hl hu
    have hyl : g (-d) ≤ y := by dsimp [d] at hl; linarith [neg_abs_le (y - g 0)]
    have hyu : y ≤ g d := by dsimp [d] at hu; linarith [le_abs_self (y - g 0)]
    exact intermediate_value_Icc (show -d ≤ d by linarith) hgCont.continuousOn ⟨hyl, hyu⟩
      |>.imp fun _ hz => hz.2
  let E := hs.orderIsoOfSurjective g hsS
  have hIcd : ContDiff ℝ ∞ imaginaryTime :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have hLcd : ContDiff ℝ ∞ L := by
    have hAd : DifferentiableOn ℂ A cylinderAxisBand := fun z hz => (hH.2 z hz).differentiableWithinAt
    exact ((hAd.contDiffOn cylinderAxisBand_open).restrict_scalars ℝ).comp_contDiff hIcd
      (fun t => cylinder_axis_ball t (mem_closedBall_self (by norm_num)))
  have hgcd : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp hLcd
  have hXcd : ContDiff ℝ ∞ X := Complex.reCLM.contDiff.comp hLcd
  have hinvcd : ContDiff ℝ ∞ (E.symm : ℝ → ℝ) :=
    E.toHomeomorph.contDiff_symm_deriv (fun t => by linarith [hpos t]) hg hgcd
  refine ⟨E, fun t => ⟨rfl, hgcd, hXcd.comp hinvcd, hg t, hRe t, ?_, ?_⟩⟩
  · have hg' : HasDerivAt (E : ℝ → ℝ) (a t).re (E.symm (E t)) := by
      rw [E.symm_apply_apply]
      exact hg t
    have hinv := E.toHomeomorph.toOpenPartialHomeomorph.hasDerivAt_symm (mem_univ (E t))
      (by linarith [hpos t] : (a t).re ≠ 0) hg'
    have hX' : HasDerivAt X (-(a t).im) (E.symm (E t)) := by
      simpa only [E.symm_apply_apply] using hX t
    change HasDerivAt (X ∘ E.symm) (-(a t).im / (a t).re) (E t)
    rw [div_eq_mul_inv]
    exact hX'.comp (E t) hinv
  · change |-(a t).im / (a t).re| ≤ 16 * e
    rw [abs_div, abs_neg, abs_of_pos (show 0 < (a t).re by linarith [hpos t])]
    apply (div_le_iff₀ (show 0 < (a t).re by linarith [hpos t])).2
    nlinarith [hIm t, mul_nonneg he₀ (show 0 ≤ (a t).re - 1 / 2 by linarith [hpos t])]

private theorem cylinder_window_controls {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {H : S ≃ₜ S} {η e : ℝ} (hJ : StraightGraphInput r T J η)
    (hInf : H sphereInfty = sphereInfty) (he : CylinderIncrementBounds H e) (he' : e ≤ 1 / 2)
    (hsmall : η + e < 1)
    (hhol : DiskSpec.HolomorphicOn (cylinderPlaneMap H '' interpolationRectangle T)
      (J ∘ cylinderPlaneMap H.symm)) {t : ℝ} (ht : t ∈ T.time.withEnds) :
    let p := cylinderPlaneMap H (imaginaryTime t)
    let W := J ∘ cylinderPlaneMap H.symm
    (∀ u ∈ closedBall (0 : ℂ) 10, ‖(W (p + u) - T.w t) / T.d r t - u‖ ≤ η + e) ∧
    (∀ u ∈ closedBall (0 : ℂ) 10, ‖deriv W (p + u) / T.d r t - 1‖ ≤ η + e) ∧
    InjOn W (closedBall p 10) := by
  dsimp only
  let p := cylinderPlaneMap H (imaginaryTime t)
  let U := cylinderPlaneMap H '' interpolationRectangle T
  let W := J ∘ cylinderPlaneMap H.symm
  let f := fun z => (W z - T.w t) / T.d r t
  have hf (z : ℂ) (hz : z ∈ U) : HasDerivAt f (deriv W z / T.d r t) z :=
    ((hhol.2 z hz).hasDerivAt.sub_const _).div_const _
  have heHalf : CylinderIncrementBounds H (1 / 2) := fun z u hu =>
    ⟨((he z u hu).1).trans he', ((he z u hu).2).trans he'⟩
  have hs := cylinder_window_subset ht hInf heHalf
  have hv (z : ℂ) (hz : z ∈ closedBall p 12) : ‖f z - (z - p)‖ ≤ η + e := by
    let u := z - p
    have hu : u ∈ closedBall (0 : ℂ) 13 := by
      rw [mem_closedBall_zero_iff]
      have hh := mem_closedBall.1 hz
      rw [dist_eq_norm] at hh
      exact hh.trans (by norm_num)
    have h := cylinder_windows_value ht hJ he (by linarith) hu
    have hz' : p + u = z := by simp [u]
    change ‖(W (p + u) - T.w t) / T.d r t - u‖ ≤ η + e at h
    rw [hz'] at h
    exact h
  have hd (z : ℂ) (hz : z ∈ closedBall p 10) : ‖deriv W z / T.d r t - 1‖ ≤ η + e := by
    have hball : closedBall z 1 ⊆ closedBall p 12 := by
      intro w hw
      exact mem_closedBall.2 ((dist_triangle w z p).trans
        (by linarith [mem_closedBall.1 hw, mem_closedBall.1 hz]))
    have gz (w : ℂ) (hw : w ∈ closedBall z 1) :
        DifferentiableWithinAt ℂ (fun w => f w - (w - p)) (closedBall z 1) w :=
      ((hf w (hs (hball hw))).sub ((hasDerivAt_id w).sub_const p)).differentiableAt.differentiableWithinAt
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1)
      ((show DifferentiableOn ℂ (fun w => f w - (w - p)) (closedBall z 1) from gz).mono
        closure_ball_subset_closedBall).diffContOnCl
      (fun w hw => hv w (hball (sphere_subset_closedBall hw)))
    have hg := (hf z (hs (hball (mem_closedBall_self (by norm_num))))).sub
      ((hasDerivAt_id z).sub_const p)
    have hg' : HasDerivAt (fun w => f w - (w - p)) (deriv W z / T.d r t - 1) z := hg
    rw [hg'.deriv, div_one] at hc
    exact hc
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ closedBall (0 : ℂ) 13 := closedBall_subset_closedBall (by norm_num) hu
    exact cylinder_windows_value ht hJ he (by linarith) hu'
  · intro u hu
    apply hd
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hu
  · have hf' (z : ℂ) (hz : z ∈ closedBall p 10) :=
      hf z (hs (closedBall_subset_closedBall (by norm_num) hz))
    have hfInj := cylinder_near_id_injOn (convex_closedBall p 10)
      (fun z hz => (hf' z hz).differentiableAt)
      (fun z hz => by rw [(hf' z hz).deriv]; exact hd z hz) hsmall
    exact fun z hz w hw h => hfInj hz hw (congrArg (fun v => (v - T.w t) / T.d r t) h)

theorem cylinder_straight_graph : cylinder_straight_graph_type := by
  intro ε hε
  let e : ℝ := min (ε / 32) (1 / 256)
  have he₀ : 0 < e := lt_min (by positivity) (by norm_num)
  have heε : e ≤ ε / 32 := min_le_left _ _
  have heCap : e ≤ 1 / 256 := min_le_right _ _
  obtain ⟨d, hd, hinc⟩ := cylinder_periodic_increment_bounds e he₀
  let δ := min d e
  have hdδ : δ ≤ d := min_le_left _ _
  have heδ : δ ≤ e := min_le_right _ _
  have hdPos : 0 < δ := lt_min hd.1 he₀
  have hdOne : δ < 1 := hdδ.trans_lt hd.2
  refine ⟨δ, ⟨hdPos, hdOne⟩, ?_⟩
  intro r T J η τ hη hηδ hJ
  have hηe := hηδ.trans heδ
  have hηOne := hηδ.trans_lt hdOne
  obtain ⟨μ, hμ, hμb⟩ :=
    cylinder_extension_of_local_period hJ hη (cylinder_local_dilatation_period hJ)
  let β := liftedCoefficient μ hμ.1
  have hβ : CylinderSphereCoefficient μ β := liftedCoefficient_ae μ hμ.1
  have hβb : ∀ᵐ p ∂sphericalArea, ‖β p‖ ≤ η := lifted_coefficient_bound hμ.1 hη hμb
  obtain ⟨H, hH, _⟩ := normalized_beltrami η cylinderFixedTriple cylinderFixedTriple
    β hηOne cylinderFixedTriple_injective cylinderFixedTriple_injective hβb
  have hInf := cylinder_fixes_infinity hH
  have hperiod := cylinder_plane_period hηOne hβb hβ hμ.2.1 hH
  have hinc' := hinc β H (hβb.mono fun p hp => hp.trans (hηδ.trans hdδ)) hH hperiod
  have haxis := cylinder_axis_holomorphic hJ hμ hβ hH
  have hW := cylinder_straightened_holomorphic hJ hμ hβ hηOne hβb hH
  obtain ⟨E, hE⟩ := cylinder_height_coordinates haxis hinc' he₀.le (by linarith)
  let X : ℝ → ℝ := fun y => (cylinderPlaneMap H (imaginaryTime (E.symm y))).re
  let C : CylinderData :=
    { trajectory := T
      heights := cylinderHeightInterval T E
      x₀ := X
      heightAtTime := E
      timeAtHeight := E.symm
      windowDomain := cylinderPlaneMap H '' interpolationRectangle T
      W := J ∘ cylinderPlaneMap H.symm
      Δ := 0
      τ := τ
      capHeight := 0
      endPoint := 0 }
  have hgraph (t : ℝ) : C.graph (E t) = cylinderPlaneMap H (imaginaryTime t) := by
    change (X (E t) : ℂ) + ((E t : ℝ) : ℂ) * Complex.I = _
    have hx : X (E t) = (cylinderPlaneMap H (imaginaryTime t)).re := by
      dsimp only [X]
      rw [E.symm_apply_apply]
    rw [hx, (hE t).1, Complex.re_add_im]
  have h0H : cylinderPlaneMap H (imaginaryTime 0) = 0 := by
    unfold cylinderPlaneMap
    rw [show imaginaryTime 0 = 0 by simp [imaginaryTime], cylinder_fixes_zero hH]
    rfl
  have h0E : E 0 = 0 := by rw [(hE 0).1, h0H]; rfl
  have h0T : 0 ∈ T.time.interior := hJ.1.1
  have h0C : 0 ∈ C.heights.interior := h0E ▸ cylinderHeight_mem.1.mpr h0T
  have hmem (t : ℝ) : E t ∈ C.heights.withEnds ↔ t ∈ T.time.withEnds := cylinderHeight_mem.2
  have hsrc (y : ℝ) (hy : y ∈ C.heights.withEnds) : E.symm y ∈ T.time.withEnds :=
    (hmem (E.symm y)).1 (by rw [E.apply_symm_apply]; exact hy)
  have hgraph' (y : ℝ) : C.graph y = cylinderPlaneMap H (imaginaryTime (E.symm y)) := by
    simpa only [E.apply_symm_apply] using hgraph (E.symm y)
  have hcenter (y : ℝ) (hy : y ∈ C.heights.withEnds) : C.center y = T.w (E.symm y) := by
    change J (cylinderPlaneMap H.symm (C.graph y)) = T.w (E.symm y)
    rw [hgraph', cylinder_plane_inverse hInf]
    exact (hJ.2.2.2.2.2.2 _ (hsrc y hy)).1
  have hstep (y : ℝ) (hy : y ∈ C.heights.withEnds) : C.step r y = T.d r (E.symm y) :=
    congrArg r.displacement (hcenter y hy)
  have hβgraph : CylinderGraph r C := by
    refine ⟨hJ.1, h0C, ?_, (hE 0).2.2.1.contDiffOn, h0E,
      ((hE 0).2.1.of_le (by simp)).contDiffOn, E.strictMono.strictMonoOn _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change X 0 = 0
      calc
        X 0 = X (E 0) := congrArg X h0E.symm
        _ = 0 := by
          dsimp only [X]
          rw [E.symm_apply_apply, h0H]
          rfl
    · exact ⟨fun t ht => cylinderHeight_mem.1.mpr ht, E.injective.injOn,
        fun y hy => ⟨E.symm y, cylinderHeight_mem.1.mp (by rw [E.apply_symm_apply]; exact hy), E.apply_symm_apply y⟩⟩
    · exact ⟨fun t ht => (hmem t).2 ht, E.injective.injOn,
        fun y hy => ⟨E.symm y, hsrc y hy, E.apply_symm_apply y⟩⟩
    · exact ⟨fun t ht => E.symm_apply_apply t, fun y hy => E.apply_symm_apply y⟩
    · have hI : Continuous imaginaryTime := Complex.continuous_ofReal.mul continuous_const
      have hmap : MapsTo imaginaryTime T.time.withEnds (interpolationRectangle T) := by
        intro t ht
        have h₀ : (imaginaryTime t).im = t := by simp [imaginaryTime, Complex.mul_im]
        have h₁ : (imaginaryTime t).re = 0 := by simp [imaginaryTime, Complex.mul_re]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [h₀]
          exact ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
        · rw [h₀]
          exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le ht.2
        · change -(16 : ℝ) < (imaginaryTime t).re
          rw [h₁]
          norm_num
        · change (imaginaryTime t).re < 17
          rw [h₁]
          norm_num
      exact (hJ.2.2.1.continuousOn.comp hI.continuousOn hmap).congr
        (fun t ht => (hJ.2.2.2.2.2.2 t ht).1.symm)
    · rw [hcenter 0 ⟨h0C.1.le, h0C.2.le⟩]
      rw [show E.symm 0 = 0 from E.symm_apply_eq.mpr h0E.symm]
      exact hJ.1.2.1
    · intro y hy
      refine ⟨hcenter y hy, ?_, ?_⟩
      · rw [hcenter y hy]
        exact (hJ.2.1 _ (hsrc y hy)).1
      · rw [hstep y hy]
        exact (hJ.2.1 _ (hsrc y hy)).2
  have hεinc : CylinderIncrementBounds H ε := fun z u hu =>
    ⟨((hinc' z u hu).1).trans (by linarith), ((hinc' z u hu).2).trans (by linarith)⟩
  have heHalf : CylinderIncrementBounds H (1 / 2) := fun z u hu =>
    ⟨((hinc' z u hu).1).trans (by linarith), ((hinc' z u hu).2).trans (by linarith)⟩
  have hwin12 (y : ℝ) (hy : y ∈ C.heights.withEnds) :
      closedBall (C.graph y) 12 ⊆ C.windowDomain := by
    rw [hgraph']
    exact cylinder_window_subset (hsrc y hy) hInf heHalf
  have hxd (y : ℝ) (hy : y ∈ C.heights.withEnds) :
      |derivWithin C.x₀ C.heights.withEnds y| ≤ 16 * e := by
    have h := hE (E.symm y)
    simp only [E.apply_symm_apply] at h
    rw [h.2.2.2.2.2.1.hasDerivWithinAt.derivWithin (cylinderInterval_uniqueDiff h0C y hy)]
    exact h.2.2.2.2.2.2
  refine ⟨μ, β, H, C, hμ, hβ, hμb, hH, hperiod, hεinc, ?_, rfl, rfl, hβgraph, ?_, ?_,
    fun y hy => (hxd y hy).trans (by linarith), rfl, fun _ _ => rfl, hwin12, ?_⟩
  · intro t ht
    refine ⟨haxis.2 _ (cylinder_axis_ball t (mem_closedBall_self (by norm_num))), ?_⟩
    refine (cylinder_axis_derivative hinc' (fun s z hz =>
      (haxis.2 z (cylinder_axis_ball s hz)).differentiableWithinAt) t).trans (by linarith)
  · intro t ht
    refine ⟨(hE t).1, hgraph t, ?_⟩
    have h := hE t
    change |derivWithin (E : ℝ → ℝ) T.time.withEnds t - 1| ≤ ε
    rw [h.2.2.2.1.hasDerivWithinAt.derivWithin (cylinderInterval_uniqueDiff h0T t ht)]
    exact h.2.2.2.2.1.trans (by linarith)
  · exact cylinderHeight_endpoints T E
  · have controls (y : ℝ) (hy : y ∈ C.heights.withEnds) :=
      cylinder_window_controls hJ hInf hinc' (by linarith) (by linarith) hW (hsrc y hy)
    refine ⟨⟨hW, fun y hy => ⟨(closedBall_subset_closedBall (by norm_num)).trans (hwin12 y hy), ?_⟩⟩,
      ?_, ?_, ?_, fun y hy => (hxd y hy).trans_lt (by linarith)⟩
    · rw [hgraph']
      exact (controls y hy).2.2
    · intro y hy u hu
      change ‖(C.W (C.graph y + u) - C.center y) / C.step r y - u‖ ≤ ε
      rw [hstep y hy, hcenter y hy, hgraph']
      exact ((controls y hy).1 u hu).trans (by linarith)
    · intro y hy u hu
      rw [hstep y hy, hgraph']
      exact ((controls y hy).2.1 u hu).trans (by linarith)
    · intro y hy z hz
      have hdist : dist z (C.graph y) < 9 := hz
      have hz₁ : dist (z + 1) (C.graph y) ≤ 12 := by
        have h := dist_triangle (z + 1) z (C.graph y)
        rw [show dist (z + 1) z = 1 by rw [dist_eq_norm, add_sub_cancel_left, norm_one]] at h
        linarith
      refine ⟨hwin12 y hy (mem_closedBall.2 (by linarith)), hwin12 y hy (mem_closedBall.2 hz₁), ?_⟩
      rw [hgraph'] at hz
      exact cylinder_window_translation hJ hInf heHalf hperiod (hsrc y hy) hz

end YeChenII
