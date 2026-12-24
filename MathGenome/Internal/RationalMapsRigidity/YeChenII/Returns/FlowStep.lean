import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowStep
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoeff
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds
import Mathlib.Analysis.Complex.Schwarz

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology

namespace YeChenII

open RtFlowDataSpec (flowPhi flowPsi flowTimeForm flowSegment flowStepError)

private theorem norm_sub_tangent_le {f : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hm : ∀ w ∈ ball 0 r, ‖f w - f 0‖ ≤ M) {b : ℂ} (hb : b ∈ ball 0 r) :
    ‖f b - f 0 - b * deriv f 0‖ ≤ (2 * (M / r) / r) * ‖b‖ ^ 2 := by
  let g := dslope f 0
  have hmaps : MapsTo f (ball 0 r) (closedBall (f 0) M) := fun w hw =>
    mem_closedBall.mpr (by simpa [dist_eq_norm] using hm w hw)
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hf
  have hgM : ∀ w ∈ ball 0 r, ‖g w‖ ≤ M / r :=
    fun w hw => Complex.norm_dslope_le_div_of_mapsTo_ball hf hmaps hw
  -- Apply Schwarz to the divided difference after
  -- bounding the difference of its values by the triangle inequality.
  have hgm : MapsTo g (ball 0 r) (closedBall (g 0) (2 * (M / r))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (g w) (g 0), hgM w hw, hgM 0 (mem_ball_self hr)]
  have hbound := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hgm hb
  have he (w : ℂ) : w * g w = f w - f 0 := by
    simpa [g, smul_eq_mul] using sub_smul_dslope f 0 w
  have h0 : g 0 = deriv f 0 := dslope_same _ _
  rw [← he, ← h0, ← mul_sub, norm_mul]
  rw [dist_eq_norm, dist_zero_right] at hbound
  have := mul_le_mul_of_nonneg_left hbound (norm_nonneg b)
  calc
    _ ≤ ‖b‖ * (2 * (M / r) / r * ‖b‖) := this
    _ = _ := by ring

private theorem deriv_dslope_zero {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) :
    deriv (dslope f 0) 0 = deriv (deriv f) 0 / 2 := by
  let g := dslope f 0
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hf
  have hg' := (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self hr))
  have hprod (w : ℂ) : w * g w = f w - f 0 := by
    simpa [g, smul_eq_mul] using sub_smul_dslope f 0 w
  have he : deriv f =ᶠ[𝓝 0] fun w => g w + w * deriv g w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw
    have h₁ := ((hasDerivAt_id w).mul
      ((hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)).deriv
    have h₂ := ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const (f 0)).deriv
    rw [show id * g = (fun w => f w - f 0) from funext hprod, h₂,
      one_mul] at h₁
    exact h₁
  have h := hg'.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id (0 : ℂ)).mul hg'.deriv.differentiableAt.hasDerivAt)
  have h' := (h.congr_of_eventuallyEq he).deriv
  simp only [id_eq, one_mul, zero_mul, add_zero] at h'
  rw [h']
  ring

private theorem holomorphic_displacement {U : Set ℂ} {Δ : ℂ → ℂ}
    (h : DiskSpec.HolomorphicOn U (fun z => z + Δ z)) :
    DiskSpec.HolomorphicOn U Δ := by
  refine ⟨h.1, fun z hz => ?_⟩
  simpa using (h.2 z hz).sub (differentiableAt_id (𝕜 := ℂ) (x := z))

private theorem periodic_deriv_on {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hper : ∀ z ∈ U, f (z + 1) = f z)
    (h : ∀ z ∈ U, DifferentiableAt ℂ f z) :
    ∀ z ∈ U, deriv f (z + 1) = deriv f z := by
  intro z hz
  have he : (fun w => f (w + 1)) =ᶠ[𝓝 z] f :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).mono fun w hw => hper w hw
  have h₁ := (h z hz).hasDerivAt.congr_of_eventuallyEq he
  have h₂ := (show HasDerivAt (fun w => f (w + 1)) (deriv f z) (id (z + 1) - 1) by simpa using h₁).comp (z + 1) ((hasDerivAt_id (z + 1)).sub_const 1)
  have h₂' : HasDerivAt f (deriv f z) (z + 1) := by
    simpa [Function.comp_def, add_sub_cancel_right] using h₂
  exact h₂'.deriv


private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev stepBall := ball (0 : ℂ) (1 / 4)
private abbrev coeffBall := closedBall (0 : ℂ) (1 / 4)

private theorem coefficient_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ u ∈ coeffBall, ‖flowPhi u‖ ≤ A ∧ ‖deriv flowPhi u‖ ≤ A ∧ ‖flowPsi u‖ ≤ A) := by
  have hs : coeffBall ⊆ ball (0 : ℂ) (1 / 2) := closedBall_subset_ball (by norm_num)
  have hp := flowCoefficientsAnalytic.1.mono hs
  have hq := flowCoefficientsAnalytic.2.mono hs
  obtain ⟨a, ha⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : ℂ) (1 / 4)) hp.continuousOn
  obtain ⟨b, hb⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : ℂ) (1 / 4)) hp.deriv.continuousOn
  obtain ⟨c, hc⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : ℂ) (1 / 4)) hq.continuousOn
  refine ⟨max 1 (max a (max b c)), le_max_left .., fun u hu => ?_⟩
  exact ⟨(ha u hu).trans (le_max_of_le_right (le_max_left ..)),
    (hb u hu).trans (le_max_of_le_right (le_max_of_le_right (le_max_left ..))),
    (hc u hu).trans (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))⟩

private theorem norm_cast_time {t : ℝ} (ht : t ∈ unitInterval) : ‖(t : ℂ)‖ ≤ 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2

private theorem norm_one_add_lower {w : ℂ} (h : ‖w‖ ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ ‖1 + w‖ := by
  have h' := norm_sub_le (1 + w) w
  rw [add_sub_cancel_right, norm_one] at h'
  linarith

private theorem affine_mem {z b : ℂ} (hb : b ∈ stepBall) {t : ℝ} (ht : t ∈ unitInterval) :
    z + (t : ℂ) * b ∈ ball z (1 / 4) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) (norm_cast_time ht)).trans_lt
    (by simpa [mem_ball, dist_zero_right] using hb)

-- Vary the complex step independently of the displacement at the base point.
-- The divided difference keeps the denominator holomorphic at a zero step.
private theorem weighted_kernel {Δ : ℂ → ℂ} {z : ℂ} {A M : ℝ}
    (hA : 1 ≤ A) (hcoef : ∀ u ∈ coeffBall,
      ‖flowPhi u‖ ≤ A ∧ ‖deriv flowPhi u‖ ≤ A ∧ ‖flowPsi u‖ ≤ A)
    (hΔ : DifferentiableOn ℂ Δ (ball z (1 / 4)))
    (hsmall : ∀ w ∈ ball z (1 / 4), ‖deriv Δ w‖ ≤ 1 / 4)
    (hweight : ∀ w ∈ ball z (1 / 4), ‖iteratedDeriv 2 Δ w‖ ≤ M)
    {b : ℂ} (hb : b ∈ stepBall) {t : ℝ} (ht : t ∈ unitInterval) :
    let f := fun d : ℂ => Δ (z + (t : ℂ) * d)
    let q := fun d => 1 + dslope f 0 d
    let u := deriv Δ z
    let v := iteratedDeriv 2 Δ z
    let k := fun d : ℂ =>
      flowPhi (deriv Δ (z + (t : ℂ) * d)) / q d +
        d * (flowPsi (deriv Δ (z + (t : ℂ) * d)) * iteratedDeriv 2 Δ (z + (t : ℂ) * d))
    q b ≠ 0 ∧
      ‖k b - (flowPhi u / (1 + (t : ℂ) * u) +
        b * v * ((t : ℂ) * deriv flowPhi u / (1 + (t : ℂ) * u) -
          (t : ℂ)^2 * flowPhi u / (2 * (1 + (t : ℂ) * u)^2) + flowPsi u))‖
        ≤ (320 * A * M) * ‖b‖ ^ 2 := by
  intro f q u v k
  have hz : z ∈ ball z (1 / 4) := mem_ball_self (by norm_num)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hweight z hz)
  have hA0 : 0 ≤ A := by linarith
  let w := fun d : ℂ => z + (t : ℂ) * d
  have hw (d : ℂ) (hd : d ∈ stepBall) : w d ∈ ball z (1 / 4) := affine_mem hd ht
  have hw' (d : ℂ) : HasDerivAt w (t : ℂ) d := by
    simpa [w] using ((hasDerivAt_id d).const_mul (t : ℂ)).const_add z
  have ha : AnalyticOnNhd ℂ Δ (ball z (1 / 4)) := hΔ.analyticOnNhd isOpen_ball
  have hv : AnalyticOnNhd ℂ (iteratedDeriv 2 Δ) (ball z (1 / 4)) := by
    change AnalyticOnNhd ℂ (iteratedDeriv (1 + 1) Δ) _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ha.deriv.deriv
  have hdu (d : ℂ) (hd : d ∈ stepBall) :
      HasDerivAt (deriv Δ ∘ w) (iteratedDeriv 2 Δ (w d) * (t : ℂ)) d := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact (ha.deriv _ (hw d hd)).differentiableAt.hasDerivAt.comp d (hw' d)
  have hdf (d : ℂ) (hd : d ∈ stepBall) :
      HasDerivAt f (deriv Δ (w d) * (t : ℂ)) d :=
    (ha _ (hw d hd)).differentiableAt.hasDerivAt.comp d (hw' d)
  have hf : DifferentiableOn ℂ f stepBall :=
    fun d hd => (hdf d hd).differentiableAt.differentiableWithinAt
  have hs : DifferentiableOn ℂ (dslope f 0) stepBall :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num))).mpr hf
  have hf0 : deriv f 0 = (t : ℂ) * u := by
    rw [(hdf 0 (mem_ball_self (by norm_num))).deriv]
    simp [w, u, mul_comm]
  have hu (d : ℂ) (hd : d ∈ stepBall) : deriv Δ (w d) ∈ coeffBall := by
    rw [mem_closedBall, dist_zero_right]
    exact hsmall _ (hw d hd)
  have hu0 : u ∈ coeffBall := by simpa [u, w] using hu 0 (mem_ball_self (by norm_num))
  have hsB (d : ℂ) (hd : d ∈ stepBall) : ‖dslope f 0 d‖ ≤ 1 / 4 := by
    by_cases he : d = 0
    · subst d
      rw [dslope_same, hf0, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg u) (norm_cast_time ht)).trans
        (by simpa [u] using hsmall z hz)
    have hnorm (p : ℂ) (hp : p ∈ stepBall) : ‖deriv f p‖ ≤ 1 / 4 := by
      rw [(hdf p hp).deriv, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cast_time ht)).trans
        (hsmall _ (hw p hp))
    have hdiff := (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (hdf p hp).differentiableAt) hnorm (mem_ball_self (by norm_num)) hd
    rw [dslope_of_ne _ he, slope_def_module, sub_zero, norm_smul, norm_inv,
      ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr he)]
    simpa [mul_comm] using hdiff
  have hqB (d : ℂ) (hd : d ∈ stepBall) : (3 / 4 : ℝ) ≤ ‖q d‖ :=
    norm_one_add_lower (hsB d hd)
  have hqNZ (d : ℂ) (hd : d ∈ stepBall) : q d ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hqB d hd))
  have hq0 : q 0 = 1 + (t : ℂ) * u := by simp [q, dslope_same, hf0]
  refine ⟨hqNZ b hb, ?_⟩
  have hcoeffdiff (d : ℂ) (hd : d ∈ stepBall) :
      ‖flowPhi (deriv Δ (w d)) - flowPhi u‖ ≤ A * (M * ‖d‖) := by
    have hdiff := (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (hdu p hp).differentiableAt)
      (C := M) (fun p hp => by
        rw [(hdu p hp).deriv, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cast_time ht)).trans
          (hweight _ (hw p hp))) (mem_ball_self (by norm_num)) hd
    have hv := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (flowCoefficientsAnalytic.1 p
        (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) hp)).differentiableAt)
      (fun p hp => (hcoef p hp).2.1) hu0 (hu d hd)
    exact hv.trans (mul_le_mul_of_nonneg_left (by simpa [w, u] using hdiff) hA0)
  have hqdiff (d : ℂ) (hd : d ∈ stepBall) : ‖q d - q 0‖ ≤ M * (1 / 4) := by
    let g := fun p : ℂ => f p - p * ((t : ℂ) * u)
    have hg' (p : ℂ) (hp : p ∈ stepBall) :
        HasDerivAt g ((deriv Δ (w p) - u) * (t : ℂ)) p := by
      convert (hdf p hp).sub ((hasDerivAt_id p).mul_const ((t : ℂ) * u)) using 1
      · rfl
      · ring
    have hg : DifferentiableOn ℂ g stepBall :=
      fun p hp => (hg' p hp).differentiableAt.differentiableWithinAt
    have hB (p : ℂ) (hp : p ∈ stepBall) : ‖deriv g p‖ ≤ M * (1 / 4) := by
      have hdiff := (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
        (fun a ha => (hdu a ha).differentiableAt)
        (C := M) (fun a ha => by
          rw [(hdu a ha).deriv, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cast_time ht)).trans
            (hweight _ (hw a ha))) (mem_ball_self (by norm_num)) hp
      rw [(hg' p hp).deriv, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_cast_time ht)).trans
        ((show ‖deriv Δ (w p) - u‖ ≤ M * ‖p‖ by simpa [w, u] using hdiff).trans ?_)
      exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [mem_ball, dist_zero_right] using hp)) hM
    by_cases hd0 : d = 0
    · simp [hd0, hM]
    have he : q d - q 0 = (g d - g 0) / d := by
      change 1 + dslope f 0 d - (1 + dslope f 0 0) = _
      rw [dslope_same, hf0, dslope_of_ne _ hd0, slope_def_module]
      simp only [sub_zero, smul_eq_mul, g, zero_mul]
      field_simp
      ring
    rw [he, norm_div, div_le_iff₀ (norm_pos_iff.mpr hd0)]
    simpa using (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (hg' p hp).differentiableAt) hB (mem_ball_self (by norm_num)) hd
  have hq0nz := hqNZ 0 (mem_ball_self (by norm_num))
  have hK0 : k 0 = flowPhi u / q 0 := by simp [k, u]
  have hkd : DifferentiableOn ℂ k stepBall := by
    intro d hd
    have hϕ := flowCoefficientsAnalytic.1 _
      (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) (hu d hd))
    have hψ := flowCoefficientsAnalytic.2 _
      (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) (hu d hd))
    have hqd := (hs.differentiableAt (isOpen_ball.mem_nhds hd)).const_add 1
    have h₂ := (hv _ (hw d hd)).differentiableAt.comp d
      (hw' d).differentiableAt
    exact (((hϕ.differentiableAt.comp d (hdu d hd).differentiableAt).div hqd (hqNZ d hd)).add
      ((differentiableAt_id (x := d)).mul
        ((hψ.differentiableAt.comp d (hdu d hd).differentiableAt).mul h₂))).differentiableWithinAt
  have hkm (d : ℂ) (hd : d ∈ stepBall) : ‖k d - k 0‖ ≤ 10 * A * M := by
    have hdB : ‖d‖ ≤ 1 / 4 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hd)
    have hqI (p : ℂ) (hp : p ∈ stepBall) : ‖(q p)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (hqNZ p hp)) (by norm_num)]
      linarith [hqB p hp]
    have he : k d - k 0 =
        (flowPhi (deriv Δ (w d)) - flowPhi u) * (q d)⁻¹ +
        flowPhi u * ((q 0 - q d) * (q d)⁻¹ * (q 0)⁻¹) +
        d * (flowPsi (deriv Δ (w d)) * iteratedDeriv 2 Δ (w d)) := by
      rw [hK0]
      change flowPhi (deriv Δ (w d)) / q d +
        d * (flowPsi (deriv Δ (w d)) * iteratedDeriv 2 Δ (w d)) - _ = _
      field_simp [hqNZ d hd, hq0nz]
      ring
    have h₁ : ‖(flowPhi (deriv Δ (w d)) - flowPhi u) * (q d)⁻¹‖ ≤
        (A * (M * (1 / 4))) * 2 := by
      rw [norm_mul]
      exact mul_le_mul ((hcoeffdiff d hd).trans (by gcongr)) (hqI d hd)
        (norm_nonneg _) (by positivity)
    have h₂ : ‖flowPhi u * ((q 0 - q d) * (q d)⁻¹ * (q 0)⁻¹)‖ ≤
        A * (M * (1 / 4) * 2 * 2) := by
      simp only [norm_mul]
      rw [norm_sub_rev (q 0) (q d)]
      gcongr
      · exact (hcoef u hu0).1
      · exact hqdiff d hd
      · exact hqI d hd
      · exact hqI 0 (mem_ball_self (by norm_num))
    have h₃ : ‖d * (flowPsi (deriv Δ (w d)) * iteratedDeriv 2 Δ (w d))‖ ≤
        (1 / 4) * (A * M) := by
      simp only [norm_mul]
      gcongr
      · exact (hcoef _ (hu d hd)).2.2
      · exact hweight _ (hw d hd)
    rw [he]
    have hn := norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃
    nlinarith [mul_nonneg hA0 hM]
  have hd₂ : deriv (deriv f) 0 = (t : ℂ)^2 * v := by
    have hdE : deriv f =ᶠ[𝓝 0] fun d => deriv Δ (w d) * (t : ℂ) :=
      (show ∀ᶠ d in 𝓝 (0 : ℂ), d ∈ stepBall from ball_mem_nhds _ (by norm_num)).mono
        (fun d hd => (hdf d hd).deriv)
    have h := ((hdu 0 (mem_ball_self (by norm_num))).mul_const (t : ℂ))
    rw [(h.congr_of_eventuallyEq hdE).deriv]
    simp [w, v]
    ring
  have hqD : HasDerivAt q ((t : ℂ)^2 * v / 2) 0 := by
    have hh := (hs.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt.const_add 1
    rw [deriv_dslope_zero (by norm_num) hf, hd₂] at hh
    exact hh
  have hkd0 : HasDerivAt k
      (v * ((t : ℂ) * deriv flowPhi u / q 0 -
        (t : ℂ)^2 * flowPhi u / (2 * (q 0)^2) + flowPsi u)) 0 := by
    have hu0' := closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) hu0
    have hv0 : HasDerivAt (deriv Δ ∘ w) (v * (t : ℂ)) 0 := by
      simpa [w, v] using hdu 0 (mem_ball_self (by norm_num))
    have hϕ := (flowCoefficientsAnalytic.1 u hu0').differentiableAt.hasDerivAt
    have hψ := (flowCoefficientsAnalytic.2 u hu0').differentiableAt.hasDerivAt
    have hϕ' : HasDerivAt (flowPhi ∘ deriv Δ ∘ w)
        (deriv flowPhi u * (v * (t : ℂ))) 0 := by
      exact (show HasDerivAt flowPhi (deriv flowPhi u) ((deriv Δ ∘ w) 0) by simpa [w, u] using hϕ).comp 0 hv0
    have hψ' : HasDerivAt (flowPsi ∘ deriv Δ ∘ w)
        (deriv flowPsi u * (v * (t : ℂ))) 0 :=
      (show HasDerivAt flowPsi (deriv flowPsi u) ((deriv Δ ∘ w) 0) by simpa [w, u] using hψ).comp 0 hv0
    have h₂ := ((hv (w 0) (hw 0 (mem_ball_self (by norm_num)))).differentiableAt.hasDerivAt).comp
      0 (hw' 0)
    have h := (hϕ'.div hqD hq0nz).add ((hasDerivAt_id (0 : ℂ)).mul (hψ'.mul h₂))
    convert h using 1
    · rfl
    · simp [w, u, v, Function.comp_def, Pi.mul_apply]
      field_simp [hq0nz]
  have hbnd := norm_sub_tangent_le (by norm_num) hkd hkm hb
  rw [hkd0.deriv, hK0, hq0] at hbnd
  convert hbnd using 1 <;> ring


private theorem step_bound {Δ : ℂ → ℂ} {z : ℂ} {A M η : ℝ}
    (hA : 1 ≤ A) (hcoef : ∀ u ∈ coeffBall,
      ‖flowPhi u‖ ≤ A ∧ ‖deriv flowPhi u‖ ≤ A ∧ ‖flowPsi u‖ ≤ A)
    (hΔ : DifferentiableOn ℂ Δ (ball z (1 / 4)))
    (hsmall : ∀ w ∈ ball z (1 / 4), ‖deriv Δ w‖ ≤ 1 / 4)
    (hweight : ∀ w ∈ ball z (1 / 4), ‖iteratedDeriv 2 Δ w‖ ≤ M)
    (hη : 0 ≤ η) (hb0 : Δ z ≠ 0) (hb : Δ z ∈ stepBall) :
    (∀ t ∈ unitInterval, Δ (flowSegment Δ z t) ≠ 0) ∧
      ‖flowStepError η Δ z‖ ≤ η * (320 * A * M * ‖Δ z‖ ^ 2) := by
  let b := Δ z
  let u := deriv Δ z
  let v := iteratedDeriv 2 Δ z
  let a := fun t : ℝ => flowPhi u / (1 + (t : ℂ) * u)
  let c := fun t : ℝ => (t : ℂ) * deriv flowPhi u / (1 + (t : ℂ) * u) -
    (t : ℂ)^2 * flowPhi u / (2 * (1 + (t : ℂ) * u)^2) + flowPsi u
  let k := fun t : ℝ => flowPhi (deriv Δ (flowSegment Δ z t)) /
      (Δ (flowSegment Δ z t) / b) +
    b * (flowPsi (deriv Δ (flowSegment Δ z t)) * iteratedDeriv 2 Δ (flowSegment Δ z t))
  have hk (t : ℝ) (ht : t ∈ unitInterval) :
      Δ (flowSegment Δ z t) ≠ 0 ∧
      ‖k t - (a t + b * v * c t)‖ ≤ 320 * A * M * ‖b‖^2 := by
    have h := weighted_kernel hA hcoef hΔ hsmall hweight hb ht
    dsimp only at h
    have hq : 1 + dslope (fun d : ℂ => Δ (z + (t : ℂ) * d)) 0 (Δ z) =
        Δ (z + (t : ℂ) * Δ z) / Δ z := by
      rw [dslope_of_ne _ hb0, slope_def_module]
      simp only [mul_zero, add_zero, sub_zero, smul_eq_mul]
      field_simp
      ring
    rw [hq] at h
    exact ⟨fun hzero => h.1 (div_eq_zero_iff.mpr (Or.inl hzero)), h.2⟩
  refine ⟨fun t ht => (hk t ht).1, ?_⟩
  have hu : u ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball, dist_zero_right]
    exact (hsmall z (mem_ball_self (by norm_num))).trans_lt (by norm_num)
  have hd (t : ℝ) (ht : t ∈ unitInterval) : 1 + (t : ℂ) * u ≠ 0 := by
    apply norm_pos_iff.mp
    refine (show (0 : ℝ) < 3 / 4 by norm_num).trans_le (norm_one_add_lower ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cast_time ht)).trans
      (hsmall z (mem_ball_self (by norm_num)))
  have ha : ContinuousOn a unitInterval := ContinuousOn.div continuousOn_const (by fun_prop) hd
  have hc : ContinuousOn c unitInterval := by
    refine ((ContinuousOn.div (by fun_prop) (by fun_prop) hd).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)).add continuousOn_const
    exact fun t ht => mul_ne_zero two_ne_zero (pow_ne_zero _ (hd t ht))
  have hAnalytic := hΔ.analyticOnNhd isOpen_ball
  have hs (t : ℝ) (ht : t ∈ unitInterval) :
      flowSegment Δ z t ∈ ball z (1 / 4) := affine_mem hb ht
  have hseg : Continuous (flowSegment Δ z) := by
    change Continuous (fun t : ℝ => z + (t : ℂ) * Δ z)
    fun_prop
  have hdu : ContinuousOn (deriv Δ ∘ flowSegment Δ z) unitInterval :=
    hAnalytic.deriv.continuousOn.comp hseg.continuousOn hs
  have hv : ContinuousOn (iteratedDeriv 2 Δ ∘ flowSegment Δ z) unitInterval := by
    change ContinuousOn (iteratedDeriv (1 + 1) Δ ∘ _) _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hAnalytic.deriv.deriv.continuousOn.comp hseg.continuousOn hs
  have huMem (t : ℝ) (ht : t ∈ unitInterval) :
      deriv Δ (flowSegment Δ z t) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball, dist_zero_right]
    exact (hsmall _ (hs t ht)).trans_lt (by norm_num)
  have hkC : ContinuousOn k unitInterval := by
    refine (ContinuousOn.div (flowCoefficientsAnalytic.1.continuousOn.comp hdu huMem)
      ((hAnalytic.continuousOn.comp hseg.continuousOn hs).div_const b) ?_).add
      (continuousOn_const.mul ((flowCoefficientsAnalytic.2.continuousOn.comp hdu huMem).mul hv))
    exact fun t ht => div_ne_zero ((hk t ht).1) hb0
  have hI (f : ℝ → ℂ) (hf : ContinuousOn f unitInterval) :
      IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hlin : (∫ t : ℝ in (0 : ℝ)..1, a t + b * v * c t) = 1 := by
    have hi : IntervalIntegrable (fun t => (b * v) * c t) volume 0 1 :=
      hI _ (continuousOn_const.mul hc)
    calc
      (∫ t : ℝ in (0 : ℝ)..1, a t + b * v * c t) =
        (∫ t : ℝ in (0 : ℝ)..1, a t) + (∫ t : ℝ in (0 : ℝ)..1, (b * v) * c t) :=
          intervalIntegral.integral_add (hI a ha) hi
      _ = 1 := by
        rw [intervalIntegral.integral_const_mul,
          show (∫ t : ℝ in (0 : ℝ)..1, a t) = 1 from flowAffineStep u hu,
          show (∫ t : ℝ in (0 : ℝ)..1, c t) = 0 from flowSecondDerivativeCancellation u hu]
        ring
  have he : flowStepError η Δ z =
      (η : ℂ) * (∫ t : ℝ in (0 : ℝ)..1, k t - (a t + b * v * c t)) := by
    change (∫ t : ℝ in (0 : ℝ)..1, flowTimeForm η Δ (flowSegment Δ z t) * Δ z) -
      (η : ℂ) = (η : ℂ) * (∫ t : ℝ in (0 : ℝ)..1, k t - (fun p => a p + b * v * c p) t)
    have hi : IntervalIntegrable (fun p => a p + b * v * c p) volume 0 1 :=
      hI _ (ha.add (continuousOn_const.mul hc))
    rw [intervalIntegral.integral_sub (hI k hkC) hi,
      hlin, mul_sub, mul_one, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hnz := (hk t ht).1
    change RtFlowDataSpec.flowTimeForm η Δ (flowSegment Δ z t) * b = _
    unfold RtFlowDataSpec.flowTimeForm
    dsimp only [k]
    field_simp [b, hb0, hnz]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left ?_ hη
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const 
    (a := (0 : ℝ)) (b := 1) (fun t ht => (hk t (by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht)).2)
  simpa using hn


private def extendedLiftError (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if Δ z = 0 then 0 else flowStepError η Δ z

private theorem regular_step_holomorphic {Δ : ℂ → ℂ} {z : ℂ} {η : ℝ}
    (hΔ : DifferentiableOn ℂ Δ (ball z (1 / 4)))
    (hsmall : ∀ w ∈ ball z (1 / 4), ‖deriv Δ w‖ ≤ 1 / 4)
    (hb0 : Δ z ≠ 0) (hb : ‖Δ z‖ < 1 / 8) :
    DifferentiableAt ℂ (extendedLiftError η Δ) z := by
  let B := ball z (2 * ‖Δ z‖)
  have hB : B ⊆ ball z (1 / 4) := ball_subset_ball (by linarith)
  have hzB : z ∈ B := mem_ball_self (by positivity)
  have hB0 (w : ℂ) (hw : w ∈ B) : Δ w ≠ 0 := by
    have h := (convex_ball z (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => hΔ.differentiableAt (isOpen_ball.mem_nhds hp)) hsmall (hB hzB) (hB hw)
    have hw' : ‖w - z‖ < 2 * ‖Δ z‖ := by simpa [B, mem_ball, dist_eq_norm] using hw
    intro he
    rw [he, zero_sub, norm_neg] at h
    linarith [norm_pos_iff.mpr hb0]
  have hA := hΔ.analyticOnNhd isOpen_ball
  have hA₂ : AnalyticOnNhd ℂ (iteratedDeriv 2 Δ) (ball z (1 / 4)) := by
    change AnalyticOnNhd ℂ (iteratedDeriv (1 + 1) Δ) _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hA.deriv.deriv
  have hform : DifferentiableOn ℂ (flowTimeForm η Δ) B := by
    intro w hw
    have hu : deriv Δ w ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball, dist_zero_right]
      exact (hsmall w (hB hw)).trans_lt (by norm_num)
    have hd := (hA.deriv w (hB hw)).differentiableAt
    have hf := (flowCoefficientsAnalytic.1 _ hu).differentiableAt.comp w hd
    have hg := (flowCoefficientsAnalytic.2 _ hu).differentiableAt.comp w hd
    exact (((hf.div (hA w (hB hw)).differentiableAt (hB0 w hw)).add
      (hg.mul (hA₂ w (hB hw)).differentiableAt)).const_mul (η : ℂ)).differentiableWithinAt
  obtain ⟨P, hP⟩ := hform.isExactOn_ball
  have hL : DifferentiableAt ℂ (fun w => w + Δ w) z :=
    (differentiableAt_id (𝕜 := ℂ) (x := z)).add (hA z (hB hzB)).differentiableAt
  have hzL : z + Δ z ∈ B := by
    rw [show B = ball z (2 * ‖Δ z‖) from rfl, mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith [norm_pos_iff.mpr hb0]
  have hdiff : DifferentiableAt ℂ (fun w => P (w + Δ w) - P w - (η : ℂ)) z :=
    (((hP _ hzL).differentiableAt.comp z hL).sub (hP _ hzB).differentiableAt).sub_const _
  apply hdiff.congr_of_eventuallyEq
  have hneigh : ∀ᶠ w in 𝓝 z, w ∈ B ∧ w + Δ w ∈ B := by
    have h₁ : ∀ᶠ w in 𝓝 z, w ∈ B := isOpen_ball.mem_nhds hzB
    exact h₁.and (hL.continuousAt.eventually_mem (isOpen_ball.mem_nhds hzL))
  filter_upwards [hneigh] with w hw
  rw [extendedLiftError, ite_eq_right (hB0 w hw.1)]
  change (∫ t : ℝ in (0 : ℝ)..1, flowTimeForm η Δ (flowSegment Δ w t) * Δ w) -
      (η : ℂ) = _
  congr 1
  have hm (t : ℝ) (ht : t ∈ unitInterval) : flowSegment Δ w t ∈ B := by
    have hl := (convex_ball z (2 * ‖Δ z‖)) hw.1 hw.2
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hl using 1
    simp [flowSegment, RtFlowDataSpec.flowSegment, Complex.real_smul]
    ring
  have hs (t : ℝ) : HasDerivAt (flowSegment Δ w) (Δ w) t := by
    change HasDerivAt (fun t : ℝ => w + (t : ℂ) * Δ w) (Δ w) t
    exact (hasDerivAt_const t w).add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Δ w)) |>.congr_deriv (by simp)
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (P ∘ flowSegment Δ w) (flowTimeForm η Δ (flowSegment Δ w t) * Δ w) t :=
    (hP _ (hm t (by simpa [uIcc_of_le zero_le_one] using ht))).comp t (hs t)
  have hc : ContinuousOn (fun t => flowTimeForm η Δ (flowSegment Δ w t) * Δ w) unitInterval :=
    ((hform.continuousOn.comp
    (HasDerivAt.continuousOn (fun t (_ : t ∈ unitInterval) => hs t)) hm).mul continuousOn_const)
  simpa [RtFlowDataSpec.flowSegment] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable_of_Icc zero_le_one)

private theorem differentiable_at_displacement_zero {Δ F : ℂ → ℂ} {z : ℂ} {B : ℝ}
    (hΔ : DifferentiableAt ℂ Δ z) (hz : Δ z = 0) (hF : F z = 0)
    (hb : ∀ᶠ w in 𝓝 z, ‖F w‖ ≤ B * ‖Δ w‖ ^ 2) :
    DifferentiableAt ℂ F z := by
  suffices HasDerivAt F 0 z from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hS := hΔ.hasDerivAt.tendsto_slope
  have hlim : Tendsto (fun w => B * ‖w - z‖ * ‖slope Δ z w‖ ^ 2) (𝓝[≠] z) (𝓝 0) := by
    have h₁ : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝[≠] z) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => ‖w - z‖) := by fun_prop
      simpa using hc.continuousAt (x := z) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))
    simpa using (tendsto_const_nhds.mul h₁).mul (hS.norm.pow 2)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwz
  have hn : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
  have he : Δ w = (w - z) * slope Δ z w := by
    simpa [hz, smul_eq_mul] using (sub_smul_slope Δ z w).symm
  rw [slope_def_module, hF, sub_zero, norm_smul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ hn]
  rw [he, norm_mul] at hw
  calc
    _ ≤ B * (‖w - z‖ * ‖slope Δ z w‖)^2 := hw
    _ = _ := by ring


open RtFlowDataSpec (flowStepErrorDomain)

open FlowStepSpec (HasFlowStepExtension)

private theorem omega_open (D : RtFlowDataSpec.FlowDomain) : IsOpen D.omegaLift := by
  cases D with
  | disk => exact isOpen_ball
  | cylinder C =>
    change IsOpen ({z : ℂ |
      C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
      ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper})
    exact (isOpen_lt continuous_const (continuous_coe_real_ereal.comp (Complex.continuous_im.add continuous_const))).inter
      (isOpen_lt (continuous_coe_real_ereal.comp (Complex.continuous_im.sub continuous_const)) continuous_const)

private theorem stepBall_in_collar {D : RtFlowDataSpec.FlowDomain} {z : ℂ} (hz : z ∈ D.omegaLift) :
    ball z (1 / 4) ⊆ flowCollar D := by
  intro w hw
  have hdist := mem_ball.mp hw
  cases D with
  | disk W Δ =>
    change dist z (0 : ℂ) < 1 at hz
    change dist w (0 : ℂ) < 5 / 4
    linarith [dist_triangle w z (0 : ℂ)]
  | cylinder C =>
    have h := (Complex.abs_im_le_norm (w - z)).trans_lt
      (by simpa [dist_eq_norm] using hdist)
    have h' : |w.im - z.im| < 1 / 4 := by simpa using h
    have hl : z.im < w.im + 1 / 4 := by linarith [(abs_lt.mp h').1]
    have hu : w.im - 1 / 4 < z.im := by linarith [(abs_lt.mp h').2]
    change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
      ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
    simp only [add_zero, sub_zero] at hz
    exact ⟨hz.1.trans (EReal.coe_lt_coe_iff.mpr hl),
      (EReal.coe_lt_coe_iff.mpr hu).trans hz.2⟩

private theorem step_on_lift {D : RtFlowDataSpec.FlowDomain} {K A η : ℝ}
    (hK : 0 < K) (hA : 1 ≤ A) (hcoef : ∀ u ∈ coeffBall,
      ‖flowPhi u‖ ≤ A ∧ ‖deriv flowPhi u‖ ≤ A ∧ ‖flowPsi u‖ ≤ A)
    (hη : 0 ≤ η) (hτ : K * D.τ < 1 / 8)
    (hΔ : DiskSpec.HolomorphicOn D.displacementDomain D.Δ)
    (hbounds : ∀ z ∈ flowCollar D,
      closedBall z (1 / 4) ⊆ D.displacementDomain ∧
      ‖D.Δ z‖ + ‖deriv D.Δ z‖ ≤ K * D.τ ∧
      ‖iteratedDeriv 2 D.Δ z‖ + ‖iteratedDeriv 3 D.Δ z‖ ≤ K * D.τ * D.derivativeWeight z) :
    {z ∈ D.omegaLift | D.Δ z ≠ 0} ⊆ flowStepErrorDomain D ∧
    DiskSpec.HolomorphicOn D.omegaLift (extendedLiftError η D.Δ) ∧
    ∀ z ∈ D.omegaLift,
      ‖extendedLiftError η D.Δ z‖ ≤ (640 * A * K) * η * D.τ *
        D.derivativeWeight z * ‖D.Δ z‖^2 := by
  have hzC {z : ℂ} (hz : z ∈ D.omegaLift) : z ∈ flowCollar D :=
    stepBall_in_collar hz (mem_ball_self (by norm_num))
  have hb {z : ℂ} (hz : z ∈ D.omegaLift) : ‖D.Δ z‖ < 1 / 8 := by
    linarith [(hbounds z (hzC hz)).2.1, norm_nonneg (deriv D.Δ z)]
  have hbd {z : ℂ} (hz : z ∈ D.omegaLift) : ball z (1 / 4) ⊆ D.displacementDomain :=
    ball_subset_closedBall.trans (hbounds z (hzC hz)).1
  have hdiff {z : ℂ} (hz : z ∈ D.omegaLift) : DifferentiableOn ℂ D.Δ (ball z (1 / 4)) :=
    fun w hw => (hΔ.2 w (hbd hz hw)).differentiableWithinAt
  have hs {z : ℂ} (hz : z ∈ D.omegaLift) (w : ℂ) (hw : w ∈ ball z (1 / 4)) :
      ‖deriv D.Δ w‖ ≤ 1 / 4 := by
    linarith [(hbounds w (stepBall_in_collar hz hw)).2.1, norm_nonneg (D.Δ w)]
  have hKt {z : ℂ} (hz : z ∈ D.omegaLift) : 0 ≤ K * D.τ :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hbounds z (hzC hz)).2.1
  have hwg {z : ℂ} (hz : z ∈ D.omegaLift) (w : ℂ) (hw : w ∈ ball z (1 / 4)) :
      ‖iteratedDeriv 2 D.Δ w‖ ≤ 2 * (K * D.τ) * D.derivativeWeight z := by
    have hw' : dist w z ≤ 1 / 4 := (mem_ball.mp hw).le
    have hwc := (flowDerivativeWeightComparison D w z (1 / 4) hw').2.2
    have hpos := (flowDerivativeWeightComparison D z w (1 / 4) (by rwa [dist_comm])).1.le
    have H := mul_le_mul_of_nonneg_left hwc (hKt hz)
    nlinarith [(hbounds w (stepBall_in_collar hz hw)).2.2,
      norm_nonneg (iteratedDeriv 3 D.Δ w), mul_nonneg (hKt hz) hpos]
  have hstep {z : ℂ} (hz : z ∈ D.omegaLift) (hz0 : D.Δ z ≠ 0) :=
    step_bound hA hcoef (hdiff hz) (hs hz) (hwg hz) hη hz0 (by
      rw [mem_ball, dist_zero_right]
      linarith [hb hz])
  have hnorm (z : ℂ) (hz : z ∈ D.omegaLift) :
      ‖extendedLiftError η D.Δ z‖ ≤ (640 * A * K) * η * D.τ *
        D.derivativeWeight z * ‖D.Δ z‖^2 := by
    by_cases he : D.Δ z = 0
    · simp [extendedLiftError, he]
    simp only [extendedLiftError, ite_eq_right he]
    convert (hstep hz he).2 using 1
    ring
  refine ⟨?_, ⟨omega_open D, ?_⟩, hnorm⟩
  · rintro z ⟨hz, hz0⟩
    exact ⟨hz, fun t ht => ⟨hbd hz (affine_mem (by
      rw [mem_ball, dist_zero_right]
      linarith [hb hz]) ht), (hstep hz hz0).1 t ht⟩⟩
  · intro z hz
    by_cases hz0 : D.Δ z = 0
    · refine differentiable_at_displacement_zero
        (B := (640 * A * K) * η * D.τ)
        (hΔ.2 z (hbd hz (mem_ball_self (by norm_num)))) hz0
        (by simp [extendedLiftError, hz0]) ?_
      filter_upwards [(show ∀ᶠ w in 𝓝 z, w ∈ D.omegaLift from (omega_open D).mem_nhds hz)] with w hw
      have hweight := (flowDerivativeWeightComparison D w w 0 (by simp)).2.1
      have ht : 0 ≤ D.τ := nonneg_of_mul_nonneg_right (hKt hz) hK
      exact (hnorm w hw).trans (by
        have hcoeff : 0 ≤ (640 * A * K) * η * D.τ := by positivity
        calc
          _ ≤ ((640 * A * K) * η * D.τ) * 1 * ‖D.Δ w‖ ^ 2 := by gcongr
          _ = _ := by rw [mul_one])
    · exact regular_step_holomorphic (hdiff hz) (hs hz) hz0 (hb hz)

private theorem disk_extension {W Δ : ℂ → ℂ} {η C : ℝ}
    (hreg : {z ∈ (RtFlowDataSpec.FlowDomain.disk W Δ).omegaLift | Δ z ≠ 0} ⊆
      flowStepErrorDomain (.disk W Δ))
    (hhol : DiskSpec.HolomorphicOn (RtFlowDataSpec.FlowDomain.disk W Δ).omegaLift (extendedLiftError η Δ))
    (hbound : ∀ z ∈ (RtFlowDataSpec.FlowDomain.disk W Δ).omegaLift,
      ‖extendedLiftError η Δ z‖ ≤ C * η * (RtFlowDataSpec.FlowDomain.disk W Δ).τ *
        (RtFlowDataSpec.FlowDomain.disk W Δ).derivativeWeight z * ‖Δ z‖^2) :
    HasFlowStepExtension (.disk W Δ) η C := by
  refine ⟨hreg, extendedLiftError η Δ, ?_, ?_, trivial, hbound⟩
  · have he : (RtFlowDataSpec.FlowDomain.disk W Δ).filledPoints = ∅ := by
      change (fun _ : RtCylDataSpec.CylinderEnd => (0 : ℂ)) '' ∅ = ∅
      exact image_empty _
    rw [he, union_empty, RtFlowDataSpec.FlowDomain.omega]
    change DiskSpec.HolomorphicOn (id '' _) _
    simpa only [Set.image_id] using hhol
  · intro z hz
    have hz0 := (hz.2 0 (by simp : (0 : ℝ) ∈ unitInterval)).2
    change extendedLiftError η Δ z = flowStepError η Δ z
    have hn : Δ z ≠ 0 := by
      simpa [RtFlowDataSpec.flowSegment, RtFlowDataSpec.FlowDomain.Δ] using hz0
    simp [extendedLiftError, hn]

theorem diskFlowStep : FlowStepSpec.diskFlowStep_type := by
  intro ι l f h W Δ η H
  obtain ⟨A, hA, hcoef⟩ := coefficient_bounds
  obtain ⟨_, hτ, K, hK, hB⟩ := diskFlowBounds l f h W Δ η H
  have hs : ∀ᶠ i in l, K * (RtFlowDataSpec.FlowDomain.disk (W i) (Δ i)).τ < 1 / 8 := by
    have ht : Tendsto (fun i => K * (RtFlowDataSpec.FlowDomain.disk (W i) (Δ i)).τ) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul hτ
    exact ht.eventually_lt_const (by norm_num)
  refine ⟨640 * A * K, by positivity, ?_⟩
  filter_upwards [H.1.1, H.2.1, hB, hs] with i hη hdata hbounds hsmall
  have hΔ : DiskSpec.HolomorphicOn (RtFlowDataSpec.FlowDomain.disk (W i) (Δ i)).displacementDomain (Δ i) :=
    holomorphic_displacement hdata.2.2.1
  obtain ⟨hr, hh, hb⟩ := step_on_lift hK hA hcoef hη.le hsmall hΔ hbounds.2.2.2.1
  exact disk_extension hr hh hb


open RtEndChartSpec (chart strip chartDomain radius)

private theorem cylinder_chart_geometry (C : RtCylDataSpec.CylinderData)
    (hl : C.heights.lower ≠ ⊤) (hu : C.heights.upper ≠ ⊥)
    (hfin : ∃ s : RtCylDataSpec.CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) :
    let D := RtFlowDataSpec.FlowDomain.cylinder C
    ∃ upper a b,
      D.omegaLift = strip upper a b ∧ D.project = chart upper ∧
      D.filledPoints = (if b.isNone then {0} else ∅) := by
  intro D
  have hproj (upper : Bool) (h : (C.heights.lower = ⊥) ↔ upper = false) :
      D.project = chart upper := by
    funext z
    cases upper
    · have he := h.mpr rfl
      simp [D, RtFlowDataSpec.FlowDomain.project, RtFlowDataSpec.FlowDomain.exponentialFactor,
        RtFlowDataSpec.FlowDomain.coordinateSign, RtFlowDataSpec.FlowDomain.endSign, chart,
        RtEndChartSpec.scale, he]
    · have he : C.heights.lower ≠ ⊥ := by simpa using h
      simp [D, RtFlowDataSpec.FlowDomain.project, RtFlowDataSpec.FlowDomain.exponentialFactor,
        RtFlowDataSpec.FlowDomain.coordinateSign, RtFlowDataSpec.FlowDomain.endSign, chart,
        RtEndChartSpec.scale, he]
  cases hL : C.heights.lower using EReal.rec with
  | top => exact (hl hL).elim
  | bot =>
    cases hU : C.heights.upper using EReal.rec with
    | bot => exact (hu hU).elim
    | top =>
      obtain ⟨s, y, hy⟩ := hfin
      cases s <;> simp [RtCylDataSpec.CylinderInterval.endpoint, hL, hU] at hy
    | coe u =>
      refine ⟨false, -C.capHeight .upper, none, ?_, hproj false (by simp [hL]), ?_⟩
      · ext z
        simp [D, RtFlowDataSpec.FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          RtCylDataSpec.CylinderData.truncatedHeights, strip, RtEndChartSpec.height, hL, hU]
      · ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          simp
        · intro hz
          have : z = 0 := by simpa using hz
          subst z
          exact ⟨RtCylDataSpec.CylinderEnd.lower, hL, rfl⟩
  | coe l =>
    cases hU : C.heights.upper using EReal.rec with
    | bot => exact (hu hU).elim
    | top =>
      refine ⟨true, C.capHeight .lower, none, ?_, hproj true (by simp [hL]), ?_⟩
      · ext z
        simp [D, RtFlowDataSpec.FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          RtCylDataSpec.CylinderData.truncatedHeights, strip, RtEndChartSpec.height, hL, hU]
      · ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          simp
        · intro hz
          have : z = 0 := by simpa using hz
          subst z
          exact ⟨RtCylDataSpec.CylinderEnd.upper, hU, rfl⟩
    | coe u =>
      refine ⟨true, C.capHeight .lower, some (C.capHeight .upper), ?_,
        hproj true (by simp [hL]), ?_⟩
      · ext z
        simp [D, RtFlowDataSpec.FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          RtCylDataSpec.CylinderData.truncatedHeights, strip, RtEndChartSpec.height, hL, hU]
      · ext z
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mem_empty_iff_false, iff_false]
        rintro ⟨s, hs, rfl⟩
        cases s
        · exact EReal.coe_ne_bot l (hL.symm.trans hs)
        · exact EReal.coe_ne_top u (hU.symm.trans hs)

private theorem lift_error_periodic {D : RtFlowDataSpec.FlowDomain} {η : ℝ}
    (hΔ : DiskSpec.HolomorphicOn D.displacementDomain D.Δ)
    (hp : ∀ z ∈ D.displacementDomain, D.Δ (z + 1) = D.Δ z)
    (hreg : {z ∈ D.omegaLift | D.Δ z ≠ 0} ⊆ flowStepErrorDomain D)
    (hsub : D.omegaLift ⊆ D.displacementDomain) :
    ∀ z ∈ D.omegaLift, extendedLiftError η D.Δ (z + 1) = extendedLiftError η D.Δ z := by
  have hp' := periodic_deriv_on hΔ.1 hp hΔ.2
  have ha : AnalyticOnNhd ℂ D.Δ D.displacementDomain :=
    (show DifferentiableOn ℂ D.Δ D.displacementDomain from
      fun z hz => (hΔ.2 z hz).differentiableWithinAt).analyticOnNhd hΔ.1
  have hp'' : ∀ z ∈ D.displacementDomain,
      iteratedDeriv 2 D.Δ (z + 1) = iteratedDeriv 2 D.Δ z := by
    change ∀ z ∈ D.displacementDomain,
      iteratedDeriv (1 + 1) D.Δ (z + 1) = iteratedDeriv (1 + 1) D.Δ z
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact periodic_deriv_on hΔ.1 hp' (fun z hz => (ha.deriv z hz).differentiableAt)
  intro z hz
  have he := hp z (hsub hz)
  simp only [extendedLiftError, he]
  split
  · rfl
  · rename_i hz0
    have hr := hreg ⟨hz, hz0⟩
    change (∫ t : ℝ in (0 : ℝ)..1, flowTimeForm η D.Δ (flowSegment D.Δ (z + 1) t) *
      D.Δ (z + 1)) - (η : ℂ) = _
    rw [he]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hseg : flowSegment D.Δ (z + 1) t = flowSegment D.Δ z t + 1 := by
      change (z + 1) + (t : ℂ) * D.Δ (z + 1) = z + (t : ℂ) * D.Δ z + 1
      rw [he]
      ring
    change RtFlowDataSpec.flowTimeForm η D.Δ (flowSegment D.Δ (z + 1) t) * D.Δ z =
      RtFlowDataSpec.flowTimeForm η D.Δ (flowSegment D.Δ z t) * D.Δ z
    rw [hseg]
    unfold RtFlowDataSpec.flowTimeForm
    have hm := (hr.2 t ht).1
    rw [hp _ hm, hp' _ hm, hp'' _ hm]

private theorem cylinder_error_descent {C : RtCylDataSpec.CylinderData} {F : ℂ → ℂ}
    (hF : DiskSpec.HolomorphicOn (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift F)
    (hp : ∀ z ∈ (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift, F (z + 1) = F z)
    (hb : ∃ M : ℝ, ∀ z ∈ (RtFlowDataSpec.FlowDomain.cylinder C).omegaLift, ‖F z‖ ≤ M)
    (hl : C.heights.lower ≠ ⊤) (hu : C.heights.upper ≠ ⊥)
    (hfin : ∃ s : RtCylDataSpec.CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) :
    let D := RtFlowDataSpec.FlowDomain.cylinder C
    ∃ G : ℂ → ℂ, DiskSpec.HolomorphicOn (D.omega ∪ D.filledPoints) G ∧
      EqOn (G ∘ D.project) F D.omegaLift ∧
      ∀ z, D.project (z + 1) = D.project z := by
  intro D
  obtain ⟨upper, a, b, hstrip, hchart, hfilled⟩ := cylinder_chart_geometry C hl hu hfin
  change D.omegaLift = _ at hstrip
  change D.project = _ at hchart
  change D.filledPoints = _ at hfilled
  have hexp := stripExponential upper a b
  have himage : D.omega = chartDomain a b := by
    rw [RtFlowDataSpec.FlowDomain.omega, hchart, hstrip]
    exact subset_antisymm hexp.1.image_subset hexp.2.1
  have hper : ∀ z, chart upper (z + 1) = chart upper z := by
    intro z
    exact ((hexp.2.2.2.2 z (z + 1)).mpr ⟨1, by simp⟩).symm
  have hf : DifferentiableOn ℂ F (strip upper a b) := by
    rw [← hstrip]
    exact fun z hz => (hF.2 z hz).differentiableWithinAt
  have hP : RtEndChartSpec.UnitPeriodicOn (strip upper a b) F := by
    rw [← hstrip]
    exact hp
  rw [himage, hfilled, hchart, hstrip]
  cases b with
  | none =>
    have hdomain : chartDomain a none ∪ {0} = ball 0 (radius a) := by
      ext z
      rw [mem_union, mem_singleton_iff, mem_ball, dist_zero_right]
      change (0 < ‖z‖ ∧ ‖z‖ < radius a) ∨ z = 0 ↔ _
      by_cases hz : z = 0
      · simp [hz, radius, Real.exp_pos]
      · simp [hz, norm_pos_iff.mpr hz]
    simp only [Option.isNone_none, ite_true, hdomain]
    have hB : ∃ M : ℝ, ∀ z ∈ strip upper a none, ‖F z‖ ≤ M := by
      rw [← hstrip]
      exact hb
    obtain ⟨G, hG, hEq, _⟩ := periodicEndRemovable upper a F hf hP hB
    exact ⟨G, ⟨isOpen_ball, fun z hz => hG.differentiableAt (isOpen_ball.mem_nhds hz)⟩, hEq, hper⟩
  | some b =>
    have hopen : IsOpen (chartDomain a (some b)) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    obtain ⟨G, hG, hEq, _⟩ := periodicStripDescent upper a (some b) F hf hP
    simpa using (show ∃ G : ℂ → ℂ, DiskSpec.HolomorphicOn (chartDomain a (some b)) G ∧
      EqOn (G ∘ chart upper) F (strip upper a (some b)) ∧
      ∀ z, chart upper (z + 1) = chart upper z from
      ⟨G, ⟨hopen, fun z hz => hG.differentiableAt (hopen.mem_nhds hz)⟩, hEq, hper⟩)


theorem cylinderFlowStep : FlowStepSpec.cylinderFlowStep_type := by
  intro ι l r D η mStar H
  obtain ⟨A, hA, hcoef⟩ := coefficient_bounds
  obtain ⟨_, hτ, K, hK, hB⟩ := (cylinderFlowBounds l r D η mStar H).1
  have hs : ∀ᶠ i in l, K * (RtFlowDataSpec.FlowDomain.cylinder (D i)).τ < 1 / 8 := by
    have ht : Tendsto (fun i => K * (RtFlowDataSpec.FlowDomain.cylinder (D i)).τ) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul hτ
    exact ht.eventually_lt_const (by norm_num)
  refine ⟨640 * A * K, by positivity, ?_⟩
  filter_upwards [H.1.1, H.2.1.1, H.2.2.1, hB, hs] with i hη hdata hc hbounds hsmall
  let C := D i
  let d := RtFlowDataSpec.FlowDomain.cylinder C
  have hΔ : DiskSpec.HolomorphicOn d.displacementDomain d.Δ :=
    holomorphic_displacement hdata.2.2.2.2.1.1
  have hper : ∀ z ∈ d.displacementDomain, d.Δ (z + 1) = d.Δ z :=
    hdata.2.2.2.2.1.2.1
  have hB' := hbounds.2.2.2.1
  obtain ⟨hr, hh, hb⟩ := step_on_lift hK hA hcoef hη.le hsmall hΔ hB'
  have hsub : d.omegaLift ⊆ d.displacementDomain := fun z hz =>
    (hB' z (hbounds.2.1 hz)).1 (mem_closedBall_self (by norm_num))
  have hp := lift_error_periodic (η := η i) hΔ hper hr hsub
  have hzero := hdata.2.1.2.1
  have hl : C.heights.lower ≠ ⊤ := ne_of_lt (hzero.1.trans (EReal.coe_lt_top _))
  have hu : C.heights.upper ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans hzero.2)
  have hglobal : ∃ M : ℝ, ∀ z ∈ d.omegaLift, ‖extendedLiftError (η i) d.Δ z‖ ≤ M := by
    refine ⟨640 * A * K * η i * d.τ, fun z hz => (hb z hz).trans ?_⟩
    have hsize : ‖d.Δ z‖ ≤ 1 := by
      linarith [(hB' z (hbounds.2.1 hz)).2.1, norm_nonneg (deriv d.Δ z)]
    have hw := (flowDerivativeWeightComparison d z z 0 (by simp)).2.1
    have ht : 0 ≤ d.τ := le_of_lt hdata.1
    calc
      _ ≤ (640 * A * K * η i * d.τ) * 1 * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hsize
      _ = _ := by ring
  obtain ⟨G, hG, hEq, hP⟩ := cylinder_error_descent hh hp hglobal hl hu hc.1
  refine ⟨hr, G, hG, ?_, fun z _ => congrArg G (hP z), ?_⟩
  · intro z hz
    have hn : (RtFlowDataSpec.FlowDomain.cylinder (D i)).Δ z ≠ 0 := by
      simpa [RtFlowDataSpec.flowSegment] using (hz.2 0 (by simp : (0 : ℝ) ∈ unitInterval)).2
    exact (hEq hz.1).trans (by simp [extendedLiftError, hn])
  · intro z hz
    exact (congrArg norm (hEq hz)).le.trans (hb z hz)

end YeChenII
