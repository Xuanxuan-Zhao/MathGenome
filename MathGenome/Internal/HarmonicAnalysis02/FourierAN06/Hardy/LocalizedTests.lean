import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.LocalizedTests

noncomputable section

open scoped ENNReal ContDiff

namespace FourierAN06.Hardy.LocalizedTests

open RealHardyDefinitions
open ExpandedFA.PartIV.HardyMaximalSpec (coordinatePartial IsTest)
open ExpandedFA.PartIV.HardyFixedMaximalSpec (kernelTest)

private theorem coordinatePartial_recenter {d k : ℕ} (β : Fin k → Fin d)
    {u : Euclidean d → ℂ} (hu : ContDiff ℝ ∞ u) (c z : Euclidean d) (t b : ℝ) :
    coordinatePartial β (fun y => b • u (c + t • y)) z =
      b • (t ^ k • coordinatePartial β u (c + t • z)) := by
  have hshift : ContDiff ℝ k (fun y => u (c + y)) :=
    (hu.of_le (by simp)).comp (by fun_prop)
  have hscale : ContDiff ℝ k (fun y => u (c + t • y)) := hshift.comp (by fun_prop)
  unfold coordinatePartial
  rw [iteratedFDeriv_const_smul_apply' hscale.contDiffAt,
    congrFun (iteratedFDeriv_comp_const_smul t hshift) z, iteratedFDeriv_comp_add_left]
  rfl

/-- Control a localized smooth test against a tempered distribution by the
nontangential grand maximal function. -/
theorem localized_test_bound : Specs.FourierAN06.Hardy.LocalizedTests.LocalizedTestBound := by
  intro d N _ C hC
  let R : ℝ := C + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R ^ N * R ^ d, by positivity, ?_⟩
  intro f ℓ hℓ c A hA v hv hs hderiv x hx
  let hc : HasCompactSupport v :=
    (isCompact_closedBall c (C * ℓ)).of_isClosed_subset (isClosed_tsupport v) hs
  change ‖pairing f (hc.toSchwartzMap hv)‖ₑ ≤ _
  rcases hA.eq_or_lt with rfl | hApos
  · have hvzero : hc.toSchwartzMap hv = 0 := by
      apply SchwartzMap.ext
      intro z
      have hz := hderiv 0 (Nat.zero_le N) Fin.elim0 z
      have hz' : ‖v z‖ ≤ 0 := by
        simpa [coordinatePartial, iteratedFDeriv_zero_apply] using hz
      exact norm_le_zero_iff.mp hz'
    rw [hvzero]
    simp [Specs.FourierAN06.Hardy.RealHardyDefinitions.pairing]
  let t : Scale := ⟨R * ℓ, mul_pos hRpos hℓ⟩
  have ht : 0 < t.val := t.property
  have hrad : C * ℓ < t.val := by
    exact mul_lt_mul_of_pos_right (by dsimp [R]; linarith) hℓ
  let B : ℝ := A * R ^ N
  have hB : 0 < B := mul_pos hApos (pow_pos hRpos _)
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let u : Euclidean d → ℂ := L ∘ v
  have hu : ContDiff ℝ ∞ u := hv.continuousLinearMap_comp L
  have hus : tsupport u ⊆ tsupport v := by
    apply closure_mono
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    exact fun hzv => hz (by simp [u, hzv])
  have hud (k : ℕ) (β : Fin k → Fin d) (z : Euclidean d) :
      ‖coordinatePartial β u z‖ = ‖coordinatePartial β v z‖ := by
    unfold coordinatePartial u
    rw [L.iteratedFDeriv_comp_left hv.contDiffAt (by simp)]
    simp [L]
  let θ₀ : Euclidean d → ℂ := fun z => B⁻¹ • u (c + (-t.val) • z)
  have hθ₀ : IsTest N θ₀ := by
    refine ⟨(hu.comp (by fun_prop)).const_smul _, ?_, ?_⟩
    · intro z hz
      have hz' : z ∈ tsupport (fun y => u (c + (-t.val) • y)) :=
        tsupport_smul_subset_right (fun _ => B⁻¹) _ hz
      have hzu : c + (-t.val) • z ∈ tsupport u :=
        tsupport_comp_subset_preimage (f := fun y => c + (-t.val) • y) u (by fun_prop) hz'
      have hdist := (Metric.mem_closedBall.mp (hs (hus hzu))).trans_lt hrad
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht] at hdist
      rw [Metric.mem_ball, dist_zero_right]
      exact (mul_lt_mul_iff_right₀ ht).mp (by simpa only [mul_one] using hdist)
    · intro k hk β z
      change ‖coordinatePartial β (fun y => B⁻¹ • u (c + (-t.val) • y)) z‖ ≤ 1
      rw [coordinatePartial_recenter β hu, norm_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hB), Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos ht, hud]
      calc
        B⁻¹ * (t.val ^ k * ‖coordinatePartial β v (c + (-t.val) • z)‖)
          ≤ B⁻¹ * (t.val ^ k * (A * (ℓ ^ k)⁻¹)) := by
            gcongr
            exact hderiv k hk β _
        _ = B⁻¹ * (A * R ^ k) := by
          change B⁻¹ * ((R * ℓ) ^ k * (A * (ℓ ^ k)⁻¹)) = _
          rw [mul_pow]
          field_simp [hℓ.ne']
        _ ≤ B⁻¹ * B := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hB.le)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk) hApos.le
        _ = 1 := inv_mul_cancel₀ hB.ne'
  obtain ⟨θ, hθ⟩ := grandTest_representable hθ₀
  have hterm : ‖convolve θ.val f t c‖ₑ ≤ grandMaximal N f x := by
    unfold grandMaximal Specs.FourierAN06.Hardy.RealHardyDefinitions.grandMaximal
    exact le_iSup_of_le θ (le_iSup_of_le t (le_iSup_of_le c
      (le_iSup_of_le (hx.trans_lt hrad) le_rfl)))
  have htest : (hc.toSchwartzMap hv).postcompCLM L = (B * t.val ^ d) • kernelTest θ.val t c := by
    apply SchwartzMap.ext
    intro z
    rw [SchwartzMap.postcompCLM_apply, smul_apply, kernelTest_apply]
    change u z = (B * t.val ^ d) • ((t.val ^ d)⁻¹ • θ.val (t.val⁻¹ • (c - z)))
    have hpoint : c + (-t.val) • (t.val⁻¹ • (c - z)) = z := by
      rw [neg_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← sub_eq_add_neg, sub_sub_cancel]
    rw [show θ.val (t.val⁻¹ • (c - z)) = θ₀ (t.val⁻¹ • (c - z)) from congrFun hθ _,
      show θ₀ (t.val⁻¹ • (c - z)) = B⁻¹ • u z by dsimp only [θ₀]; rw [hpoint],
      smul_smul, smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ ht.ne'),
      mul_inv_cancel₀ hB.ne', one_smul]
  have hpair : pairing f (hc.toSchwartzMap hv) = (B * t.val ^ d) • convolve θ.val f t c := by
    change f ((hc.toSchwartzMap hv).postcompCLM L) = (B * t.val ^ d) • f (kernelTest θ.val t c)
    rw [htest, LinearMapClass.map_smul_of_tower]
  have hcoef : B * t.val ^ d = R ^ N * R ^ d * A * ℓ ^ d := by
    change A * R ^ N * (R * ℓ) ^ d = _
    rw [mul_pow]
    ring
  rw [hpair, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hB (pow_pos ht _)), ENNReal.ofReal_mul (by positivity),
    ofReal_norm, hcoef]
  gcongr

end FourierAN06.Hardy.LocalizedTests
