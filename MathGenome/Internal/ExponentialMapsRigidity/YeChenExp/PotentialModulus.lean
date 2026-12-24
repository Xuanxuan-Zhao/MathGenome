import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyKernel
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PotentialModulus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal BigOperators
open Specs.YeChenExp.PotentialModulus

namespace YeChenExp

open private measurable_cauchyKernel norm_cauchyKernel from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyKernel

private def dyadicRadius (R : ℝ) (n : ℕ) : ℝ := R * (1 / 2 : ℝ) ^ n

private theorem dyadicRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < dyadicRadius R n := by
  unfold dyadicRadius
  positivity

private theorem dyadicRadius_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    dyadicRadius R n ≤ R := by
  simpa [dyadicRadius] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (n := n)) hR

private theorem dyadicRadius_succ (R : ℝ) (n : ℕ) :
    dyadicRadius R (n + 1) = dyadicRadius R n / 2 := by
  simp [dyadicRadius, pow_succ, div_eq_mul_inv, mul_assoc]

private theorem dyadicRadius_pow {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (p : ℝ) :
    dyadicRadius R n ^ p = R ^ p * ((1 / 2 : ℝ) ^ p) ^ n := by
  unfold dyadicRadius
  rw [Real.mul_rpow hR (by positivity), ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    mul_comm (n : ℝ) p, Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]

private theorem exists_dyadicRadius {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ n, dyadicRadius R (n + 1) ≤ d ∧ d < dyadicRadius R n := by
  have hR := hd.trans hdR
  have hex : ∃ n, dyadicRadius R n ≤ d := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hR)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by simpa [dyadicRadius, mul_comm R] using ((lt_div_iff₀ hR).mp hn).le⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (by
    intro h
    have hfind := Nat.find_spec hex
    rw [h] at hfind
    exact hdR.not_ge (by simpa [dyadicRadius] using hfind))
  exact ⟨n, by have h := Nat.find_spec hex; rw [hn] at h; exact h,
    lt_of_not_ge (Nat.find_min hex (by rw [hn]; omega))⟩

private theorem annulus_integral_bound {μ : Measure ℂ} {z : ℂ} {r A α p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (_hA : 0 ≤ A)
    (hmass : μ (ball z r) ≤ ENNReal.ofReal (A * r ^ (1 + α))) :
    (∫⁻ w in ball z r \ ball z (r / 2), ENNReal.ofReal (dist w z ^ (-p)) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * A * r ^ (1 + α - p)) := by
  have hmeas : MeasurableSet (ball z r \ ball z (r / 2)) :=
    measurableSet_ball.diff measurableSet_ball
  calc
    _ ≤ ∫⁻ _ in ball z r \ ball z (r / 2), ENNReal.ofReal ((r / 2) ^ (-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hmeas] with w hw
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        (not_lt.mp (fun h => hw.2 (mem_ball.mpr h))) (neg_nonpos.mpr hp))
    _ ≤ ENNReal.ofReal ((r / 2) ^ (-p)) * ENNReal.ofReal (A * r ^ (1 + α)) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact (measure_mono sdiff_subset).trans hmass
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow hr.le (by norm_num),
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul,
        show 1 + α - p = -p + (1 + α) by ring, Real.rpow_add hr (-p) (1 + α)]
      congr 1
      ring

-- The near annuli contribute a summable geometric series for every positive exponent.
private theorem near_integral_bound {μ : Measure ℂ} {z : ℂ} {r A α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 < α)
    (hmass : ∀ t, 0 < t → t ≤ r → μ (ball z t) ≤ ENNReal.ofReal (A * t ^ (1 + α))) :
    (∫⁻ w in ball z r, ENNReal.ofReal (dist w z ^ (-1 : ℝ)) ∂μ) ≤
      ENNReal.ofReal (2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹ * r ^ α) := by
  let ann := fun n : ℕ => ball z (dyadicRadius r n) \ ball z (dyadicRadius r (n + 1))
  have hsub : ball z r ⊆ {z} ∪ ⋃ n, ann n := by
    intro w hw
    rcases eq_or_ne w z with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨n, hn, hn'⟩ := exists_dyadicRadius (dist_pos.mpr hne) (mem_ball.mp hw)
      exact Or.inr (mem_iUnion.mpr ⟨n, mem_ball.mpr hn', fun h => hn.not_gt (mem_ball.mp h)⟩)
  have hsingle : (∫⁻ w in ({z} : Set ℂ), ENNReal.ofReal (dist w z ^ (-1 : ℝ)) ∂μ) = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_singleton z) (g := fun _ => 0)]
    · simp
    · intro w hw
      subst w
      simp
  calc
    _ ≤ ∫⁻ w in {z} ∪ ⋃ n, ann n, ENNReal.ofReal (dist w z ^ (-1 : ℝ)) ∂μ :=
      lintegral_mono_set hsub
    _ ≤ ∑' n, ∫⁻ w in ann n, ENNReal.ofReal (dist w z ^ (-1 : ℝ)) ∂μ := by
      refine (lintegral_union_le _ _ _).trans ?_
      rw [hsingle, zero_add]
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * A * r ^ α) * ENNReal.ofReal ((1 / 2 : ℝ) ^ α) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      unfold ann
      rw [dyadicRadius_succ]
      have hh := annulus_integral_bound (p := 1) (dyadicRadius_pos hr n) zero_le_one hA
        (hmass _ (dyadicRadius_pos hr n) (dyadicRadius_le hr.le n))
      rw [Real.rpow_one, show 1 + α - 1 = α by ring, dyadicRadius_pow hr.le,
        ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at hh
      exact hh
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (by positivity), ← ENNReal.ofReal_inv_of_pos,
        ← ENNReal.ofReal_mul (by positivity)]
      · congr 1
        ring
      · exact sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)

private theorem dyadic_annuli_integral_bound {μ : Measure ℂ} {z : ℂ} {R A α : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A)
    (hmass : ∀ t, 0 < t → t ≤ R → μ (ball z t) ≤ ENNReal.ofReal (A * t ^ (1 + α)))
    (n : ℕ) :
    (∫⁻ w in ball z R \ ball z (dyadicRadius R n),
      ENNReal.ofReal (dist w z ^ (-2 : ℝ)) ∂μ) ≤
      ENNReal.ofReal (4 * A * R ^ (α - 1) *
        ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (α - 1)) ^ j) := by
  let g : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (dist w z ^ (-2 : ℝ))
  induction n with
  | zero => simp [dyadicRadius]
  | succ n ih =>
    have hunion : ball z R \ ball z (dyadicRadius R (n + 1)) ⊆
        (ball z R \ ball z (dyadicRadius R n)) ∪
        (ball z (dyadicRadius R n) \ ball z (dyadicRadius R (n + 1))) := by
      intro w hw
      by_cases h : w ∈ ball z (dyadicRadius R n)
      · exact Or.inr ⟨h, hw.2⟩
      · exact Or.inl ⟨hw.1, h⟩
    have hAnn := annulus_integral_bound (p := 2) (dyadicRadius_pos hR n) (by norm_num) hA
      (hmass _ (dyadicRadius_pos hR n) (dyadicRadius_le hR.le n))
    rw [show 1 + α - 2 = α - 1 by ring, dyadicRadius_pow hR.le,
      Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, ← mul_assoc] at hAnn
    change (∫⁻ w in ball z R \ ball z (dyadicRadius R (n + 1)), g w ∂μ) ≤ _
    apply (lintegral_mono_set hunion).trans
    apply (lintegral_union_le g _ _).trans
    have hab := add_le_add ih hAnn
    refine (show _ ≤ _ from by simpa only [g, dyadicRadius_succ] using hab).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_range_succ, mul_add]

private theorem outer_integral_bound {μ : Measure ℂ} {z : ℂ} {R M p : ℝ}
    (hR : 0 < R) (hp : 0 ≤ p) (hM : μ univ ≤ ENNReal.ofReal M) :
    (∫⁻ w in (ball z R)ᶜ, ENNReal.ofReal (dist w z ^ (-p)) ∂μ) ≤
      ENNReal.ofReal (R ^ (-p) * M) := by
  calc
    _ ≤ ∫⁻ _ in (ball z R)ᶜ, ENNReal.ofReal (R ^ (-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_ball.compl] with w hw
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR
        (not_lt.mp (fun h => hw (mem_ball.mpr h))) (neg_nonpos.mpr hp))
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact (measure_mono (subset_univ _)).trans hM

private theorem kernel_difference_bound {w z z' : ℂ}
    (hs : 0 < dist z z') (hw : 2 * dist z z' ≤ dist w z) :
    ‖cauchyKernel (z - w) - cauchyKernel (z' - w)‖ ≤
      (2 / Real.pi) * dist z z' * dist w z ^ (-2 : ℝ) := by
  have hd : 0 < dist w z := by linarith
  have hd' : 0 < dist w z' := by
    linarith [dist_triangle w z' z, dist_comm z' z]
  have hne : z - w ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hd).symm
  have hne' : z' - w ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hd').symm
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have id : cauchyKernel (z - w) - cauchyKernel (z' - w) =
      (z' - z) / ((Real.pi : ℂ) * (z - w) * (z' - w)) := by
    change 1 / ((Real.pi : ℂ) * (z - w)) - 1 / ((Real.pi : ℂ) * (z' - w)) = _
    field_simp
    ring
  rw [id, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm z' z, dist_comm z' w, dist_comm z w,
    Real.rpow_neg hd.le, Real.rpow_two]
  have htriangle : dist w z ≤ 2 * dist w z' := by
    linarith [dist_triangle w z' z, dist_comm z' z]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2 / Real.pi) * dist z z' * (dist w z ^ 2)⁻¹ *
        (Real.pi * dist w z * dist w z') := by
      apply le_of_eq_of_le (b := dist z z' * (dist w z)⁻¹ * dist w z)
      · field_simp
      · calc
          _ ≤ dist z z' * (dist w z)⁻¹ * (2 * dist w z') :=
            mul_le_mul_of_nonneg_left htriangle (by positivity)
          _ = _ := by field_simp

private def modulus (α s : ℝ) : ℝ :=
  if α = 1 then s * (1 + |Real.log s|) else s ^ α

private theorem pow_le_modulus {α s : ℝ} (hs : 0 ≤ s) :
    s ^ α ≤ modulus α s := by
  unfold modulus
  split
  · rename_i h
    rw [h, Real.rpow_one]
    nlinarith [abs_nonneg (Real.log s)]
  · rfl

-- At the endpoint every far annulus has the same bound, so the sum counts scales.
private theorem dyadic_sum_modulus {R α : ℝ} (hR : 0 < R) (hR' : R ≤ 1) (hα : α ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ dyadicRadius R n →
      s * (R ^ (α - 1) * ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (α - 1)) ^ j)
        ≤ D * modulus α s := by
  by_cases h : α = 1
  · subst α
    let L := Real.log 2
    have hL : 0 < L := Real.log_pos (by norm_num)
    refine ⟨L⁻¹, by positivity, ?_⟩
    intro n s hs hsn
    have hlog := Real.log_le_log hs hsn
    rw [dyadicRadius, Real.log_mul hR.ne' (by positivity : ((1 / 2 : ℝ) ^ n) ≠ 0),
      Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hlog
    have hn : (n : ℝ) ≤ |Real.log s| / L := by
      apply (le_div_iff₀ hL).2
      have hlogR := Real.log_nonpos hR.le hR'
      have hlogS := neg_le_abs (Real.log s)
      dsimp [L]
      linarith
    simp only [sub_self, Real.rpow_zero, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul, modulus]
    calc
      _ ≤ s * (|Real.log s| / L) := mul_le_mul_of_nonneg_left hn hs.le
      _ ≤ L⁻¹ * (s * (1 + |Real.log s|)) := by
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg hs.le (inv_nonneg.mpr hL.le)]
  · let q := (1 / 2 : ℝ) ^ (α - 1)
    have hq : 1 < q := by
      have hh := Real.rpow_lt_rpow_of_neg (by norm_num : 0 < (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1) (show α - 1 < 0 by exact sub_neg.mpr (lt_of_le_of_ne hα h))
      simpa [q] using hh
    refine ⟨(q - 1)⁻¹, by positivity, ?_⟩
    intro n s hs hsn
    have hsum : (∑ j ∈ Finset.range n, q ^ j) ≤ q ^ n * (q - 1)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (sub_pos.mpr hq)).2
      rw [geom_sum_mul]
      linarith
    change s * (R ^ (α - 1) * ∑ j ∈ Finset.range n, q ^ j) ≤ _
    calc
      _ ≤ s * (R ^ (α - 1) * (q ^ n * (q - 1)⁻¹)) := by gcongr
      _ = (q - 1)⁻¹ * (s * dyadicRadius R n ^ (α - 1)) := by
        rw [dyadicRadius_pow hR.le]; dsimp [q]; ring
      _ ≤ (q - 1)⁻¹ * (s * s ^ (α - 1)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos hs hsn (sub_nonpos.mpr hα)
        gcongr
      _ = _ := by
        nth_rw 1 [← Real.rpow_one s]
        rw [← Real.rpow_add hs]
        simp [modulus, h, show 1 + (α - 1) = α by ring]

private def radialWeight (z : ℂ) (p : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (dist w z ^ (-p))

private theorem measurable_radialWeight (z : ℂ) (p : ℝ) :
    Measurable (radialWeight z p) := by
  unfold radialWeight
  fun_prop

private theorem norm_kernel_radial (z w : ℂ) :
    ‖cauchyKernel (z - w)‖ₑ = ENNReal.ofReal Real.pi⁻¹ * radialWeight z 1 w := by
  rw [← ofReal_norm, norm_cauchyKernel, mul_inv, radialWeight, Real.rpow_neg_one,
    dist_comm w z, dist_eq_norm, ENNReal.ofReal_mul (by positivity)]

private theorem weighted_kernel_integral {μ : Measure ℂ} {S : Set ℂ}
    (_hS : MeasurableSet S) (z : ℂ) :
    (∫⁻ w in S, ‖cauchyKernel (z - w)‖ₑ ∂μ) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in S, radialWeight z 1 w ∂μ := by
  simp_rw [norm_kernel_radial]
  exact lintegral_const_mul _ (measurable_radialWeight _ _)

private theorem kernel_integral_bound {μ : Measure ℂ} {A R α M : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hα : 0 < α) (hM₀ : 0 ≤ M) (hM : μ univ ≤ ENNReal.ofReal M)
    (hmass : ∀ z r, 0 < r → r ≤ R → μ (ball z r) ≤ ENNReal.ofReal (A * r ^ (1 + α)))
    (z : ℂ) :
    (∫⁻ w, ‖cauchyKernel (z - w)‖ₑ ∂μ) ≤
      ENNReal.ofReal (Real.pi⁻¹ *
        (2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹ * R ^ α + R⁻¹ * M)) := by
  rw [← lintegral_add_compl _ (measurableSet_ball (x := z) (ε := R)),
    weighted_kernel_integral measurableSet_ball, weighted_kernel_integral measurableSet_ball.compl,
    ← mul_add, ENNReal.ofReal_mul (show 0 ≤ Real.pi⁻¹ by positivity)]
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  apply mul_le_mul_right
  have hnear := near_integral_bound hR hA hα (hmass z)
  have hout := outer_integral_bound (z := z) hR zero_le_one hM
  simp only [radialWeight, Real.rpow_neg_one] at hnear ⊢
  simp only [Real.rpow_neg_one] at hout
  exact (add_le_add hnear hout).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private theorem far_integral_bound {μ : Measure ℂ} {z : ℂ} {R A α M : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hM₀ : 0 ≤ M) (hM : μ univ ≤ ENNReal.ofReal M)
    (hmass : ∀ t, 0 < t → t ≤ R → μ (ball z t) ≤ ENNReal.ofReal (A * t ^ (1 + α)))
    (n : ℕ) :
    (∫⁻ w in (ball z (dyadicRadius R n))ᶜ, radialWeight z 2 w ∂μ) ≤
      ENNReal.ofReal (4 * A * (R ^ (α - 1) *
        ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (α - 1)) ^ j) + R ^ (-2 : ℝ) * M) := by
  have hsub : (ball z (dyadicRadius R n))ᶜ ⊆
      (ball z R \ ball z (dyadicRadius R n)) ∪ (ball z R)ᶜ := by
    intro w hw
    by_cases h : w ∈ ball z R
    · exact Or.inl ⟨h, hw⟩
    · exact Or.inr h
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  have h₁ := dyadic_annuli_integral_bound hR hA hmass n
  have h₂ := outer_integral_bound (z := z) hR (p := 2) (by norm_num) hM
  rw [mul_assoc (4 * A)] at h₁
  exact (add_le_add h₁ h₂).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private theorem kernel_difference_integral_bound {μ : Measure ℂ} {A R α M : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hR₁ : R ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hM₀ : 0 ≤ M) (hM : μ univ ≤ ENNReal.ofReal M)
    (hmass : ∀ z r, 0 < r → r ≤ R → μ (ball z r) ≤ ENNReal.ofReal (A * r ^ (1 + α)))
    {D : ℝ} (hD : 0 ≤ D)
    (hSum : ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ dyadicRadius R n →
      s * (R ^ (α - 1) * ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (α - 1)) ^ j)
        ≤ D * modulus α s)
    (z z' : ℂ) (hs : 0 < dist z z') (hsR : dist z z' ≤ R / 8) :
    (∫⁻ w, ‖cauchyKernel (z - w) - cauchyKernel (z' - w)‖ₑ ∂μ) ≤
      ENNReal.ofReal ((2 * Real.pi⁻¹ * (2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹) * 5 ^ α +
        2 / Real.pi * (4 * A * D + R ^ (-2 : ℝ) * M)) * modulus α (dist z z')) := by
  let s := dist z z'
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  let N := 2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨n, hn, hn'⟩ := exists_dyadicRadius (show 0 < 2 * s by positivity)
    (show 2 * s < R by dsimp [s]; linarith)
  let r := dyadicRadius R n
  rw [dyadicRadius_succ] at hn
  have hr₂ : 2 * s < r := hn'
  have hr₅ : r + s ≤ 5 * s := by dsimp [r]; linarith
  have h5R : 5 * s ≤ R := by dsimp [s]; linarith
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith
  have hsMod : s ≤ modulus α s :=
    (Real.self_le_rpow_of_le_one hs.le hs₁ hα₁).trans (pow_le_modulus hs.le)
  let g : ℂ → ℝ≥0∞ := fun w => ‖cauchyKernel (z - w) - cauchyKernel (z' - w)‖ₑ
  have hmk (a : ℂ) : Measurable (fun w : ℂ => ‖cauchyKernel (a - w)‖ₑ) :=
    (measurable_cauchyKernel.comp (measurable_const.sub measurable_id)).enorm
  have hNear (a : ℂ) (ha : ball z r ⊆ ball a (5 * s)) :
      (∫⁻ w in ball z r, ‖cauchyKernel (a - w)‖ₑ ∂μ) ≤
        ENNReal.ofReal (Real.pi⁻¹ * N * (5 * s) ^ α) := by
    apply (lintegral_mono_set ha).trans
    rw [weighted_kernel_integral measurableSet_ball, mul_assoc, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right
      (near_integral_bound (μ := μ) (z := a) (show 0 < 5 * s by positivity) hA hα
        (fun t ht ht' => hmass a t ht (ht'.trans h5R))) _
  have hnear : (∫⁻ w in ball z r, g w ∂μ) ≤ ENNReal.ofReal
      (2 * Real.pi⁻¹ * N * 5 ^ α * modulus α s) := by
    have hz' : ball z r ⊆ ball z' (5 * s) := by
      intro w hw
      have h := mem_ball.mp hw
      exact mem_ball.mpr (by linarith [dist_triangle w z z'])
    calc
      _ ≤ ∫⁻ w in ball z r, ‖cauchyKernel (z - w)‖ₑ + ‖cauchyKernel (z' - w)‖ₑ ∂μ :=
        lintegral_mono (fun w => enorm_sub_le ..)
      _ ≤ ENNReal.ofReal (Real.pi⁻¹ * N * (5 * s) ^ α) +
          ENNReal.ofReal (Real.pi⁻¹ * N * (5 * s) ^ α) := by
        rw [lintegral_add_left (hmk z)]
        exact add_le_add (hNear z (ball_subset_ball (by linarith))) (hNear z' hz')
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) hs.le]
        apply ENNReal.ofReal_le_ofReal
        have h := pow_le_modulus (α := α) hs.le
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi⁻¹ * N * 5 ^ α by positivity)
        linarith
  have hfar : (∫⁻ w in (ball z r)ᶜ, g w ∂μ) ≤ ENNReal.ofReal
      (2 / Real.pi * (4 * A * D + R ^ (-2 : ℝ) * M) * modulus α s) := by
    calc
      _ ≤ ∫⁻ w in (ball z r)ᶜ, ENNReal.ofReal (2 / Real.pi * s) * radialWeight z 2 w ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_ball.compl :
          MeasurableSet (ball z r)ᶜ)] with w hw
        dsimp only [g, radialWeight]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (kernel_difference_bound hs
          (hr₂.le.trans (not_lt.mp (fun h => hw (mem_ball.mpr h)))))
      _ ≤ ENNReal.ofReal (2 / Real.pi * s * (4 * A * (R ^ (α - 1) *
          ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (α - 1)) ^ j) + R ^ (-2 : ℝ) * M)) := by
        rw [lintegral_const_mul _ (measurable_radialWeight z 2),
          ENNReal.ofReal_mul (show 0 ≤ 2 / Real.pi * s by positivity)]
        exact mul_le_mul_right (far_integral_bound hR hA hM₀ hM (hmass z) n) _
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hh := hSum n s hs (by linarith)
        have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * A by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hsMod (show 0 ≤ R ^ (-2 : ℝ) * M by positivity)
        simp only [mul_assoc (2 / Real.pi)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [h₁, h₂]
  change (∫⁻ w, g w ∂μ) ≤ _
  rw [← lintegral_add_compl g (measurableSet_ball (x := z) (ε := r))]
  refine (add_le_add hnear hfar).trans_eq ?_
  have hmod : 0 ≤ modulus α s := (Real.rpow_nonneg hs.le α).trans (pow_le_modulus hs.le)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Small-disk mass growth gives a uniform modulus for the Cauchy potential. -/
theorem cauchyPotential_mass_modulus : cauchyPotential_mass_modulus_type := by
  intro ι u K α _ hα hα₁ hu _ htotal hlocal
  obtain ⟨M, hM₀, hM⟩ := htotal
  obtain ⟨A, R₀, hA, hR₀, hmass⟩ := hlocal
  let R := min R₀ 1
  have hR : 0 < R := lt_min hR₀ one_pos
  have hR₁ : R ≤ 1 := min_le_right _ _
  -- Use the mass of the datum as a measure so the annular estimates apply directly.
  let μ := fun i => planeArea.withDensity (fun w => ‖u i w‖ₑ)
  have hm (i) : μ i univ ≤ ENNReal.ofReal M := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hM i
  have hmass' i z r (hr : 0 < r) (hrR : r ≤ R) :
      μ i (ball z r) ≤ ENNReal.ofReal (A * r ^ (1 + α)) := by
    dsimp only [μ]
    rw [withDensity_apply _ measurableSet_ball]
    exact hmass i z r hr (hrR.trans (min_le_left _ _))
  have hkernel (z : ℂ) : Measurable (fun w : ℂ => cauchyKernel (z - w)) :=
    measurable_cauchyKernel.comp (measurable_const.sub measurable_id)
  let B := Real.pi⁻¹ * (2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹ * R ^ α + R⁻¹ * M)
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hweighted (i) {k : ℂ → ℂ} (hk : Measurable k) :
      (∫⁻ w, ‖u i w * k w‖ₑ ∂planeArea) = ∫⁻ w, ‖k w‖ₑ ∂μ i := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hu i).aestronglyMeasurable.enorm
      hk.enorm.aemeasurable]
    congr with w
    exact enorm_mul _ _
  have hpoint (i) (z : ℂ) :
      (∫⁻ w, ‖u i w * cauchyKernel (z - w)‖ₑ ∂planeArea) ≤ ENNReal.ofReal B := by
    rw [hweighted i (hkernel z)]
    exact kernel_integral_bound hA hR hα hM₀ (hm i) (hmass' i) z
  have hint (i) (z : ℂ) : Integrable (fun w => u i w * cauchyKernel (z - w)) planeArea := by
    refine ⟨(hu i).aestronglyMeasurable.mul (hkernel z).aestronglyMeasurable, ?_⟩
    exact hasFiniteIntegral_iff_enorm.mpr ((hpoint i z).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨D, hD, hsum⟩ := dyadic_sum_modulus hR hR₁ hα₁
  let C := 2 * Real.pi⁻¹ * (2 * A * (1 - (1 / 2 : ℝ) ^ α)⁻¹) * 5 ^ α +
    2 / Real.pi * (4 * A * D + R ^ (-2 : ℝ) * M)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨hint, B, C, R / 8, hB, hC, by positivity, ?_, ?_⟩
  · intro i z
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans (hpoint i z)
  · intro i z z' hs hsR
    change ‖cauchyPotential (u i) z - cauchyPotential (u i) z'‖ ≤ C * modulus α (dist z z')
    have hnonneg := (Real.rpow_nonneg dist_nonneg α).trans (pow_le_modulus (α := α) hs.le)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hnonneg)).mp
    rw [ofReal_norm]
    change ‖(∫ w, u i w * cauchyKernel (z - w) ∂planeArea) -
      (∫ w, u i w * cauchyKernel (z' - w) ∂planeArea)‖ₑ ≤ _
    rw [← integral_sub (hint i z) (hint i z')]
    simp_rw [← mul_sub]
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [hweighted i (k := fun w => cauchyKernel (z - w) - cauchyKernel (z' - w))
      ((hkernel z).sub (hkernel z'))]
    exact kernel_difference_integral_bound hA hR hR₁ hα hα₁ hM₀ (hm i) (hmass' i)
      hD hsum z z' hs hsR

private theorem total_mass_of_compact_support {ι : Type*} {u : ι → ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hzero : ∀ i, ∀ᵐ w ∂planeArea, w ∉ K → u i w = 0)
    {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    (hball : ∀ i z, (∫⁻ w in ball z R, ‖u i w‖ₑ ∂planeArea) ≤ ENNReal.ofReal H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, (∫⁻ w, ‖u i w‖ₑ ∂planeArea) ≤ ENNReal.ofReal M := by
  classical
  obtain ⟨S, _, hS, hcover⟩ := hK.finite_cover_balls hR
  let t := hS.toFinset
  have hcover' : K ⊆ ⋃ z ∈ t, ball z R := by simpa [t] using hcover
  refine ⟨∑ _ ∈ t, H, Finset.sum_nonneg (fun _ _ => hH), ?_⟩
  intro i
  let μ := planeArea.withDensity (fun w => ‖u i w‖ₑ)
  have hz : μ Kᶜ = 0 := by
    dsimp only [μ]
    rw [withDensity_apply _ hK.measurableSet.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet.compl,
      ae_restrict_of_ae (hzero i)] with w hw hw'
    simp [hw' hw]
  have hμ : μ univ = ∫⁻ w, ‖u i w‖ₑ ∂planeArea := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hμ]
  rw [← measure_add_measure_compl hK.measurableSet, hz, add_zero,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hH)]
  apply (measure_mono hcover').trans
  apply (measure_biUnion_finset_le t (fun z => ball z R)).trans
  exact Finset.sum_le_sum (fun z _ => by
    dsimp only [μ]
    rw [withDensity_apply _ measurableSet_ball]
    exact hball i z)

private theorem volume_ball_half (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (planeArea (ball z r)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (r * Real.pi ^ (1 / 2 : ℝ)) := by
  change (volume (ball z r)) ^ (1 / 2 : ℝ) = _
  rw [Complex.volume_ball, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    NNReal.coe_real_pi, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_natCast_mul hr]
  norm_num

/-- Cauchy–Schwarz converts the diskwise square-integral bound to mass growth. -/
theorem cauchyPotential_l2_modulus : cauchyPotential_l2_modulus_type := by
  intro ι b f K α hK hα hα₁ hb hf hz hbdd hlocal
  obtain ⟨L, hL, hbd⟩ := hbdd
  obtain ⟨A, R, hA, hR, hloc⟩ := hlocal
  let u := fun i w => b i w * f i w
  have hu (i) : MemLp (u i) 2 planeArea :=
    (memLp_top_of_bound (hb i) L (hbd i)).mul (hf i)
  let B := L * A * Real.pi ^ (1 / 2 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmass i z r (hr : 0 < r) (hrR : r ≤ R) :
      (∫⁻ w in ball z r, ‖u i w‖ₑ ∂planeArea) ≤ ENNReal.ofReal (B * r ^ (1 + α)) := by
    let ν := planeArea.restrict (ball z r)
    have hprod : eLpNorm (u i) 1 ν ≤ eLpNorm (fun w => L • f i w) 1 ν := by
      apply eLpNorm_mono_ae (hu i).aestronglyMeasurable.restrict
      filter_upwards [ae_restrict_of_ae (s := ball z r) (hbd i)] with w hw
      dsimp only [u]
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
      gcongr
    have hCS : eLpNorm (f i) 1 ν ≤ eLpNorm (f i) 2 ν * ν univ ^ (1 / 2 : ℝ) := by
      have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := ν) (f := f i) (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (show (0 : ℝ≥0∞) < 1 by norm_num)
      norm_num at hh ⊢
      exact hh
    change (∫⁻ w, ‖u i w‖ₑ ∂ν) ≤ _
    rw [← eLpNorm_one_eq_lintegral_enorm (hu i).aestronglyMeasurable.restrict]
    apply hprod.trans
    rw [show (fun w => L • f i w) = L • f i by rfl, eLpNorm_const_smul, ← ofReal_norm,
      Real.norm_eq_abs, abs_of_nonneg hL]
    refine (mul_le_mul_right hCS _).trans ?_
    rw [show ν univ = planeArea (ball z r) from Measure.restrict_apply_univ (ball z r), volume_ball_half z hr.le]
    refine (mul_le_mul_right (mul_le_mul_left (hloc i z r hr hrR) _) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL, Real.rpow_add hr,
      Real.rpow_one]
    congr 1
    dsimp [B]
    ring
  exact cauchyPotential_mass_modulus u K α hK hα hα₁ hu hz
    (total_mass_of_compact_support hK hz hR (by positivity) (fun i z => hmass i z R hR le_rfl))
    ⟨B, R, hB, hR, hmass⟩

/-- The area of disks gives the logarithmic endpoint for bounded data. -/
theorem cauchyPotential_bounded_modulus : cauchyPotential_bounded_modulus_type := by
  intro ι u K hK hu hz hbound
  obtain ⟨L, hL, hbd⟩ := hbound
  have hi (i) : MemLp (u i) 2 planeArea := by
    have : IsFiniteMeasure (planeArea.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have h : MemLp (u i) 2 (planeArea.restrict K) :=
      MemLp.of_bound (hu i).restrict L (ae_restrict_of_ae (hbd i))
    have h' := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr h
    refine MemLp.ae_eq ?_ h'
    filter_upwards [hz i] with w hw
    by_cases h : w ∈ K <;> simp [*]
  have hmass (i) (z : ℂ) (r : ℝ) (hr : 0 < r) :
      (∫⁻ w in ball z r, ‖u i w‖ₑ ∂planeArea) ≤ ENNReal.ofReal (L * Real.pi * r ^ (1 + (1 : ℝ))) := by
    calc
      _ ≤ ∫⁻ _ : ℂ in ball z r, ENNReal.ofReal L ∂planeArea := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae (s := ball z r) (hbd i)] with w hw
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hw
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        change ENNReal.ofReal L * volume (ball z r) = _
        rw [Complex.volume_ball, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL]
        congr 1
        norm_num [Real.rpow_two]
        ring
  exact cauchyPotential_mass_modulus u K 1 hK one_pos le_rfl hi hz
    (total_mass_of_compact_support hK hz one_pos (by positivity) (fun i z => hmass i z 1 one_pos))
    ⟨L * Real.pi, 1, by positivity, one_pos, fun i z r hr _ => hmass i z r hr⟩

end YeChenExp
