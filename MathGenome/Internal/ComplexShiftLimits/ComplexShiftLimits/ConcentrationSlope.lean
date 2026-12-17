import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BoundedSeparation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConcentrationSlope
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.RealVectorSpace

open MeasureTheory Filter
open scoped Topology Pointwise

namespace ComplexShiftLimits

open ConcentrationSlopeSpec

private theorem norm_phase_sub (x y : ℝ) :
    ‖(Circle.exp (x - y) : ℂ) - 1‖ = ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ := by
  have he : (Circle.exp (x - y) : ℂ) * (Circle.exp y : ℂ) = (Circle.exp x : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
  have h : ((Circle.exp (x - y) : ℂ) - 1) * (Circle.exp y : ℂ) =
      (Circle.exp x : ℂ) - (Circle.exp y : ℂ) := by rw [sub_mul, he, one_mul]
  rw [← h, norm_mul, Circle.norm_coe, mul_one]

private theorem norm_sub_sq_le (x y z : ℂ) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h := dist_triangle x y z
  simp only [dist_eq_norm] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

private theorem cost_difference_le (a : ℕ → ℝ) (s t v w : ℝ) (N : ℕ) :
    phaseFrequencyCost a (s - t) (v - w) N ≤
      2 * phaseFrequencyCost a s v N + 2 * phaseFrequencyCost a t w N := by
  unfold phaseFrequencyCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  change ‖(Circle.exp ((s - t) * a p) : ℂ) -
      (Circle.exp ((v - w) * Real.log (p : ℝ)) : ℂ)‖ ^ 2 / (p : ℝ) ≤ _
  rw [← norm_phase_sub, sub_mul, sub_mul]
  rw [show s * a p - t * a p - (v * Real.log (p : ℝ) - w * Real.log (p : ℝ)) =
      (s * a p - v * Real.log (p : ℝ)) - (t * a p - w * Real.log (p : ℝ)) by ring]
  rw [norm_phase_sub]
  have h := norm_sub_sq_le
    (Circle.exp (s * a p - v * Real.log (p : ℝ)) : ℂ) 1
    (Circle.exp (t * a p - w * Real.log (p : ℝ)) : ℂ)
  rw [norm_sub_rev (1 : ℂ), norm_phase_sub, norm_phase_sub] at h
  simp only [ShiftSpec.twist, ShiftLimits.Phase.twist, ShiftLimits.Phase.ofFun]
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg p)

theorem phaseFrequencyUniqueness : frequencyUniquenessStatement := by
  intro a s v w
  rintro ⟨B, hB⟩ ⟨D, hD⟩
  apply fixedFrequencyUniqueness v w
  refine ⟨2 * B + 2 * D, fun N => ?_⟩
  calc
    ShiftSpec.delta N (ShiftSpec.twist v) (ShiftSpec.twist w) ≤
        2 * phaseFrequencyCost a s v N + 2 * phaseFrequencyCost a s w N := by
      unfold ShiftSpec.delta ShiftLimits.Phase.delta phaseFrequencyCost
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have h := norm_sub_sq_le (ShiftSpec.twist v p : ℂ) (Circle.exp (s * a p) : ℂ)
        (ShiftSpec.twist w p : ℂ)
      rw [norm_sub_rev (ShiftSpec.twist v p : ℂ) (Circle.exp (s * a p) : ℂ)] at h
      simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg p)
    _ ≤ _ := by linarith [hB N, hD N]

private theorem frequency_line (a : ℕ → ℝ) (E : Set ℝ) (C : ℝ)
    (hE : MeasurableSet E) (hpos : 0 < volume E)
    (hcost : ∀ s ∈ E, ∃ v : ℝ, |v| ≤ C ∧ ∀ N : ℕ, phaseFrequencyCost a s v N ≤ C) :
    ∃ c h : ℝ, 0 < h ∧
      (∀ s v : ℝ, (∃ B : ℝ, ∀ N : ℕ, phaseFrequencyCost a s v N ≤ B) ↔ v = c * s) ∧
      ∀ s ∈ Set.Icc 0 h, ∀ N : ℕ, phaseFrequencyCost a s (c * s) N ≤ 4 * C := by
  let F (s v : ℝ) := ∃ B : ℝ, ∀ N : ℕ, phaseFrequencyCost a s v N ≤ B
  have hzero : F 0 0 := ⟨0, fun N => by
    unfold phaseFrequencyCost
    change (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      ‖(Circle.exp (0 * a p) : ℂ) -
        (Circle.exp (0 * Real.log (p : ℝ)) : ℂ)‖ ^ 2 / (p : ℝ)) ≤ 0
    simp⟩
  have hsub : ∀ {s t v w}, F s v → F t w → F (s - t) (v - w) := by
    rintro s t v w ⟨B, hB⟩ ⟨D, hD⟩
    exact ⟨2 * B + 2 * D, fun N => (cost_difference_le a s t v w N).trans
      (by linarith [hB N, hD N])⟩
  have hadd : ∀ {s t v w}, F s v → F t w → F (s + t) (v + w) := by
    intro s t v w hs ht
    simpa only [zero_sub, sub_neg_eq_add] using hsub hs (hsub hzero ht)
  let G : AddSubgroup ℝ :=
    { carrier := {s | ∃ v, F s v}
      zero_mem' := ⟨0, hzero⟩
      add_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v + w, hadd hv hw⟩
      neg_mem' := fun ⟨v, hv⟩ =>
        ⟨-v, by simpa only [zero_sub] using hsub hzero hv⟩ }
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hE hpos)
  have localBound : ∀ s, |s| < r →
      ∃ v : ℝ, |v| ≤ 2 * C ∧ ∀ N : ℕ, phaseFrequencyCost a s v N ≤ 4 * C := by
    intro s hs
    have hm : s ∈ Metric.ball 0 r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.mp (hball hm)
    obtain ⟨v, hv, hv'⟩ := hcost x hx
    obtain ⟨w, hw, hw'⟩ := hcost y hy
    refine ⟨v - w, (abs_sub_le v 0 w).trans ?_, fun N =>
      (cost_difference_le a x y v w N).trans (by linarith [hv' N, hw' N])⟩
    simpa using (show |v - 0| + |0 - w| ≤ 2 * C by
      simp only [sub_zero, zero_sub, abs_neg]; linarith)
  have hG : ∀ s : ℝ, ∃ v, F s v := by
    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt (|s| / r)
    have hn' : 0 < (n : ℝ) := (div_nonneg (abs_nonneg _) hr.le).trans_lt hn
    have hs : |s / (n : ℝ)| < r := by
      rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
      simpa [mul_comm] using (div_lt_iff₀ hr).mp hn
    obtain ⟨v, _, hv⟩ := localBound _ hs
    have hm : s / (n : ℝ) ∈ G := ⟨v, 4 * C, hv⟩
    have hsm := G.nsmul_mem hm n
    have he : n • (s / (n : ℝ)) = s := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
    rw [he] at hsm
    exact hsm
  choose V hV using hG
  have hunique (s v : ℝ) (hv : F s v) : V s = v :=
    phaseFrequencyUniqueness a s (V s) v (hV s) hv
  let L : ℝ →+ ℝ :=
    { toFun := V
      map_zero' := hunique 0 0 hzero
      map_add' := fun s t => hunique _ _ (hadd (hV s) (hV t)) }
  have hL s (hs : |s| < r) : |L s| ≤ 2 * C := by
    obtain ⟨v, hv, hv'⟩ := localBound s hs
    change |V s| ≤ _
    rwa [hunique s v ⟨4 * C, hv'⟩]
  have hcont : Continuous L := by
    apply continuous_of_continuousAt_zero
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * C / ε))
    have hn' : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    refine ⟨r / n, div_pos hr hn', fun s hs => ?_⟩
    simp only [Real.dist_eq, sub_zero, map_zero] at hs ⊢
    have hsmall : |n • s| < r := by
      rw [nsmul_eq_mul, abs_mul, abs_of_pos hn']
      simpa [mul_comm] using (lt_div_iff₀ hn').mp hs
    have hb := hL (n • s) hsmall
    rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_pos hn'] at hb
    have hnε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
    exact lt_of_mul_lt_mul_left (hb.trans_lt hnε) hn'.le
  let c := L 1
  have hlinear (s : ℝ) : V s = c * s := by
    have h := map_real_smul L hcont s (1 : ℝ)
    simpa [smul_eq_mul, mul_comm, c, L] using h
  refine ⟨c, r / 2, by positivity, ?_, ?_⟩
  · intro s v
    constructor
    · intro hv
      rw [← hlinear, hunique s v hv]
    · rintro rfl
      rw [← hlinear]
      exact hV s
  · intro s hs N
    have hs' : |s| < r := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    obtain ⟨v, _, hv⟩ := localBound s hs'
    rw [← hlinear, hunique s v ⟨4 * C, hv⟩]
    exact hv N

private theorem phase_chord_sq (x : ℝ) :
    ‖(Circle.exp x : ℂ) - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (Circle.norm_coe _),
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Integrating on a fixed interval detects the truncated square uniformly
over all real coefficients. -/
private theorem integral_phase_lower (h : ℝ) (hh : 0 < h) :
    ∃ k : ℝ, 0 < k ∧ ∀ y : ℝ,
      k * min 1 (|y| ^ 2) ≤ ∫ s in 0..h, ‖(Circle.exp (s * y) : ℂ) - 1‖ ^ 2 := by
  let A : ℝ := 4 / Real.pi ^ 2
  let k : ℝ := min h (A * (h ^ 3 / 3))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨k, lt_min hh (by positivity), fun y => ?_⟩
  simp_rw [phase_chord_sq]
  have hcos : Continuous (fun s : ℝ => Real.cos (s * y)) := by fun_prop
  by_cases hy : h * |y| ≤ 2
  · have H : (∫ s in (0 : ℝ)..h, (A * y ^ 2) * s ^ 2) ≤
        ∫ s in (0 : ℝ)..h, 2 * (1 - Real.cos (s * y)) := by
      apply intervalIntegral.integral_mono_on hh.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro s hs
      have ht : |s * y| ≤ Real.pi := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans
          (hy.trans Real.two_le_pi)
      have hc := Real.cos_le_one_sub_mul_cos_sq ht
      dsimp [A]
      linarith only [hc, show (4 / Real.pi ^ 2 * y ^ 2) * s ^ 2 =
        2 * (2 / Real.pi ^ 2 * (s * y) ^ 2) by ring]
    have hpow : (∫ s in (0 : ℝ)..h, s ^ 2) = h ^ 3 / 3 := by
      rw [integral_pow]
      norm_num
    rw [intervalIntegral.integral_const_mul, hpow] at H
    calc
      k * min 1 (|y| ^ 2) ≤ A * (h ^ 3 / 3) * min 1 (|y| ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ A * (h ^ 3 / 3) * (|y| ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := by
        rw [sq_abs, show A * (h ^ 3 / 3) * y ^ 2 = (A * y ^ 2) * (h ^ 3 / 3) by ring]
        exact H
  · have habs : 0 < |y| := by
      by_contra! hl
      have : |y| = 0 := le_antisymm hl (abs_nonneg _)
      simp [this] at hy
    have hy0 : y ≠ 0 := abs_ne_zero.mp habs.ne'
    have hc : (∫ s in (0 : ℝ)..h, Real.cos (s * y)) = Real.sin (h * y) / y := by
      rw [intervalIntegral.integral_comp_mul_right Real.cos hy0, integral_cos]
      simp [div_eq_inv_mul]
    have hs : Real.sin (h * y) / y ≤ h / 2 := by
      calc
        Real.sin (h * y) / y ≤ |Real.sin (h * y) / y| := le_abs_self _
        _ ≤ 1 / |y| := by
          rw [abs_div]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ h / 2 := by
          apply (div_le_iff₀ habs).mpr
          linarith [show 2 < h * |y| from lt_of_not_ge hy]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const) (hcos.intervalIntegrable _ _), hc]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    calc
      k * min 1 (|y| ^ 2) ≤ h * min 1 (|y| ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hh.le
      _ ≤ _ := by linarith

private theorem summable_residual (a : ℕ → ℝ) (c h B : ℝ) (hh : 0 < h)
    (hb : ∀ s ∈ Set.Icc 0 h, ∀ N : ℕ, phaseFrequencyCost a s (c * s) N ≤ B) :
    Summable (fun p : {p : ℕ // Nat.Prime p} =>
      min 1 (|a p - c * Real.log (p : ℕ)| ^ 2) / ((p : ℕ) : ℝ)) := by
  classical
  let b (p : ℕ) := a p - c * Real.log (p : ℝ)
  let f (p : ℕ) (s : ℝ) := ‖(Circle.exp (s * b p) : ℂ) - 1‖ ^ 2 / (p : ℝ)
  have hf (p : ℕ) : Continuous (f p) := by
    simp only [f, phase_chord_sq]
    fun_prop
  have hcost (s : ℝ) (N : ℕ) :
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p s) = phaseFrequencyCost a s (c * s) N := by
    unfold phaseFrequencyCost
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖(Circle.exp (s * b p) : ℂ) - 1‖ ^ 2 / (p : ℝ) =
      ‖(Circle.exp (s * a p) : ℂ) - (Circle.exp ((c * s) * Real.log (p : ℝ)) : ℂ)‖ ^ 2 / (p : ℝ)
    rw [show s * b p = s * a p - (c * s) * Real.log (p : ℝ) by dsimp [b]; ring]
    rw [norm_phase_sub]
  obtain ⟨k, hk, hlower⟩ := integral_phase_lower h hh
  refine summable_of_sum_le (c := h * B / k) (fun p => by positivity) fun S => ?_
  let N : ℕ := S.sup Subtype.val
  have hS : S.image Subtype.val ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨q.property.one_lt.le,
      Finset.le_sup hq⟩, q.property⟩
  have hup (s : ℝ) (hs : s ∈ Set.Icc 0 h) : (∑ p ∈ S, f p s) ≤ B := by
    rw [← Finset.sum_image (f := fun p => f p s)
      (g := Subtype.val) (fun _ _ _ _ he => Subtype.ext he)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => by
      dsimp [f]; positivity)).trans ((hcost s N).trans_le (hb s hs N))
  have hi : (∫ s in (0 : ℝ)..h, ∑ p ∈ S, f p s) ≤ h * B := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..h, B :=
        intervalIntegral.integral_mono_on hh.le
          ((continuous_finsetSum (f := fun p : {p : ℕ // Nat.Prime p} => f p) S fun p _ => hf p).intervalIntegrable _ _)
          intervalIntegrable_const hup
      _ = _ := by simp
  rw [intervalIntegral.integral_finsetSum (s := S) (f := fun p => f p)
    (fun p _ => (hf p).intervalIntegrable _ _)] at hi
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun p _ => ?_).trans hi
  have hl := div_le_div_of_nonneg_right (hlower (b p)) (Nat.cast_nonneg (p : ℕ))
  simpa only [f, b, div_eq_mul_inv, intervalIntegral.integral_mul_const, mul_assoc] using hl

theorem concentrationSlope : concentrationSlopeStatement := by
  intro a E C _ hE hpos hc
  obtain ⟨c, h, hh, hc', hb⟩ := frequency_line a E C hE hpos hc
  exact ⟨c, hc', summable_residual a c h (4 * C) hh hb⟩

end ComplexShiftLimits
