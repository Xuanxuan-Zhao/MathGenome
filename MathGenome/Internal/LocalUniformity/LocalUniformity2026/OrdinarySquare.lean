import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrdinarySquare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace LocalUniformity.OrdinarySquare

open OrdinarySquareSpec
open GinvSpec (angularFourier)

noncomputable section

open private phase norm_phase phase_mul_conj integrable_phase_mul
  card_on_interval log_gap_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare

/-- Before estimating row sizes, the majorant gives an entrywise bound with
a sharp cutoff on the frequency difference. -/
private theorem centeredKernel (W : SchwartzMap ℝ ℝ) (hw : ∀ t, 0 ≤ W t)
    (hm : ∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ W t)
    (hs : tsupport (angularFourier fun t => (W t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    (s : Finset ℕ) (x : ℕ → ℝ) (c : ArithmeticSequence) :
    (∫ t in Icc (-1 : ℝ) 1, ‖∑ i ∈ s, c i * phase t (x i)‖ ^ 2)
      ≤ (∫ t : ℝ, W t) *
        ∑ i ∈ s, ∑ j ∈ s, if |x i - x j| ≤ 1 then ‖c i‖ * ‖c j‖ else 0 := by
  let Z (t : ℝ) := ∑ i ∈ s, c i * phase t (x i)
  let f (t : ℝ) : ℂ := W t
  let F := angularFourier f
  let K (i j : ℕ) (t : ℝ) := c i * conj (c j) * (f t * phase t (x i - x j))
  have hK (i j : ℕ) : Integrable (K i j) :=
    (integrable_phase_mul W.integrable.ofReal _).const_mul _
  have expand (t : ℝ) :
      (↑(W t * ‖Z t‖ ^ 2) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, K i j t := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [Z, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, K, f, ← phase_mul_conj]
    ring
  have hreal : Integrable (fun t => W t * ‖Z t‖ ^ 2) := by
    have hcomplex : Integrable (fun t => (↑(W t * ‖Z t‖ ^ 2) : ℂ)) := by
      simp_rw [expand]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hK i j
    exact hcomplex.re
  have transform (z : ℝ) : (∫ t : ℝ, f t * phase t z) = F z := by
    simp only [F, angularFourier, phase, Complex.ofReal_mul]
  have kernel_le (z : ℝ) : ‖F z‖ ≤ ∫ t : ℝ, W t := by
    rw [← transform]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_phase, mul_one, f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw _)]
  have integrate (i j : ℕ) : (∫ t : ℝ, K i j t) = c i * conj (c j) * F (x i - x j) := by
    simp only [K, integral_const_mul, transform]
  have local_le (i j : ℕ) :
      ‖∫ t : ℝ, K i j t‖ ≤ (∫ t : ℝ, W t) *
        (if |x i - x j| ≤ 1 then ‖c i‖ * ‖c j‖ else 0) := by
    rw [integrate]
    split_ifs with h
    · rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm (∫ t : ℝ, W t)]
      exact mul_le_mul_of_nonneg_left (kernel_le _) (by positivity)
    · have hzero : F (x i - x j) = 0 := by
        by_contra hn
        exact h (abs_le.mpr (hs (subset_closure hn)))
      simp [hzero]
  have hZ : Continuous fun t => ‖Z t‖ ^ 2 := by
    dsimp [Z, phase]
    fun_prop
  have hnonneg (t : ℝ) : 0 ≤ W t * ‖Z t‖ ^ 2 := mul_nonneg (hw t) (sq_nonneg _)
  calc
    _ ≤ ∫ t in Icc (-1 : ℝ) 1, W t * ‖Z t‖ ^ 2 := by
      apply setIntegral_mono_on (hZ.continuousOn.integrableOn_compact isCompact_Icc)
        hreal.integrableOn measurableSet_Icc
      intro t ht
      simpa using mul_le_mul_of_nonneg_right (hm t ht) (sq_nonneg ‖Z t‖)
    _ ≤ ∫ t : ℝ, W t * ‖Z t‖ ^ 2 :=
      setIntegral_le_integral hreal (Filter.Eventually.of_forall hnonneg)
    _ = ‖∑ i ∈ s, ∑ j ∈ s, ∫ t : ℝ, K i j t‖ := by
      have equality : (↑(∫ t : ℝ, W t * ‖Z t‖ ^ 2) : ℂ) =
          ∑ i ∈ s, ∑ j ∈ s, ∫ t : ℝ, K i j t := by
        rw [← integral_complex_ofReal]
        simp_rw [expand]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hK i j)]
        simp only [integral_finsetSum _ (fun j _ => hK _ j)]
      rw [← equality, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hnonneg)]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖∫ t : ℝ, K i j t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => local_le i j

private theorem weightedRows (s : Finset ℕ) (x : ℕ → ℝ) (a : ArithmeticSequence)
    (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, ∑ j ∈ s, if |x i - x j| ≤ 1 then (‖a i‖ * w i) * (‖a j‖ * w j) else 0)
      ≤ ∑ i ∈ s, ‖a i‖ ^ 2 * w i * ∑ j ∈ s.filter (fun j => |x i - x j| ≤ 1), w j := by
  let E (i j : ℕ) : ℝ := if |x i - x j| ≤ 1 then (‖a i‖ ^ 2 * w i) * w j else 0
  have pair (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
      (if |x i - x j| ≤ 1 then (‖a i‖ * w i) * (‖a j‖ * w j) else 0)
        ≤ (E i j + E j i) / 2 := by
    simp only [E, abs_sub_comm (x j) (x i)]
    split_ifs
    · have h := mul_nonneg (sq_nonneg (‖a i‖ - ‖a j‖)) (mul_nonneg (hw i hi) (hw j hj))
      linarith only [h]
    · norm_num
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (E i j + E j i) / 2 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pair i j hi hj
    _ = ∑ i ∈ s, ∑ j ∈ s, E i j := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => E j i)]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [E, ← Finset.sum_filter, Finset.mul_sum]

/-- The bandlimited estimate works for every positive radius, with the
stronger cutoff of one in the rescaled frequency variable. -/
private theorem rescaledWeighted :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : Finset ℕ) (a : ArithmeticSequence) (w : ℕ → ℝ) (u T : ℝ),
        (∀ n ∈ s, 0 ≤ w n) → 0 < T →
        (∫ t in Icc (u - T) (u + T),
          ‖∑ n ∈ s, a n * (w n : ℂ) * archimedeanTwist (-t) n‖ ^ 2)
        ≤ C * T * ∑ m ∈ s, ‖a m‖ ^ 2 * w m *
          ∑ n ∈ s.filter (fun n : ℕ => |T * Real.log (m : ℝ) - T * Real.log (n : ℝ)| ≤ 1), w n := by
  obtain ⟨W, hw, hm, hs⟩ := PositionalSquare.bandlimitedMajorant (-1) 1
  let mass : ℝ := ∫ t : ℝ, W t
  have hmass : 0 ≤ mass := integral_nonneg hw
  refine ⟨1 + mass, by linarith, ?_⟩
  intro s a w u T hw₀ hT
  let x (n : ℕ) := -(T * Real.log (n : ℝ))
  let c (n : ℕ) := a n * (w n : ℂ) * archimedeanTwist (-u) n
  let g (t : ℝ) := ‖∑ n ∈ s, a n * (w n : ℂ) * archimedeanTwist (-t) n‖ ^ 2
  have hsum (t : ℝ) : (∑ n ∈ s, c n * phase t (x n)) =
      ∑ n ∈ s, a n * (w n : ℂ) * archimedeanTwist (-(T * t + u)) n := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [c, x, phase, archimedeanTwist, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hchange :
      (∫ t in Icc (u - T) (u + T), g t)
        = T * ∫ t in Icc (-1 : ℝ) 1, ‖∑ n ∈ s, c n * phase t (x n)‖ ^ 2 := by
    simp_rw [hsum]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : u - T ≤ u + T),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change _ = T * ∫ t in (-1 : ℝ)..1, g (T * t + u)
    rw [intervalIntegral.integral_comp_mul_add g hT.ne' u]
    simp only [smul_eq_mul, mul_neg, mul_one]
    rw [show -T + u = u - T by ring, add_comm T u, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  have hnorm (n : ℕ) (hn : n ∈ s) : ‖c n‖ = ‖a n‖ * w n := by
    have ht : ‖archimedeanTwist (-u) n‖ = 1 := by
      rw [archimedeanTwist, mul_right_comm, ← Complex.ofReal_mul]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw₀ n hn), ht]
  have hcoeff :
      (∑ i ∈ s, ∑ j ∈ s, if |x i - x j| ≤ 1 then ‖c i‖ * ‖c j‖ else 0)
        = ∑ i ∈ s, ∑ j ∈ s, if |x i - x j| ≤ 1 then (‖a i‖ * w i) * (‖a j‖ * w j) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hnorm i hi, hnorm j hj]
  have hfreq (i j : ℕ) :
      |x i - x j| = |T * Real.log (i : ℝ) - T * Real.log (j : ℝ)| := by
    rw [show x i - x j = -(T * Real.log (i : ℝ) - T * Real.log (j : ℝ)) by dsimp [x]; ring,
      abs_neg]
  let R := ∑ m ∈ s, ‖a m‖ ^ 2 * w m * ∑ n ∈ s.filter (fun n => |x m - x n| ≤ 1), w n
  have hR : 0 ≤ R := by
    exact Finset.sum_nonneg fun m hm' => mul_nonneg (mul_nonneg (sq_nonneg _) (hw₀ m hm'))
      (Finset.sum_nonneg fun n hn => hw₀ n (Finset.mem_filter.mp hn).1)
  change (∫ t in Icc (u - T) (u + T), g t) ≤ _
  rw [hchange]
  calc
    _ ≤ T * (mass * R) := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      refine (centeredKernel W hw hm hs s x c).trans ?_
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left (weightedRows s x a w hw₀) hmass
    _ ≤ (1 + mass) * T * R := by
      rw [show T * (mass * R) = mass * T * R by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : mass ≤ 1 + mass) hT.le) hR
    _ = _ := by simp only [R, hfreq]

/-- The weighted mean square with logarithmic rows of radius (2/T). -/
theorem weightedMeanSquare : weightedRowStatement := by
  obtain ⟨C, hC, hbound⟩ := rescaledWeighted
  refine ⟨C, hC, ?_⟩
  intro s a w u T hs hw hT
  have hT₀ : 0 < T := by linarith
  refine (hbound s a w u T hw hT₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hT₀.le)
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (hw m hm))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hgap⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨hn, ?_⟩
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (hs m hm).ne'
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (hs n hn).ne'
    rw [Real.log_div hn₀ hm₀, abs_sub_comm, le_div_iff₀ hT₀]
    rw [← mul_sub, abs_mul, abs_of_pos hT₀, mul_comm T] at hgap
    exact hgap.trans (by norm_num)
  · intro n hn _
    exact hw n (Finset.mem_filter.mp hn).1

private theorem one_per_unit (s : Finset ℕ) (y : ℝ) :
    (s.filter (fun n : ℕ => (n : ℝ) ∈ Ico y (y + 1))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro m hm n hn
  obtain ⟨_, hm'⟩ := Finset.mem_filter.mp hm
  obtain ⟨_, hn'⟩ := Finset.mem_filter.mp hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hm'.1, hn'.2]
  · have hh : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hn'.1, hm'.2]

/-- The translated mean square of the sum over positive integers at most (M). -/
theorem ordinaryMeanSquare : meanSquareStatement := by
  obtain ⟨C, hC, hbound⟩ := rescaledWeighted
  refine ⟨2 * C, by positivity, ?_⟩
  intro a u T M hT hM
  let s := initialSegment ⌊M⌋₊
  let r := M / T
  let width := ⌈2 * r⌉₊ + 1
  have hr : 0 ≤ 2 * r := by dsimp [r]; positivity
  have hwidth : 2 * r < (width : ℝ) := by
    dsimp [width]
    push_cast
    linarith [Nat.le_ceil (2 * r)]
  have hwidth' : (width : ℝ) ≤ 2 * r + 2 := by
    dsimp [width]
    push_cast
    linarith [Nat.ceil_lt_add_one hr]
  have hmem (m : ℕ) (hm : m ∈ s) : 0 < (m : ℝ) ∧ (m : ℝ) ≤ M := by
    have hm' := Finset.mem_Icc.mp hm
    exact ⟨by exact_mod_cast hm'.1, (by exact_mod_cast hm'.2 : (m : ℝ) ≤ (⌊M⌋₊ : ℝ)).trans
      (Nat.floor_le hM.le)⟩
  have hcount (m : ℕ) (hm : m ∈ s) :
      ((s.filter fun n : ℕ => |T * Real.log (m : ℝ) - T * Real.log (n : ℝ)| ≤ 1).card : ℝ)
        ≤ 2 * r + 2 := by
    have hsubset : (s.filter fun n : ℕ => |T * Real.log (m : ℝ) - T * Real.log (n : ℝ)| ≤ 1)
        ⊆ s.filter (fun n : ℕ => (n : ℝ) ∈ Ico ((m : ℝ) - r) ((m : ℝ) - r + width)) := by
      intro n hn
      obtain ⟨hn, hg⟩ := Finset.mem_filter.mp hn
      have hgap := log_gap_bound (hmem m hm).1 (hmem n hn).1
        ⟨(hmem m hm).2, (hmem n hn).2⟩ hT hg
      refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      have hh := abs_le.mp hgap
      change (m : ℝ) - r ≤ (n : ℝ) ∧ (n : ℝ) < (m : ℝ) - r + width
      change -r ≤ (m : ℝ) - n ∧ (m : ℝ) - n ≤ r at hh
      constructor <;> linarith
    have hc := (Finset.card_le_card hsubset).trans
      (card_on_interval s (fun n => (n : ℝ)) 1 (one_per_unit s) ((m : ℝ) - r) width)
    have hc' : (s.filter fun n : ℕ =>
        |T * Real.log (m : ℝ) - T * Real.log (n : ℝ)| ≤ 1).card ≤ width := by
      simpa only [mul_one] using hc
    have hcast : ((s.filter fun n : ℕ =>
        |T * Real.log (m : ℝ) - T * Real.log (n : ℝ)| ≤ 1).card : ℝ) ≤ width := by
      exact_mod_cast hc'
    exact hcast.trans hwidth'
  have hb := hbound s a (fun _ => 1) u T (fun _ _ => zero_le_one) hT
  simp only [Complex.ofReal_one, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  refine hb.trans ?_
  calc
    _ ≤ C * T * ∑ m ∈ s, ‖a m‖ ^ 2 * (2 * r + 2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hT.le)
      exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hcount m hm) (sq_nonneg _)
    _ = 2 * C * (T + M) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
      rw [← Finset.sum_mul, mul_comm (∑ m ∈ s, ‖a m‖ ^ 2), ← mul_assoc]
      congr 1
      dsimp [r]
      calc
        C * T * (2 * (M / T) + 2) = 2 * C * (T * (M / T) + T) := by ring
        _ = _ := by rw [mul_div_cancel₀ M hT.ne', add_comm M T]

end
end LocalUniformity.OrdinarySquare
