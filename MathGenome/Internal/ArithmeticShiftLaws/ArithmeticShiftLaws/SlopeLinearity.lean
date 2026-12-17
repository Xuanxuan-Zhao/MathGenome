import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SlopeLinearity
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DifferenceCover
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencySeparation
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ArithmeticShiftLaws.SlopeLinearity

open BalancedColour.Specs MeasureTheory Set
open scoped ENNReal BigOperators

private noncomputable def chord (x : ℝ) : ℝ := ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖

private theorem chord_nonneg (x : ℝ) : 0 ≤ chord x := norm_nonneg _

private theorem chord_sq (x : ℝ) : chord x ^ 2 = 2 * (1 - Real.cos x) := by
  unfold chord
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one]
  simp only [map_one, mul_one, Complex.exp_ofReal_mul_I_re,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

private theorem chord_add (x y : ℝ) : chord (x + y) ≤ chord x + chord y := by
  unfold chord
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  calc
    _ = ‖Complex.exp ((x : ℂ) * Complex.I) *
        (Complex.exp ((y : ℂ) * Complex.I) - 1) +
        (Complex.exp ((x : ℂ) * Complex.I) - 1)‖ := by congr 1; ring
    _ ≤ _ := by
      simpa [norm_mul, Complex.norm_exp_ofReal_mul_I, add_comm] using
        norm_add_le (Complex.exp ((x : ℂ) * Complex.I) *
          (Complex.exp ((y : ℂ) * Complex.I) - 1)) (Complex.exp ((x : ℂ) * Complex.I) - 1)

private theorem chord_le_abs (x : ℝ) : chord x ≤ |x| := by
  simpa [chord, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))

private theorem distance_sq {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (t v : ℝ) :
    colourDistance colour i y t v ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : P => colour p = i),
        chord (t * y p - v * Real.log (p.val : ℝ)) ^ 2 / (p.val : ℝ) := by
  unfold colourDistance chord
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]

private theorem distance_signed {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (t v : ℝ) :
    colourDistance colour i y (-t) (-v) = colourDistance colour i y t v := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  change colourDistance colour i y (-t) (-v) ^ 2 = colourDistance colour i y t v ^ 2
  rw [distance_sq, distance_sq]
  apply Finset.sum_congr rfl
  intro p _
  rw [show -t * y p - -v * Real.log (p.val : ℝ) = -(t * y p - v * Real.log (p.val : ℝ)) by ring]
  rw [chord_sq, chord_sq, Real.cos_neg]

private theorem distance_add {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (t v s w : ℝ) :
    colourDistance colour i y (t + s) (v + w) ≤
      colourDistance colour i y t v + colourDistance colour i y s w := by
  classical
  let S := Finset.univ.filter (fun p : P => colour p = i)
  let f (t v : ℝ) (p : S) : ℝ :=
    chord (t * y p.val - v * Real.log (p.val.val : ℝ)) / Real.sqrt (p.val.val : ℝ)
  let q (t v : ℝ) : PiLp 2 (fun _ : S => ℝ) := WithLp.toLp 2 (f t v)
  have hrepr (t v : ℝ) : colourDistance colour i y t v = ‖q t v‖ := by
    rw [colourDistance, PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ p ∈ S, chord (t * y p - v * Real.log (p.val : ℝ)) ^ 2 /
      (p.val : ℝ)) = Real.sqrt (∑ p : S, ‖f t v p‖ ^ 2)
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, f, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
  rw [hrepr, hrepr, hrepr]
  refine le_trans ?_ (norm_add_le (q t v) (q s w))
  simp only [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  change ‖f (t + s) (v + w) p‖ ^ 2 ≤ ‖f t v p + f s w p‖ ^ 2
  have hf (t v : ℝ) : 0 ≤ f t v p := div_nonneg (chord_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (hf _ _), Real.norm_of_nonneg (add_nonneg (hf _ _) (hf _ _))]
  apply pow_le_pow_left₀ (hf _ _) _ 2
  dsimp [f]
  rw [← add_div, show (t + s) * y p.val - (v + w) * Real.log (p.val.val : ℝ) =
      (t * y p.val - v * Real.log (p.val.val : ℝ)) +
      (s * y p.val - w * Real.log (p.val.val : ℝ)) by ring]
  exact div_le_div_of_nonneg_right (chord_add _ _) (Real.sqrt_nonneg _)

/-- Bounded approximate additivity on an interval implies uniform proximity to the
line through the value at one, by doubling modulo one. -/
private theorem approx_line {f : ℝ → ℝ} {L e : ℝ} (he : 0 ≤ e)
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, |f t| ≤ L)
    (ha : ∀ t s : ℝ, t ∈ Icc (-1 : ℝ) 1 → s ∈ Icc (-1 : ℝ) 1 →
      t + s ∈ Icc (-1 : ℝ) 1 → |f (t + s) - f t - f s| ≤ e) :
    ∀ t ∈ Icc (-1 : ℝ) 1, |f t - t * f 1| ≤ 3 * e := by
  let g (t : ℝ) := f t - t * f 1
  have hg (t s : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
      (hts : t + s ∈ Icc (-1 : ℝ) 1) : |g (t + s) - g t - g s| ≤ e := by
    convert ha t s ht hs hts using 2
    dsimp [g]
    ring
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hg1 : g 1 = 0 := by simp [g]
  let X := (fun t => |g t|) '' Icc (0 : ℝ) 1
  let M := sSup X
  have hb : BddAbove X := by
    refine ⟨2 * L, ?_⟩
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have hm : |t * f 1| ≤ L := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hf 1 h1)
    dsimp [g]
    have h := abs_sub_le (f t) 0 (t * f 1)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [hf t ht]
  have hmax (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |g t| ≤ M :=
    le_csSup hb ⟨t, ht, rfl⟩
  have hM : M ≤ 2 * e := by
    have hm : M ≤ M / 2 + e := by
      apply csSup_le (image_nonempty.mpr ⟨0, by norm_num⟩)
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change |g t| ≤ M / 2 + e
      have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
      rcases le_or_gt t (1 / 2) with ht' | ht'
      · have hu : t + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h := hg t t ht ht ⟨by linarith [hu.1], hu.2⟩
        have hj := abs_sub_le (2 * g t) (g (t + t)) 0
        rw [abs_sub_comm (2 * g t) (g (t + t)), show g (t + t) - 2 * g t = g (t + t) - g t - g t by ring] at hj
        simp only [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
        linarith [hmax _ hu]
      · have hu : t - 1 + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hs : t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h := hg (t - 1) t hs ht ⟨by linarith [hu.1], hu.2⟩
        have hs' := hg (t - 1) 1 hs h1 (by simpa using ht)
        rw [sub_add_cancel, hg1, sub_zero] at hs'
        have hsum := abs_add_le (g (t - 1 + t) - g (t - 1) - g t) (g (t - 1) - g t)
        rw [show g (t - 1 + t) - g (t - 1) - g t + (g (t - 1) - g t) =
            g (t - 1 + t) - 2 * g t by ring, abs_sub_comm (g (t - 1)) (g t)] at hsum
        have hj := abs_sub_le (2 * g t) (g (t - 1 + t)) 0
        rw [abs_sub_comm (2 * g t) (g (t - 1 + t))] at hj
        simp only [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
        linarith [hmax _ hu]
    linarith
  intro t ht
  rcases le_or_gt 0 t with ht0 | ht0
  · linarith [hmax t ⟨ht0, ht.2⟩]
  · have hu : t + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have h := hg t 1 ht h1 ⟨by linarith [hu.1], hu.2⟩
    rw [hg1, sub_zero] at h
    have hj := abs_sub_le (g t) (g (t + 1)) 0
    rw [abs_sub_comm (g t) (g (t + 1))] at hj
    simp only [sub_zero] at hj
    change |g t| ≤ _
    linarith [hmax _ hu]

private theorem extend_frequencies {P : Finset ℕ} {k : ℕ}
    (colour : P → Fin k) (i : Fin k) (y : P → ℝ)
    {m T C : ℝ} (hm : 0 < m) {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E ⊆ Icc (-1 : ℝ) 1) (hmass : ENNReal.ofReal m ≤ volume E)
    (hfreq : ∀ t ∈ E, ∃ v : ℝ, |v| ≤ T ∧ colourDistance colour i y t v ≤ C) :
    ∀ t ∈ Icc (-1 : ℝ) 1, ∃ v : ℝ, |v| ≤ (8 / m) * (2 * |T|) ∧
      colourDistance colour i y t v ≤ (8 / m) * (2 * |C|) := by
  intro t ht
  have hvol : volume E ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr hm).trans_le hmass)
  obtain ⟨n, a, b, hab, hsum, hn⟩ := ArithmeticShiftLaws.differenceCover E hE hsub hvol t ht
  have hn' : (n : ℝ) ≤ 8 / m := by
    apply (le_div_iff₀ hm).mpr
    have h : ENNReal.ofReal ((n : ℝ) * m) ≤ ENNReal.ofReal 8 := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      simpa using (mul_le_mul_right hmass (n : ℝ≥0∞)).trans hn
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 8)).mp h
  choose u hu hdu using fun j => hfreq (a j) (hab j).1
  choose w hw hdw using fun j => hfreq (b j) (hab j).2
  have hv (j : Fin n) : |u j - w j| ≤ 2 * |T| := by
    linarith [abs_sub (u j) (w j), abs_sub_le (u j) 0 (w j), hu j, hw j, le_abs_self T]
  have hd (j : Fin n) : colourDistance colour i y (a j - b j) (u j - w j) ≤ 2 * |C| := by
    have h := distance_add colour i y (a j) (u j) (-b j) (-w j)
    rw [distance_signed, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    linarith [hdu j, hdw j, le_abs_self C]
  have hbound (S : Finset (Fin n)) :
      colourDistance colour i y (∑ j ∈ S, (a j - b j)) (∑ j ∈ S, (u j - w j)) ≤
        (S.card : ℝ) * (2 * |C|) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [colourDistance]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj,
        Nat.cast_succ]
      exact (distance_add colour i y _ _ _ _).trans (by linarith [hd j])
  refine ⟨∑ j, (u j - w j), ?_, ?_⟩
  · calc
      _ ≤ ∑ j, |u j - w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 2 * |T| := Finset.sum_le_sum (fun j _ => hv j)
      _ = (n : ℝ) * (2 * |T|) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' (by positivity)
  · simpa [hsum] using (hbound Finset.univ).trans
      (show ((Finset.univ : Finset (Fin n)).card : ℝ) * (2 * |C|) ≤ _ from
        by simpa using mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ 2 * |C|))

private theorem integral_chord (z : ℝ) :
    min 1 (|z| ^ 2) / 48 ≤ ∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), chord (t * z) ^ 2 := by
  have hcont : Continuous (fun t : ℝ => chord (t * z) ^ 2) := by
    unfold chord
    fun_prop
  rcases le_or_gt |z| 4 with hz | hz
  · have hpi : Real.pi ^ 2 ≤ 16 := by
      nlinarith [sq_nonneg (Real.pi - 4), Real.pi_lt_four, Real.pi_pos]
    have hcoef : (1 / 4 : ℝ) ≤ 4 / Real.pi ^ 2 :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    have hlower : ∀ t ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ), (z ^ 2 / 4) * t ^ 2 ≤ chord (t * z) ^ 2 := by
      intro t ht
      have ht' : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have htz : |t * z| ≤ Real.pi := by
        rw [abs_mul]
        exact (mul_le_mul ht' hz (abs_nonneg _) (by norm_num)).trans
          (by linarith [Real.two_le_pi])
      have hc := Real.cos_le_one_sub_mul_cos_sq htz
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (t * z))
      rw [chord_sq]
      calc
        _ = (1 / 4 : ℝ) * (t * z) ^ 2 := by ring
        _ ≤ _ := hmul
        _ = 2 * (2 / Real.pi ^ 2 * (t * z) ^ 2) := by ring
        _ ≤ _ := by linarith
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(1/2) : ℝ) ≤ 1/2)
      (show IntervalIntegrable (fun t : ℝ => (z ^ 2 / 4) * t ^ 2) volume (-(1/2)) (1/2) from
        (by fun_prop : Continuous _).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) hlower
    rw [intervalIntegral.integral_const_mul, integral_pow] at hi
    norm_num at hi
    rw [sq_abs]
    linarith [min_le_right (1 : ℝ) (z ^ 2)]
  · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hcos : (∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), Real.cos (t * z)) =
        Real.sin ((1/2 : ℝ) * z) / z - Real.sin ((-(1/2) : ℝ) * z) / z := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.sin (t * z) / z) ?_ ?_
      · intro t _
        have h := (((Real.hasDerivAt_sin (t * z)).comp t ((hasDerivAt_id t).mul_const z)).div_const z)
        convert h using 1
        · simp
        · simp [hz0]
      · exact (by fun_prop : Continuous (fun t : ℝ => Real.cos (t * z))).intervalIntegrable _ _
    have hcos' : (∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), Real.cos (t * z)) ≤ 1 / 2 := by
      rw [hcos]
      calc
        _ ≤ |Real.sin ((1/2 : ℝ) * z) / z - Real.sin ((-(1/2) : ℝ) * z) / z| := le_abs_self _
        _ ≤ |Real.sin ((1/2 : ℝ) * z) / z| + |Real.sin ((-(1/2) : ℝ) * z) / z| := by
          simpa using abs_sub_le (Real.sin ((1/2 : ℝ) * z) / z) 0
            (Real.sin ((-(1/2) : ℝ) * z) / z)
        _ ≤ 1 / |z| + 1 / |z| := by
          rw [abs_div, abs_div]
          exact add_le_add (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
            (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
        _ ≤ _ := by
          rw [← add_div]
          apply (div_le_iff₀ (by linarith : 0 < |z|)).2
          linarith
    simp_rw [chord_sq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => Real.cos (t * z))).intervalIntegrable _ _)]
    norm_num
    linarith [min_le_left (1 : ℝ) (z ^ 2)]

private theorem clipped_le_of_linear_distance {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) {c H : ℝ}
    (h : ∀ t ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ), colourDistance colour i y t (t * c) ≤ H) :
    (∑ p ∈ Finset.univ.filter (fun p : P => colour p = i),
      min 1 (|y p - c * Real.log (p.val : ℝ)| ^ 2) / (p.val : ℝ)) ≤ 48 * H ^ 2 := by
  classical
  let S := Finset.univ.filter (fun p : P => colour p = i)
  let z (p : P) := y p - c * Real.log (p.val : ℝ)
  let f (p : P) (t : ℝ) := chord (t * z p) ^ 2 / (p.val : ℝ)
  have hf (p : P) : Continuous (f p) := by unfold f chord; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ)) : (∑ p ∈ S, f p t) ≤ H ^ 2 := by
    have hl : colourDistance colour i y t (t * c) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (h t ht) 2
    rw [distance_sq] at hl
    refine le_trans ?_ hl
    apply Finset.sum_le_sum
    intro p _
    dsimp [f, z]
    rw [show t * (y p - c * Real.log (p.val : ℝ)) =
        t * y p - t * c * Real.log (p.val : ℝ) by ring]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(1/2) : ℝ) ≤ 1/2)
    ((continuous_finsetSum S (fun p _ => hf p)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_finsetSum (fun p _ => (hf p).intervalIntegrable _ _)] at hi
  norm_num at hi
  have hsum :
      (∑ p ∈ S, (min 1 (|z p| ^ 2) / (p.val : ℝ)) / 48) ≤
        ∑ p ∈ S, ∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), f p t := by
    apply Finset.sum_le_sum
    intro p _
    rw [show (min 1 (|z p| ^ 2) / (p.val : ℝ)) / 48 =
        (min 1 (|z p| ^ 2) / 48) / (p.val : ℝ) by ring]
    rw [show (∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), f p t) =
        (∫ t in (-(1/2) : ℝ)..(1/2 : ℝ), chord (t * z p) ^ 2) / (p.val : ℝ) by
          exact intervalIntegral.integral_div (p.val : ℝ) (fun t => chord (t * z p) ^ 2)]
    exact div_le_div_of_nonneg_right (integral_chord _) (Nat.cast_nonneg _)
  rw [← Finset.sum_div] at hsum
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 48)).mp (hsum.trans hi) |>.trans_eq (mul_comm _ _)

private theorem pool_log_square {N : ℕ} {α W : ℝ} (hN : 3 ≤ N)
    (hα : α ≤ 1) (D : Finset ℕ)
    (hW : 0 ≤ W) (hm : |(∑ p ∈ LocalUniformity.primesUpTo (N : ℝ),
      Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ W) :
    (∑ p : primePool N α D, Real.log (p.val : ℝ) ^ 2 / (p.val : ℝ)) ≤
      (1 + W / Real.log 3) * Real.log (N : ℝ) ^ 2 := by
  classical
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hNr
  have hlog0 : 0 ≤ Real.log (N : ℝ) := hl3.le.trans hlog
  let P := primePool N α D
  have hP : P ⊆ LocalUniformity.primesUpTo (N : ℝ) := by
    intro p hp
    have hx : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hp' : p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ α := by
      have h := hp
      simp only [P, primePool, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        Nat.le_floor_iff hx] at h
      exact ⟨h.2.1, h.1⟩
    have hpN := hp'.2.trans (Real.rpow_le_self_of_one_le (by linarith) hα)
    simp only [LocalUniformity.primesUpTo, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff (Nat.cast_nonneg N)]
    exact ⟨⟨hp'.1.one_le, hpN⟩, hp'.1⟩
  have hweighted :
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) + W := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hP
      (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) (by
        intro p hp _
        have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) (Nat.cast_nonneg _))
    linarith [(abs_le.mp hm).2]
  have hWlog : W ≤ W / Real.log 3 * Real.log (N : ℝ) := by
    calc
      W = W / Real.log 3 * Real.log 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hW hl3.le)
  change (∑ p : P, (fun j : ℕ => Real.log (j : ℝ) ^ 2 / (j : ℝ)) p.val) ≤ _
  rw [← Finset.sum_subtype P (fun _ => Iff.rfl)
    (fun j : ℕ => Real.log (j : ℝ) ^ 2 / (j : ℝ))]
  calc
    _ ≤ ∑ p ∈ P, Real.log (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp (hP hp)).1
      have hpl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.1)
      have hle : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log
        (by exact_mod_cast (show 0 < p by omega))
        ((Nat.le_floor_iff (Nat.cast_nonneg N)).mp hp'.2)
      rw [pow_two, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hle (div_nonneg hpl (Nat.cast_nonneg _))
    _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ) + W) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hweighted hlog0
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hWlog hlog0]

private theorem distance_zero_le {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : P → ℝ) (v : ℝ) {F : ℝ}
    (hF : 0 ≤ F) (h : (∑ p : P, Real.log (p.val : ℝ) ^ 2 / (p.val : ℝ)) ≤ F ^ 2) :
    colourDistance colour i y 0 v ≤ |v| * F := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) hF)).mp
  change colourDistance colour i y 0 v ^ 2 ≤ (|v| * F) ^ 2
  rw [distance_sq, mul_pow, sq_abs]
  calc
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : P => colour p = i),
        v ^ 2 * (Real.log (p.val : ℝ) ^ 2 / (p.val : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [zero_mul, zero_sub]
      have hch := pow_le_pow_left₀ (chord_nonneg _) (chord_le_abs (-(v * Real.log (p.val : ℝ)))) 2
      rw [sq_abs, neg_sq, mul_pow] at hch
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hch (Nat.cast_nonneg _)
    _ ≤ ∑ p : P, v ^ 2 * (Real.log (p.val : ℝ) ^ 2 / (p.val : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem slopeLinearity : Specs.slopeLinearityStatement := by
  intro d k α R m T C hd hk hα hα' hm A K
  let T' := (8 / m) * (2 * |T|)
  let C' := (8 / m) * (2 * |C|)
  have hT' : 0 ≤ T' := by dsimp [T']; positivity
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  obtain ⟨M, hM, n₀, hn₀, hsep⟩ :=
    FrequencySeparation.frequencySeparation d k α R (3 * T') ((3 * C') ^ 2) hd hk hα hα' A K
  obtain ⟨W, hW, hweighted⟩ := PrimeEstimates.weightedMertens
  let J := Real.sqrt (1 + W / Real.log 3)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  let H := C' + 3 * M * J
  let B := 1 + T' + 48 * H ^ 2
  refine ⟨B, by dsimp [B]; positivity, max 3 n₀, by omega, ?_⟩
  intro N hN D hD hR a colour hbal i y E hE hsub hmass hfreq
  have hN3 : 3 ≤ N := (le_max_left ..).trans hN
  have hnN : n₀ ≤ N := (le_max_right ..).trans hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let e := M / Real.log (N : ℝ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hf := extend_frequencies colour i y hm hE hsub hmass hfreq
  classical
  let f (t : ℝ) : ℝ := if ht : t ∈ Icc (-1 : ℝ) 1 then (hf t ht).choose else 0
  have hf' (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |f t| ≤ T' ∧ colourDistance colour i y t (f t) ≤ C' := by
    simpa only [f, dite_eq_left ht] using (hf t ht).choose_spec
  have ha (t s : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
      (hts : t + s ∈ Icc (-1 : ℝ) 1) : |f (t + s) - f t - f s| ≤ e := by
    let v := f (t + s) - f t - f s
    have hv : |v| ≤ 3 * T' := by
      dsimp [v]
      have htri (x z : ℝ) : |x - z| ≤ |x| + |z| := by simpa using abs_sub_le x 0 z
      linarith [htri (f (t + s) - f t) (f s), htri (f (t + s)) (f t),
        (hf' t ht).1, (hf' s hs).1, (hf' (t + s) hts).1]
    have hdist := distance_add colour i y (t + s) (f (t + s)) (-(t + s)) (-(f t + f s))
    rw [add_neg_cancel, distance_signed] at hdist
    have hdist' : colourDistance colour i y 0 v ≤ 3 * C' := by
      dsimp [v]
      rw [sub_sub, sub_eq_add_neg]
      linarith [distance_add colour i y t (f t) s (f s),
        (hf' t ht).2, (hf' s hs).2, (hf' (t + s) hts).2]
    apply hsep N hnN D hD hR a colour hbal i v hv
    rw [FrequencySeparation.zeroTimeDistanceSq colour i (fun _ => 0),
      ← FrequencySeparation.zeroTimeDistanceSq colour i y]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist' 2
  have hline := approx_line he (fun t ht => (hf' t ht).1) ha
  have hlogSq :
      (∑ p : primePool N α D, Real.log (p.val : ℝ) ^ 2 / (p.val : ℝ)) ≤
        (J * Real.log (N : ℝ)) ^ 2 := by
    rw [mul_pow, show J ^ 2 = 1 + W / Real.log 3 from
      Real.sq_sqrt (by positivity [Real.log_pos (show (1 : ℝ) < 3 by norm_num)])]
    exact pool_log_square hN3 (by linarith) D hW (hweighted _ (by exact_mod_cast hN3))
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨f 1, (hf' 1 h1).1.trans (by dsimp [B]; nlinarith [sq_nonneg H]), ?_⟩
  refine (clipped_le_of_linear_distance colour i y (c := f 1) (H := H) ?_).trans
    (by dsimp [B]; linarith)
  intro t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let v := t * f 1 - f t
  have hv : |v| ≤ 3 * e := by
    change |t * f 1 - f t| ≤ _
    rw [abs_sub_comm (t * f 1) (f t)]
    exact hline t ht'
  have hz := distance_zero_le colour i y v (mul_nonneg hJ hlog.le) hlogSq
  have hup : |v| * (J * Real.log (N : ℝ)) ≤ 3 * M * J := by
    refine (mul_le_mul_of_nonneg_right hv (mul_nonneg hJ hlog.le)).trans_eq ?_
    dsimp [e]
    field_simp
  have htri := distance_add colour i y t (f t) 0 v
  rw [add_zero, show f t + v = t * f 1 by dsimp [v]; ring] at htri
  dsimp [H]
  linarith [(hf' t ht').2]

end ArithmeticShiftLaws.SlopeLinearity
