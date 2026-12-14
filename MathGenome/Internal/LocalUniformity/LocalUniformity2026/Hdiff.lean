import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Hdiff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open scoped BigOperators
open Finset
open LocalUniformity.ScalarLeadingSpec
open private correlation_neg norm_correlation_le phase_add phase_norm phase_conj phase_int
  phase_sub_one_lower from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

namespace LocalUniformity.Hdiff

open HdiffSpec

private theorem norm_average (J : ShortInterval) (f : IntegerSequence) (hJ : 0 ≤ J.length) :
    ‖J.average f‖ = ‖∑ n ∈ J.integers, f n‖ / J.length := by
  simp [ShortInterval.average, abs_of_nonneg hJ]

private theorem interval_card_le (J : ShortInterval) (hJ : 0 ≤ J.length) :
    (J.integers.card : ℝ) ≤ J.length + 1 := by
  let l := ⌊J.v⌋
  let u := ⌊J.v + J.length⌋
  have hlu : l ≤ u := Int.floor_mono (by linarith)
  have hc : (J.integers.card : ℤ) = u - l := by
    change ((Ioc l u).card : ℤ) = u - l
    rw [Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr hlu)]
  have hc' : (J.integers.card : ℝ) = (u : ℝ) - (l : ℝ) := by exact_mod_cast hc
  rw [hc']
  have hl : J.v < (l : ℝ) + 1 := Int.lt_floor_add_one _
  have hu : (u : ℝ) ≤ J.v + J.length := Int.floor_le _
  linarith

private theorem translate_interval_sum (J : ShortInterval) (hJ : 0 ≤ J.length)
    (f : IntegerSequence) :
    ∑ n ∈ Icc 1 (J.integers.card : ℤ), f (⌊J.v⌋ + n) = ∑ n ∈ J.integers, f n := by
  let l := ⌊J.v⌋
  let u := ⌊J.v + J.length⌋
  have hlu : l ≤ u := Int.floor_mono (by linarith)
  have hc : (J.integers.card : ℤ) = u - l := by
    change ((Ioc l u).card : ℤ) = u - l
    rw [Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr hlu)]
  have hmem (k : ℤ) : l + k ∈ J.integers ↔ k ∈ Icc 1 (J.integers.card : ℤ) := by
    change l + k ∈ Ioc l u ↔ _
    simp only [mem_Ioc, mem_Icc, hc]
    omega
  apply sum_bij (fun k _ => l + k)
  · exact fun k hk => (hmem k).mpr hk
  · intro k hk i hi eq
    omega
  · intro k hk
    exact ⟨k - l, (hmem _).mp (by simpa using hk), by omega⟩
  · intros
    rfl

-- Apply the supported-sequence shift inequality after translating the block.
private theorem shift_bound (J : ShortInterval) (K : ℕ) (f : IntegerSequence) (B : ℝ)
    (hK : 1 ≤ K) (hKM : (K : ℝ) ≤ J.length) (hf : OneBoundedOnIntegers f)
    (hfs : SupportedOn J f) (hB : 0 ≤ B)
    (hc : ∀ h : ℤ, 1 ≤ h → h < (K : ℤ) → ‖J.average (difference h f)‖ ≤ B) :
    ‖J.average f‖ ^ 2 ≤ 6 * ((K : ℝ)⁻¹ + B) := by
  let N := J.integers.card
  let g : IntegerSequence := fun n => f (⌊J.v⌋ + n)
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hM : 0 < J.length := hk.trans_le hKM
  have hN : (N : ℝ) ≤ J.length + 1 := interval_card_le J hM.le
  have hg : OneBoundedOnIntegers g := fun n => hf _
  have hgs : SupportedOnSegment N g := by
    intro n hn
    apply hfs
    change ⌊J.v⌋ + n ∉ Ioc ⌊J.v⌋ ⌊J.v + J.length⌋
    have hlu : ⌊J.v⌋ ≤ ⌊J.v + J.length⌋ := Int.floor_mono (by linarith)
    have hNc : (N : ℤ) = ⌊J.v + J.length⌋ - ⌊J.v⌋ := by
      change ((Ioc ⌊J.v⌋ ⌊J.v + J.length⌋).card : ℤ) = _
      rw [Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr hlu)]
    simp only [mem_Ioc, mem_Icc, hNc] at hn ⊢
    omega
  have hpos (h : ℤ) (hh : 1 ≤ h) (hhK : h < (K : ℤ)) :
      ‖correlation g N h‖ ≤ B * J.length := by
    have he : correlation g N h = ∑ n ∈ J.integers, difference h f n := by
      rw [← translate_interval_sum J hM.le]
      simp only [correlation, g, N, difference, add_assoc]
    rw [he]
    apply (div_le_iff₀ hM).mp
    rw [← norm_average J _ hM.le]
    exact hc h hh hhK
  have hnz (h : ℤ) (hh : h ∈ Ioo (-(K : ℤ)) (K : ℤ)) (hz : h ≠ 0) :
      ‖correlation g N h‖ ≤ B * J.length := by
    simp only [mem_Ioo] at hh
    by_cases hp : 0 < h
    · exact hpos h (by omega) hh.2
    · have hn := hpos (-h) (by omega) (by omega)
      simpa [correlation_neg N g hgs, conjugate, norm_star] using hn
  have hzero : ‖correlation g N 0‖ ≤ (N : ℝ) := by
    simpa using norm_correlation_le N 0 g hgs hg
  let T := Ioo (-(K : ℤ)) (K : ℤ)
  have hzT : (0 : ℤ) ∈ T := by
    simp only [T, mem_Ioo]
    omega
  have hcard : ((T.erase 0).card : ℝ) ≤ 2 * (K : ℝ) := by
    have hh := card_erase_le (a := (0 : ℤ)) (s := T)
    have ht : T.card ≤ 2 * K := by
      dsimp [T]
      rw [Int.card_Ioo]
      omega
    exact_mod_cast hh.trans ht
  let w (h : ℤ) := (K : ℝ) - |(h : ℝ)|
  have hw (h : ℤ) (hh : h ∈ T) : 0 ≤ w h := by
    simp only [T, mem_Ioo] at hh
    have h1 : -(K : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1.le
    have h2 : (h : ℝ) ≤ (K : ℝ) := by exact_mod_cast hh.2.le
    exact sub_nonneg.mpr (abs_le.mpr ⟨h1,h2⟩)
  have hterms : (∑ h ∈ T, ((w h : ℂ) * correlation g N h).re) ≤
      (K : ℝ) * N + (2 * (K : ℝ)) * ((K : ℝ) * (B * J.length)) := by
    rw [← insert_erase hzT, sum_insert (notMem_erase _ _)]
    change ((w 0 : ℂ) * _).re + _ ≤ _
    apply add_le_add
    · simp only [Complex.re_ofReal_mul, w, Int.cast_zero, abs_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hzero) hk.le
    · calc
        _ ≤ ∑ _h ∈ T.erase 0, (K : ℝ) * (B * J.length) := by
          apply sum_le_sum
          intro h hh
          have hm := mem_of_mem_erase hh
          have hn := hnz h hm (ne_of_mem_erase hh)
          rw [Complex.re_ofReal_mul]
          exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hn) (hw h hm)).trans
            (mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (by positivity))
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul]
          gcongr
  have hs := LocalUniformity.ScalarLeading.shiftInequality N K g (by omega) hg hgs
  have hs' : ‖∑ n ∈ Icc 1 (N : ℤ), g n‖ ^ 2 ≤ ((N : ℝ) + K) / (K : ℝ)^2 *
      (∑ h ∈ T, (w h : ℂ) * correlation g N h).re := by
    simpa only [T, w, Complex.ofReal_sub] using hs
  change ‖∑ n ∈ Icc 1 (J.integers.card : ℤ), f (⌊J.v⌋ + n)‖ ^ 2 ≤ _ at hs'
  rw [Complex.re_sum, translate_interval_sum J hM.le f] at hs'
  rw [norm_average J _ hM.le, div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((N : ℝ) + K) / (K : ℝ)^2) *
        ((K : ℝ) * N + (2 * (K : ℝ)) * ((K : ℝ) * (B * J.length))) :=
      hs'.trans (mul_le_mul_of_nonneg_left hterms (by positivity))
    _ = ((N : ℝ) + K) * ((N : ℝ) / K + 2 * B * J.length) := by field_simp
    _ ≤ (3 * J.length) * ((2 * J.length) / K + 2 * B * J.length) := by
      gcongr <;> linarith
    _ = _ := by ring

private theorem norm_average_le_two (J : ShortInterval) (hJ : 1 ≤ J.length)
    (f : IntegerSequence) (hf : OneBoundedOnIntegers f) : ‖J.average f‖ ≤ 2 := by
  have hM : 0 < J.length := by linarith
  rw [norm_average J _ hM.le, div_le_iff₀ hM]
  have hs : ‖∑ n ∈ J.integers, f n‖ ≤ (J.integers.card : ℝ) := by
    simpa using (norm_sum_le_of_le (s := J.integers) (f := f) (n := fun _ => (1 : ℝ))
      (fun n _ => hf n))
  linarith [interval_card_le J hM.le]

theorem iteratedDifferencing : iteratedDifferencingStatement := by
  intro r
  induction r with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro J K f D hK hKM hf hfs hD h
      have hh := h [] rfl (by simp)
      simp [iteratedDifference] at hh
      simpa using hh.trans (le_add_of_nonneg_left (inv_nonneg.mpr (Nat.cast_nonneg K)))
  | succ r ih =>
      obtain ⟨C, hC, ih⟩ := ih
      refine ⟨6 * (1 + C), by positivity, ?_⟩
      intro J K f D hK hKM hf hfs hD hd
      let x : ℝ := (K : ℝ)⁻¹ + D
      let p : ℝ := ((2 : ℝ)^r)⁻¹
      have hx : 0 < x := by
        dsimp [x]
        have : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        positivity
      have hp : 0 < p := by dsimp [p]; positivity
      have hM : 1 ≤ J.length := le_trans (by exact_mod_cast hK) hKM
      have hpow : ((2 : ℝ) ^ (r + 1))⁻¹ = p / 2 := by
        dsimp [p]
        rw [pow_succ, mul_inv]
        ring
      change ‖J.average f‖ ≤ 6 * (1 + C) * x ^ (((2 : ℝ) ^ (r + 1))⁻¹)
      rw [hpow]
      by_cases hxl : x ≤ 1
      · have hxp : x ≤ x ^ p := by
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_ge' hx.le hxl (by dsimp [p]; positivity)
            (by dsimp [p]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
        have hdiff (h : ℤ) (hh : 1 ≤ h) (hhK : h < (K : ℤ)) :
            ‖J.average (difference h f)‖ ≤ C * x ^ p := by
          refine ih J K (difference h f) D hK hKM ?_ ?_ hD ?_
          · intro k
            simp only [difference, norm_mul, conjugate, norm_star]
            exact (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)).trans (by simpa using hf k)
          · intro k hk
            simp [difference, hfs k hk, conjugate]
          · intro hs hsr hhs
            apply hd (h :: hs) (by simp [hsr])
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hm
            · exact ⟨hh, hhK⟩
            · exact hhs k hm
        have hs := shift_bound J K f (C * x ^ p) hK hKM hf hfs
          (by positivity) hdiff
        have hi : (K : ℝ)⁻¹ ≤ x ^ p := (le_add_of_nonneg_right hD).trans hxp
        have hc : 0 ≤ x ^ (p / 2) := by positivity
        have hcp : (x ^ (p / 2)) ^ 2 = x ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          norm_num
        have hC' : 1 ≤ 6 * (1 + C) := by linarith
        have hh : (6 * (1 + C)) * (x ^ (p / 2)) ^ 2 ≤
            (6 * (1 + C) * x ^ (p / 2)) ^ 2 := by
          rw [mul_pow]
          gcongr
          nlinarith
        apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        refine hs.trans (le_trans ?_ hh)
        rw [hcp]
        nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (6 : ℝ) by norm_num)]
      · have he : 1 ≤ x ^ (p / 2) := Real.one_le_rpow (by linarith) (by positivity)
        have hc : 2 ≤ 6 * (1 + C) := by linarith
        exact (norm_average_le_two J hM f hf).trans (le_mul_of_one_le_right (by linarith) he |>.trans' hc)


private theorem sum_Ico_difference {G : Type*} [AddCommGroup G] (F : ℤ → G)
    {m n : ℤ} (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, (F (k + 1) - F k) = F n - F m := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  subst n
  induction d with
  | zero => simp
  | succ d ih =>
      have he : Ico m (m + (d.succ : ℤ)) = insert (m + (d : ℤ)) (Ico m (m + (d : ℤ))) := by
        ext k
        simp only [mem_Ico, mem_insert, Nat.cast_succ]
        omega
      rw [he, sum_insert (by simp), ih (by omega)]
      push_cast
      abel_nf

private theorem distance_ge_of_unit {u δ : ℝ} (hδ : 0 < δ)
    (hu₁ : δ ≤ u) (hu₂ : u ≤ 1 - δ) : δ ≤ integerDistance u := by
  unfold integerDistance
  rcases lt_or_ge u (1 / 2) with h | h
  · rw [show round u = 0 by
        apply round_eq_zero_iff.mpr
        exact ⟨by linarith, h⟩]
    simpa [abs_of_nonneg (show 0 ≤ u by linarith)] using hu₁
  · rw [show round u = 1 by
        apply round_eq_iff.mpr
        constructor <;> push_cast <;> linarith]
    simp only [Int.cast_one]
    rw [abs_of_nonpos (by linarith)]
    linarith

private noncomputable def phaseInverse (u : ℝ) : ℂ := (additivePhase u - 1)⁻¹

private theorem phaseInverse_bound {u δ : ℝ} (hδ : 0 < δ) (hu₁ : δ ≤ u)
    (hu₂ : u ≤ 1 - δ) : ‖phaseInverse u‖ ≤ (4 * δ)⁻¹ := by
  have h := (mul_le_mul_of_nonneg_left (distance_ge_of_unit hδ hu₁ hu₂)
    (by norm_num : (0 : ℝ) ≤ 4)).trans (phase_sub_one_lower u)
  rw [phaseInverse, norm_inv]
  exact inv_anti₀ (by positivity) h

private theorem phaseInverse_formula {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    phaseInverse u = ⟨-1/2, -(Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) / 2⟩ := by
  let θ := Real.pi * u
  have hθ : 0 < θ := mul_pos Real.pi_pos hu.1
  have hθ' : θ < Real.pi := by dsimp [θ]; nlinarith [Real.pi_pos, hu.2]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have he : additivePhase u =
      ⟨Real.cos (2 * θ), Real.sin (2 * θ)⟩ := by
    unfold additivePhase
    rw [Complex.exp_ofReal_mul_I]
    rw [show 2 * Real.pi * u = 2 * θ by dsimp [θ]; ring]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, sub_zero]
  have hm : (additivePhase u - 1) *
      (⟨-1/2, -(Real.cos θ / Real.sin θ) / 2⟩ : ℂ) = 1 := by
    rw [he, Real.cos_two_mul, Real.sin_two_mul]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero]
      field_simp
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero]
      field_simp
      linear_combination -2 * Real.cos θ * (Real.sin_sq_add_cos_sq θ)
  unfold phaseInverse
  exact inv_eq_of_mul_eq_one_right hm

private theorem phaseInverse_im_mono :
    MonotoneOn (fun u => (phaseInverse u).im) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  change (phaseInverse x).im ≤ (phaseInverse y).im
  rw [phaseInverse_formula hx, phaseInverse_formula hy]
  change -(Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) / 2 ≤
    -(Real.cos (Real.pi * y) / Real.sin (Real.pi * y)) / 2
  have harg {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      Real.pi * u ∈ Set.Ioo 0 Real.pi := by
    constructor
    · exact mul_pos Real.pi_pos hu.1
    · simpa using mul_lt_mul_of_pos_left hu.2 Real.pi_pos
  have hx' := harg hx
  have hy' := harg hy
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2
  have hsy := Real.sin_pos_of_pos_of_lt_pi hy'.1 hy'.2
  suffices h : Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x) by linarith
  rw [div_le_div_iff₀ hsy hsx]
  rw [← sub_nonneg]
  simpa only [Real.sin_sub, mul_comm (Real.sin _) (Real.cos _)] using
    (Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le))
      (by linarith [hx'.1, hy'.2]))

private theorem same_re_norm_sub {x y : ℂ} (h : x.re = y.re) :
    ‖x - y‖ = |x.im - y.im| := by
  have he : x - y = (↑(x.im - y.im) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

-- The inverse weights have constant real part, so their total variation
-- reduces to the telescoping variation of their monotone imaginary parts.
private theorem variation_bound (m n : ℤ) (hmn : m ≤ n) (w : ℤ → ℂ) (W : ℝ)
    (hw : ∀ k ∈ Set.Icc m n, ‖w k‖ ≤ W)
    (hr : ∀ k ∈ Set.Icc m n, (w k).re = -1/2)
    (hi : MonotoneOn (fun k => (w k).im) (Set.Icc m n) ∨
      AntitoneOn (fun k => (w k).im) (Set.Icc m n)) :
    ∑ k ∈ Ico m n, ‖w k - w (k+1)‖ ≤ 2 * W := by
  have hm : m ∈ Set.Icc m n := ⟨le_rfl, hmn⟩
  have hn : n ∈ Set.Icc m n := ⟨hmn, le_rfl⟩
  have hM := (Complex.abs_im_le_norm (w m)).trans (hw m hm)
  have hN := (Complex.abs_im_le_norm (w n)).trans (hw n hn)
  have h1 (k : ℤ) (hk : k ∈ Ico m n) : k ∈ Set.Icc m n ∧ k + 1 ∈ Set.Icc m n := by
    rw [mem_Ico] at hk
    exact ⟨⟨hk.1, by omega⟩, ⟨by omega, by omega⟩⟩
  rcases hi with hi | hi
  · calc
      _ = ∑ k ∈ Ico m n, ((w (k+1)).im - (w k).im) := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hk₁,hk₂⟩ := h1 k hk
        rw [same_re_norm_sub ((hr k hk₁).trans (hr _ hk₂).symm),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hi hk₁ hk₂ (by omega : k ≤ k + 1)))]
      _ = _ := sum_Ico_difference (fun k => (w k).im) hmn
      _ ≤ _ := by linarith [le_abs_self (w n).im, neg_le_abs (w m).im]
  · calc
      _ = ∑ k ∈ Ico m n, (-(w (k+1)).im - -(w k).im) := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hk₁,hk₂⟩ := h1 k hk
        rw [same_re_norm_sub ((hr k hk₁).trans (hr _ hk₂).symm),
          abs_of_nonneg (sub_nonneg.mpr (hi hk₁ hk₂ (by omega : k ≤ k + 1)))]
        ring
      _ = _ := sum_Ico_difference (fun k => -(w k).im) hmn
      _ ≤ _ := by linarith [le_abs_self (w m).im, neg_le_abs (w n).im]

private theorem telescope_phase (m n : ℤ) (hmn : m ≤ n) (z w : ℤ → ℂ) (W : ℝ)
    (hz : ∀ k, ‖z k‖ = 1)
    (hw : ∀ k ∈ Set.Icc m n, ‖w k‖ ≤ W)
    (hv : ∑ k ∈ Ico m n, ‖w k - w (k+1)‖ ≤ 2 * W)
    (hstep : ∀ k ∈ Ico m n, z k = (z (k+1) - z k) * w k) :
    ‖∑ k ∈ Icc m n, z k‖ ≤ 1 + 4 * W := by
  have hsplit : Icc m n = insert n (Ico m n) := by
    ext k
    simp only [mem_Icc, mem_Ico, mem_insert]
    omega
  have he : ∑ k ∈ Ico m n, z k = z n * w n - z m * w m +
      ∑ k ∈ Ico m n, z (k+1) * (w k - w (k+1)) := by
    rw [← sum_Ico_difference (fun k => z k * w k) hmn, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    conv_lhs => rw [hstep k hk]
    ring
  have h1 := hw n ⟨hmn,le_rfl⟩
  have h2 := hw m ⟨le_rfl,hmn⟩
  have h3 : ‖∑ k ∈ Ico m n, z (k+1) * (w k - w (k+1))‖ ≤ 2 * W := by
    apply (norm_sum_le _ _).trans
    simpa only [norm_mul, hz, one_mul] using hv
  rw [hsplit, sum_insert (by simp), he]
  calc
    _ ≤ ‖z n‖ + (‖z n * w n‖ + ‖z m * w m‖ + 2 * W) := by
      apply (norm_add_le _ _).trans
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) h3)
    _ ≤ _ := by simp only [norm_mul, hz, one_mul]; linarith

private theorem firstDerivativeWithConstant (q d : ℝ → ℝ) (a b δ : ℝ) (j m n : ℤ)
    (ham : a ≤ (m : ℝ)) (hnb : (n : ℝ) ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hq : ContinuousOn q (Set.Icc a b))
    (hqd : ∀ x ∈ Set.Ioo a b, HasDerivAt q (d x) x)
    (hmono : MonotoneOn d (Set.Ioo a b) ∨ AntitoneOn d (Set.Ioo a b))
    (hband : ∀ x ∈ Set.Ioo a b, (j : ℝ) + δ ≤ d x ∧ d x ≤ (j : ℝ) + 1 - δ) :
    ‖∑ k ∈ Icc m n, additivePhase (q k)‖ ≤ 2 / δ := by
  have hC : 0 ≤ 2 / δ := by positivity
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · let u (k : ℤ) := q ((k : ℝ) + 1) - q k - j
    let z (k : ℤ) := additivePhase (q k)
    let w (k : ℤ) := phaseInverse (u (min k (n-1)))
    have hpoint (k : ℤ) (hk : k ∈ Ico m n) :
        ∃ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), x ∈ Set.Ioo a b ∧ u k = d x - j := by
      rw [mem_Ico] at hk
      have hl : a ≤ (k : ℝ) := ham.trans (by exact_mod_cast hk.1)
      have hr : (k : ℝ) + 1 ≤ b := le_trans (by exact_mod_cast (show k + 1 ≤ n by omega)) hnb
      have hi : Set.Ioo (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioo a b :=
        Set.Ioo_subset_Ioo hl hr
      obtain ⟨x,hx,hdx⟩ := exists_hasDerivAt_eq_slope q d
        (show (k : ℝ) < (k : ℝ) + 1 by linarith)
        (hq.mono (Set.Icc_subset_Icc hl hr)) (fun x hx => hqd x (hi hx))
      refine ⟨x,hx,hi hx,?_⟩
      rw [hdx, add_sub_cancel_left, div_one]
    have hu (k : ℤ) (hk : k ∈ Ico m n) : δ ≤ u k ∧ u k ≤ 1 - δ := by
      obtain ⟨x,_,hx,he⟩ := hpoint k hk
      have hb := hband x hx
      rw [he]
      constructor <;> linarith [hb.1, hb.2]
    have hmin (k : ℤ) (hk : k ∈ Set.Icc m n) : min k (n-1) ∈ Ico m n := by
      rw [mem_Ico]
      exact ⟨le_min hk.1 (by omega), (min_le_right _ _).trans_lt (by omega)⟩
    have huw (k : ℤ) (hk : k ∈ Set.Icc m n) :
        u (min k (n-1)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hδ.trans_le (hu _ (hmin _ hk)).1, by linarith [(hu _ (hmin _ hk)).2]⟩
    have hW (k : ℤ) (hk : k ∈ Set.Icc m n) : ‖w k‖ ≤ (4*δ)⁻¹ :=
      phaseInverse_bound hδ (hu _ (hmin _ hk)).1 (hu _ (hmin _ hk)).2
    have hr (k : ℤ) (hk : k ∈ Set.Icc m n) : (w k).re = -1/2 := by
      dsimp [w]
      rw [phaseInverse_formula (huw k hk)]
    have hord {k l : ℤ} (hk : k ∈ Ico m n) (hl : l ∈ Ico m n) (hkl : k < l) :
        ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, x ≤ y ∧ u k = d x - j ∧ u l = d y - j := by
      obtain ⟨x,hx,hxa,he⟩ := hpoint k hk
      obtain ⟨y,hy,hya,hf⟩ := hpoint l hl
      have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
      exact ⟨x,hxa,y,hya,(hx.2.trans_le hkl' |>.trans hy.1).le,he,hf⟩
    have hwi : MonotoneOn (fun k => (w k).im) (Set.Icc m n) ∨
        AntitoneOn (fun k => (w k).im) (Set.Icc m n) := by
      have aux (k l : ℤ) (hk : k ∈ Set.Icc m n) (hl : l ∈ Set.Icc m n) (hkl : k ≤ l) :
          ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, x ≤ y ∧
            u (min k (n-1)) = d x - j ∧ u (min l (n-1)) = d y - j := by
        have hle : min k (n-1) ≤ min l (n-1) := min_le_min_right _ hkl
        rcases hle.eq_or_lt with he | ht
        · obtain ⟨x,_,hx,hx'⟩ := hpoint _ (hmin k hk)
          exact ⟨x,hx,x,hx,le_rfl,hx',he ▸ hx'⟩
        · exact hord (hmin k hk) (hmin l hl) ht
      rcases hmono with hm | hm
      · left
        intro k hk l hl hkl
        obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := aux k l hk hl hkl
        exact phaseInverse_im_mono (huw k hk) (huw l hl)
          (by rw [hx', hy']; exact sub_le_sub_right (hm hx hy hxy) _)
      · right
        intro k hk l hl hkl
        obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := aux k l hk hl hkl
        exact phaseInverse_im_mono (huw l hl) (huw k hk)
          (by rw [hx', hy']; exact sub_le_sub_right (hm hx hy hxy) _)
    have hs (k : ℤ) (hk : k ∈ Ico m n) : z k = (z (k+1) - z k) * w k := by
      have hku := hu k hk
      have hne : additivePhase (u k) - 1 ≠ 0 := by
        apply norm_pos_iff.mp
        have h := phase_sub_one_lower (u k)
        have h' := distance_ge_of_unit hδ hku.1 hku.2
        linarith
      have he : z (k+1) = z k * additivePhase (u k) := by
        dsimp [z, u]
        push_cast
        rw [← phase_add]
        have hf : q (k + 1) = q k + (q (k + 1) - q k - j) + j := by ring
        conv_lhs => rw [hf, phase_add, phase_int, mul_one]
      have hk' : k ≤ n - 1 := by have := mem_Ico.mp hk; omega
      have hwk : w k = (additivePhase (u k) - 1)⁻¹ := by
        dsimp [w, phaseInverse]
        rw [min_eq_left hk']
      rw [he, ← mul_sub_one, hwk, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hb := telescope_phase m n hmn.le z w (4*δ)⁻¹
      (fun _ => phase_norm _) hW (variation_bound m n hmn.le w _ hW hr hwi) hs
    refine hb.trans ?_
    apply (le_div_iff₀ hδ).mpr
    rw [add_mul, one_mul, mul_assoc, inv_mul_eq_div, show δ / (4 * δ) = 1 / 4 by field_simp]
    linarith
  · simp only [Icc_self, sum_singleton, phase_norm]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  · have he : Icc m n = ∅ := Icc_eq_empty_of_lt hnm
    simpa [he] using hC


theorem firstDerivative : firstDerivativeStatement :=
  ⟨2, by norm_num, firstDerivativeWithConstant⟩

private theorem card_block_le {m n : ℤ} {L : ℝ} (hL : 0 ≤ L)
    (h : (n : ℝ) - m ≤ L) : ((Icc m n).card : ℝ) ≤ L + 1 := by
  rcases le_or_gt m n with hmn | hnm
  · have hc : ((Icc m n).card : ℤ) = n - m + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      omega
    have hc' : ((Icc m n).card : ℝ) = (n : ℝ) - m + 1 := by exact_mod_cast hc
    linarith
  · simp [Icc_eq_empty_of_lt hnm, show 0 ≤ L + 1 by linarith]

private theorem norm_phase_sum_le_card (q : ℝ → ℝ) (s : Finset ℤ) :
    ‖∑ k ∈ s, additivePhase (q k)‖ ≤ (s.card : ℝ) := by
  simpa only [phase_norm, sum_const, nsmul_eq_mul, mul_one] using
    (norm_sum_le s (fun k => additivePhase (q k)))

private theorem secondDerivative_slope {d dd : ℝ → ℝ} {a b lam A : ℝ}
    (hdd : ∀ x ∈ Set.Ioo a b, HasDerivAt d (dd x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, lam ≤ dd x ∧ dd x ≤ A * lam)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x ≤ y) :
    lam * (y - x) ≤ d y - d x ∧ d y - d x ≤ A * lam * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hs : Set.Icc x y ⊆ Set.Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope d dd hxy
    (fun u hu => (hdd u (hs hu)).continuousAt.continuousWithinAt)
    (fun u hu => hdd u (hs ⟨hu.1.le,hu.2.le⟩))
  obtain ⟨hlo,hhi⟩ := hbound t (hs ⟨ht.1.le,ht.2.le⟩)
  rw [he] at hlo hhi
  exact ⟨(le_div_iff₀ (sub_pos.mpr hxy)).mp hlo, (div_le_iff₀ (sub_pos.mpr hxy)).mp hhi⟩

private theorem block_extrema (s : Finset ℤ) (hs : s.Nonempty)
    (hconv : ∀ {i k j : ℤ}, i ∈ s → j ∈ s → i ≤ k → k ≤ j → k ∈ s) :
    s = Icc (s.min' hs) (s.max' hs) := by
  ext k
  rw [mem_Icc]
  exact ⟨fun hk => ⟨s.min'_le k hk, s.le_max' k hk⟩,
    fun hk => hconv (s.min'_mem hs) (s.max'_mem hs) hk.1 hk.2⟩

private theorem secondDerivative_interior {A : ℝ} (hA : 1 ≤ A)
    {q d dd : ℝ → ℝ} {a b lam : ℝ} {m n : ℤ}
    (hm : (m : ℝ) ∈ Set.Ioo a b) (hn : (n : ℝ) ∈ Set.Ioo a b)
    (hL : 1 ≤ b - a) (hlam : 0 < lam) (hsmall : lam < 1 / 16) (hmn : m ≤ n)
    (hq : ContinuousOn q (Set.Icc a b))
    (hqd : ∀ x ∈ Set.Ioo a b, HasDerivAt q (d x) x)
    (hdd : ∀ x ∈ Set.Ioo a b, HasDerivAt d (dd x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, lam ≤ dd x ∧ dd x ≤ A * lam) :
    ‖∑ k ∈ Icc m n, additivePhase (q k)‖ ≤
      (5 * A + 10) * ((b - a) * Real.sqrt lam + (Real.sqrt lam)⁻¹) := by
  classical
  let δ := Real.sqrt lam
  have hδ : 0 < δ := Real.sqrt_pos.mpr hlam
  have hδ' : δ ≤ 1 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact hsmall) |>.le
  have hδsq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlo := @secondDerivative_slope d dd a b lam A hdd hbound
  have hmon : MonotoneOn d (Set.Ioo a b) := by
    intro x hx y hy hxy
    linarith [(hlo hx hy hxy).1, mul_nonneg hlam.le (sub_nonneg.mpr hxy)]
  let S := Icc m n
  -- In a bucket indexed by j, split at j + δ. The lower piece is
  -- near the integer j, and the upper piece lies in a derivative band.
  let j (k : ℤ) : ℤ := ⌊d k + δ⌋
  let P := Icc (j m) (j n)
  let T (i : ℤ) := S.filter (fun k => j k = i)
  let U (i : ℤ) := (T i).filter (fun k : ℤ => d (k : ℝ) ≤ (i : ℝ) + δ)
  let V (i : ℤ) := (T i).filter (fun k : ℤ => ¬ d (k : ℝ) ≤ (i : ℝ) + δ)
  have hinside (k : ℤ) (hk : k ∈ S) : (k : ℝ) ∈ Set.Ioo a b := by
    have hk' := mem_Icc.mp hk
    exact ⟨hm.1.trans_le (by exact_mod_cast hk'.1), (by exact_mod_cast hk'.2 : (k : ℝ) ≤ n).trans_lt hn.2⟩
  have hmonZ : MonotoneOn (fun k : ℤ => d k) (↑S : Set ℤ) := by
    intro k hk l hl hkl
    exact hmon (hinside k hk) (hinside l hl) (by exact_mod_cast hkl)
  have hj : MonotoneOn j (↑S : Set ℤ) :=
    fun k hk l hl hkl => Int.floor_mono (add_le_add_left (hmonZ hk hl hkl) δ)
  have hmS : m ∈ S := mem_Icc.mpr ⟨le_rfl,hmn⟩
  have hnS : n ∈ S := mem_Icc.mpr ⟨hmn,le_rfl⟩
  have hmaps (k : ℤ) (hk : k ∈ S) : j k ∈ P :=
    mem_Icc.mpr ⟨hj hmS hk (mem_Icc.mp hk).1, hj hk hnS (mem_Icc.mp hk).2⟩
  have hband (i k : ℤ) (hk : k ∈ T i) :
      (i : ℝ) - δ ≤ d k ∧ d k < (i : ℝ) + 1 - δ := by
    have he : j k = i := (mem_filter.mp hk).2
    have hh1 := Int.floor_le (d k + δ)
    have hh2 := Int.lt_floor_add_one (d k + δ)
    change (j k : ℝ) ≤ d k + δ at hh1
    change d k + δ < (j k : ℝ) + 1 at hh2
    rw [he] at hh1 hh2
    constructor <;> linarith
  have hTconv (i : ℤ) {k l v : ℤ} (hk : k ∈ T i) (hv : v ∈ T i)
      (hkl : k ≤ l) (hlv : l ≤ v) : l ∈ T i := by
    obtain ⟨hkS, hkJ⟩ := mem_filter.mp hk
    obtain ⟨hvS, hvJ⟩ := mem_filter.mp hv
    have hlS : l ∈ S := mem_Icc.mpr ⟨(mem_Icc.mp hkS).1.trans hkl, hlv.trans (mem_Icc.mp hvS).2⟩
    exact mem_filter.mpr ⟨hlS, le_antisymm ((hj hlS hvS hlv).trans_eq hvJ)
      (hkJ.symm.trans_le (hj hkS hlS hkl))⟩
  have hU (i : ℤ) : ‖∑ k ∈ U i, additivePhase (q k)‖ ≤ 3 / δ := by
    by_cases hNe : (U i).Nonempty
    · let l := (U i).min' hNe
      let v := (U i).max' hNe
      have hl := (U i).min'_mem hNe
      have hv := (U i).max'_mem hNe
      have hlv := (U i).min'_le _ hv
      have hlT := (mem_filter.mp hl).1
      have hvT := (mem_filter.mp hv).1
      have hd := (hlo (hinside _ (mem_filter.mp hlT).1) (hinside _ (mem_filter.mp hvT).1)
        (by exact_mod_cast hlv : (l : ℝ) ≤ v)).1
      have hspan : lam * ((v : ℝ) - l) ≤ 2 * δ := by
        linarith [(hband i l hlT).1, (mem_filter.mp hv).2]
      have hspan' : (v : ℝ) - l ≤ 2 / δ := by
        apply (le_div_iff₀ hδ).mpr
        apply (le_of_mul_le_mul_left _ hδ)
        rw [← hδsq] at hspan
        nlinarith only [hspan]
      have hsubset : U i ⊆ Icc l v := fun k hk =>
        mem_Icc.mpr ⟨(U i).min'_le k hk, (U i).le_max' k hk⟩
      have hcard : (↑((U i).card) : ℝ) ≤ 2 / δ + 1 :=
        (by exact_mod_cast card_le_card hsubset : (↑((U i).card) : ℝ) ≤ ↑((Icc l v).card)).trans
          (card_block_le (by positivity) hspan')
      refine (norm_phase_sum_le_card q _).trans (hcard.trans ?_)
      apply (le_div_iff₀ hδ).mpr
      rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hNe]
      simp [show 0 ≤ 3 / δ by positivity]
  have hV (i : ℤ) : ‖∑ k ∈ V i, additivePhase (q k)‖ ≤ 2 / δ := by
    by_cases hNe : (V i).Nonempty
    · let l := (V i).min' hNe
      let v := (V i).max' hNe
      have hl := (V i).min'_mem hNe
      have hv := (V i).max'_mem hNe
      have hlT := (mem_filter.mp hl).1
      have hvT := (mem_filter.mp hv).1
      have hlI := hinside l (mem_filter.mp hlT).1
      have hvI := hinside v (mem_filter.mp hvT).1
      have he : V i = Icc l v := by
        apply block_extrema _ hNe
        intro k j v hk hv hkj hjv
        have hj' := hTconv i (mem_filter.mp hk).1 (mem_filter.mp hv).1 hkj hjv
        exact mem_filter.mpr ⟨hj', not_le.mpr
          ((not_le.mp (mem_filter.mp hk).2).trans_le
            (hmonZ (mem_filter.mp (mem_filter.mp hk).1).1 (mem_filter.mp hj').1 hkj))⟩
      have hs : Set.Ioo (l : ℝ) (v : ℝ) ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hlI.1.le hvI.2.le
      -- Use the explicit constant established by the first-derivative proof.
      rw [he]
      exact firstDerivativeWithConstant q d (l : ℝ) (v : ℝ) δ i l v le_rfl le_rfl hδ hδ'
        (hq.mono (Set.Icc_subset_Icc hlI.1.le hvI.2.le)) (fun x hx => hqd x (hs hx))
        (Or.inl (hmon.mono hs)) (fun x hx =>
          ⟨(not_le.mp (mem_filter.mp hl).2).le.trans (hmon hlI (hs hx) hx.1.le),
            (hmon (hs hx) hvI hx.2.le).trans (hband i v hvT).2.le⟩)
    · rw [not_nonempty_iff_eq_empty.mp hNe]
      simp [show 0 ≤ 2 / δ by positivity]
  have hsum (i : ℤ) : ‖∑ k ∈ T i, additivePhase (q k)‖ ≤ 5 / δ := by
    rw [← sum_filter_add_sum_filter_not (T i) (fun k : ℤ => d (k : ℝ) ≤ (i : ℝ) + δ)]
    exact (norm_add_le _ _).trans ((add_le_add (hU i) (hV i)).trans_eq (by ring))
  have hP : (P.card : ℝ) ≤ A * lam * (b - a) + 2 := by
    have h1 := Int.floor_le (d n + δ)
    have h2 := Int.lt_floor_add_one (d m + δ)
    change (j n : ℝ) ≤ d n + δ at h1
    change d m + δ < (j m : ℝ) + 1 at h2
    have hd := (hlo hm hn (by exact_mod_cast hmn)).2
    have hmn' : (n : ℝ) - m ≤ b - a := by linarith [hm.1, hn.2]
    have hh := mul_le_mul_of_nonneg_left hmn' (by positivity : 0 ≤ A * lam)
    have h := card_block_le (m := j m) (n := j n)
      (L := A * lam * (b-a) + 1) (by positivity) (by linarith)
    linarith
  calc
    _ = ‖∑ i ∈ P, ∑ k ∈ T i, additivePhase (q k)‖ := by
      rw [sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ _i ∈ P, 5 / δ := norm_sum_le_of_le _ (fun i _ => hsum i)
    _ ≤ (A * lam * (b - a) + 2) * (5 / δ) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ _ := by
      change _ ≤ (5 * A + 10) * ((b-a)*δ+δ⁻¹)
      rw [← hδsq]
      have hde : (A * δ ^ 2 * (b - a) + 2) * (5 / δ) =
          5 * A * ((b-a)*δ) + 10 * δ⁻¹ := by
        field_simp
        ring
      rw [hde]
      nlinarith only [mul_nonneg (show 0 ≤ b-a by linarith) hδ.le,
        mul_nonneg (show 0 ≤ A by linarith) (inv_nonneg.mpr hδ.le)]


private theorem secondDerivative_positive {A : ℝ} (hA : 1 ≤ A)
    {q d dd : ℝ → ℝ} {a b lam : ℝ} {m n : ℤ}
    (hm : a ≤ (m : ℝ)) (hn : (n : ℝ) ≤ b) (hL : 1 ≤ b - a) (hlam : 0 < lam)
    (hq : ContinuousOn q (Set.Icc a b))
    (hqd : ∀ x ∈ Set.Ioo a b, HasDerivAt q (d x) x)
    (hdd : ∀ x ∈ Set.Ioo a b, HasDerivAt d (dd x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, lam ≤ dd x ∧ dd x ≤ A * lam) :
    ‖∑ k ∈ Icc m n, additivePhase (q k)‖ ≤
      (5 * A + 12) * ((b - a) * Real.sqrt lam + (Real.sqrt lam)⁻¹) := by
  classical
  let δ := Real.sqrt lam
  have hδ : 0 < δ := Real.sqrt_pos.mpr hlam
  have hD : 0 ≤ (b - a) * δ := mul_nonneg (by linarith) hδ.le
  by_cases hsmall : lam < 1 / 16
  · -- Handle the possible integer endpoints separately so derivative
    -- assumptions are only needed in the open real interval.
    let S := Icc m n
    let inside (k : ℤ) := (k : ℝ) ∈ Set.Ioo a b
    let T := S.filter inside
    let U := S.filter (fun k => ¬ inside k)
    have ht : ‖∑ k ∈ T, additivePhase (q k)‖ ≤
        (5 * A + 10) * ((b-a)*δ+δ⁻¹) := by
      by_cases hNe : T.Nonempty
      · let l := T.min' hNe
        let v := T.max' hNe
        have hl := T.min'_mem hNe
        have hv := T.max'_mem hNe
        have hlI := (mem_filter.mp hl).2
        have hvI := (mem_filter.mp hv).2
        have he : T = Icc l v := by
          apply block_extrema _ hNe
          intro i k j hi hj hik hkj
          obtain ⟨hiS,hiI⟩ := mem_filter.mp hi
          obtain ⟨hjS,hjI⟩ := mem_filter.mp hj
          have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
          have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
          exact mem_filter.mpr ⟨mem_Icc.mpr
            ⟨(mem_Icc.mp hiS).1.trans hik, hkj.trans (mem_Icc.mp hjS).2⟩,
            ⟨hiI.1.trans_le hik', hkj'.trans_lt hjI.2⟩⟩
        rw [he]
        exact secondDerivative_interior hA hlI hvI hL hlam hsmall
          (T.min'_le _ hv) hq hqd hdd hbound
      · rw [not_nonempty_iff_eq_empty.mp hNe, sum_empty, norm_zero]
        positivity
    have hu_sub : U ⊆ {m,n} := by
      intro k hk
      obtain ⟨hkS,hkI⟩ := mem_filter.mp hk
      have hk₁ : (m : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hkS).1
      have hk₂ : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hkS).2
      change ¬ (a < (k : ℝ) ∧ (k : ℝ) < b) at hkI
      simp only [mem_insert, mem_singleton]
      by_cases h : a < (k : ℝ)
      · right
        exact_mod_cast (show (k : ℝ) = n by linarith [not_lt.mp (fun hr => hkI ⟨h,hr⟩)])
      · left
        exact_mod_cast (show (k : ℝ) = m by linarith [not_lt.mp h])
    have hu : ‖∑ k ∈ U, additivePhase (q k)‖ ≤ 2 := by
      refine (norm_phase_sum_le_card q _).trans ?_
      exact_mod_cast (card_le_card hu_sub).trans
        ((card_insert_le m ({n} : Finset ℤ)).trans (by simp))
    have hsum : (∑ k ∈ T, additivePhase (q k)) + (∑ k ∈ U, additivePhase (q k)) =
        ∑ k ∈ S, additivePhase (q k) := sum_filter_add_sum_filter_not _ _ _
    rw [← hsum]
    have htotal := (norm_add_le _ _).trans (add_le_add ht hu)
    have hδ₁ : δ ≤ 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith) |>.le
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ₁
    change _ ≤ (5 * A + 12) * ((b-a)*δ+δ⁻¹)
    exact htotal.trans (by linarith)
  · have hδ₁ : 1 / 4 ≤ δ := by
      apply le_of_not_gt
      intro hh
      exact hsmall ((Real.sqrt_lt' (by norm_num)).mp hh |>.trans_eq (by norm_num))
    have hspan : (n : ℝ) - m ≤ b - a := by linarith
    have hcard := card_block_le (show 0 ≤ b-a by linarith) hspan
    refine (norm_phase_sum_le_card q _).trans (hcard.trans ?_)
    change _ ≤ (5 * A + 12) * ((b-a)*δ+δ⁻¹)
    have h1 := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ b-a by linarith)
    have h2 := mul_nonneg (show 0 ≤ A by linarith) (add_nonneg hD (inv_nonneg.mpr hδ.le))
    nlinarith only [h1, h2, hL, inv_nonneg.mpr hδ.le]

theorem secondDerivative : secondDerivativeStatement := by
  intro A hA
  refine ⟨5 * A + 12, by linarith, ?_⟩
  intro q d dd a b lam m n hm hn hL hlam hq hqd hdd hsign
  rcases hsign with h | h
  · exact secondDerivative_positive hA hm hn hL hlam hq hqd hdd h
  · have hh := secondDerivative_positive (q := fun x => -q x)
      (d := fun x => -d x) (dd := fun x => -dd x)
      hA hm hn hL hlam hq.neg (fun x hx => (hqd x hx).neg) (fun x hx => (hdd x hx).neg) h
    simpa only [← phase_conj, conjugate, ← star_sum, norm_star] using hh

end LocalUniformity.Hdiff
