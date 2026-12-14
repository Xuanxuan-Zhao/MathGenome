import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvBohr
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPeriods
import Mathlib.Combinatorics.Additive.Randomisation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

open scoped BigOperators ComplexConjugate Pointwise
open Finset

namespace LocalUniformity.InvBohr
open InvBohrSpec InvPeriodsSpec FiniteFourierSpec

noncomputable section

variable {M : ℕ} [NeZero M]

private theorem modulus_pos (M : ℕ) [NeZero M] : (0 : ℝ) < M := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)

private theorem density_pos {A : Finset (ZMod M)} (hA : A.Nonempty) :
    0 < density A := div_pos (by exact_mod_cast hA.card_pos) (modulus_pos M)

private theorem density_le_one (A : Finset (ZMod M)) : density A ≤ 1 := by
  have h := A.card_le_univ
  rw [ZMod.card] at h
  exact (div_le_one (modulus_pos M)).2 (by exact_mod_cast h)

private theorem log_factor_bound {x : ℝ} (hx : |x| ≤ 1 / 4) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun y => Real.log (1 + y) - y + y ^ 2
  have hd (y : ℝ) (hy : -1 < y) :
      HasDerivAt f (y * (1 + 2 * y) / (1 + y)) y := by
    have h : (1 + y : ℝ) ≠ 0 := by linarith
    convert ((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log h).sub
      (hasDerivAt_id y)).add ((hasDerivAt_id y).pow 2) using 1
    · rfl
    · change _ = (0 + 1) / (1 + y) - 1 + 2 * y ^ (2 - 1) * 1
      norm_num
      field_simp
      ring
  have ha := abs_le.mp hx
  have h0 : f 0 = 0 := by simp [f]
  have H : f 0 ≤ f x := by
    by_cases h : x ≤ 0
    · have H := antitoneOn_of_deriv_nonpos
          (convex_Icc (-(1 / 4) : ℝ) 0) (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => (hd y (by rw [interior_Icc] at hy; linarith [hy.1])).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            rw [(hd y (by linarith [hy.1])).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy.2.le
              (by linarith [hy.1])) (by linarith [hy.1]))
      exact H ⟨ha.1, h⟩ (by constructor <;> norm_num) h
    · have H := monotoneOn_of_deriv_nonneg
          (convex_Icc (0 : ℝ) (1 / 4)) (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => (hd y (by rw [interior_Icc] at hy; linarith [hy.1])).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            rw [(hd y (by linarith [hy.1])).deriv]
            exact div_nonneg (mul_nonneg hy.1.le (by linarith [hy.1])) (by linarith [hy.1]))
      exact H (by constructor <;> norm_num) ⟨(le_of_not_ge h), ha.2⟩ (le_of_not_ge h)
  rw [h0] at H
  dsimp [f] at H
  linarith

private theorem align_mean {z : ℂ} (hz : z ≠ 0) :
    ‖conj z / (‖z‖ : ℂ)‖ = 1 ∧ ((conj z / (‖z‖ : ℂ)) * z).re = ‖z‖ := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  constructor
  · simp [hn]
  · rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj']
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp

omit [NeZero M] in
private theorem mean_re_mul (T : Finset (ZMod M)) (w : ℂ) (f : ZMod M → ℂ) :
    (𝔼 t ∈ T, (w * f t).re) = (w * (𝔼 t ∈ T, f t)).re := by
  rw [Finset.mul_expect]
  simp only [Finset.expect, Complex.smul_re, Complex.re_sum]

private theorem dissociated_card_bound
    (T : Finset (ZMod M)) (hT : T.Nonempty) (S : Finset (ZMod M))
    (hS : AddDissociated (S : Set (ZMod M)))
    (hl : ∀ n ∈ S, 1 / 2 ≤ ‖uniformCoefficient T n‖) :
    (S.card : ℝ) ≤ 16 * Real.log (1 / density T) := by
  let e := AddChar.zmodAddEquiv (n := M)
  let z (n : ZMod M) : ℂ := 𝔼 t ∈ T, e n t
  have hz (n : ZMod M) : ‖z n‖ = ‖uniformCoefficient T n‖ := by
    have h : uniformCoefficient T n = conj (z n) := by
      simp [uniformCoefficient, finiteAverage, z, Finset.expect, e, cyclicCharacters]
    rw [h, Complex.norm_conj]
  let d (χ : AddChar (ZMod M) ℂ) : ℂ :=
    if e.symm χ ∈ S then (conj (z (e.symm χ)) / (‖z (e.symm χ)‖ : ℂ)) / 4 else 0
  let X (χ : AddChar (ZMod M) ℂ) (t : ZMod M) := (d χ * χ t).re
  have hd (χ : AddChar (ZMod M) ℂ) : ‖d χ‖ ≤ 1 / 4 := by
    by_cases hχ : e.symm χ ∈ S
    · have hne : z (e.symm χ) ≠ 0 := by
        have hh := hl _ hχ
        rw [← hz] at hh
        exact norm_pos_iff.mp (by linarith)
      simp [d, hχ, norm_ne_zero_iff.mpr hne]
    · simp [d, hχ]
  have hX (χ : AddChar (ZMod M) ℂ) (t : ZMod M) : |X χ t| ≤ 1 / 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [norm_mul, χ.norm_apply] using hd χ
  have hprod : (𝔼 t : ZMod M, ∏ χ : AddChar (ZMod M) ℂ, (1 + X χ t)) = 1 := by
    have hds : AddDissociated {χ | d χ ≠ 0} := by
      apply (AddEquiv.addDissociated_preimage e.symm |>.2 hS).subset
      intro χ hχ
      by_contra hn
      exact hχ (ite_eq_right hn)
    simpa [X] using AddDissociated.randomisation (G := ZMod M) (fun _ => 1) d hds
  let F (t : ZMod M) := ∏ χ : AddChar (ZMod M) ℂ, (1 + X χ t)
  have hpos (t : ZMod M) : 0 < F t :=
    prod_pos fun χ _ => by linarith [(abs_le.mp (hX χ t)).1]
  have hupper : (𝔼 t ∈ T, F t) ≤ 1 / density T := by
    have hsum : (∑ t ∈ T, F t) ≤ ∑ t : ZMod M, F t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => (hpos t).le
    have hfull := hprod
    change (𝔼 t : ZMod M, F t) = 1 at hfull
    rw [Fintype.expect_eq_sum_div_card, ZMod.card] at hfull
    have hM := modulus_pos M
    have hc : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    rw [expect_eq_sum_div_card, density, div_div_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hsum.trans_eq (by linarith [(div_eq_iff hM.ne').mp hfull])) hc.le
  have hmean (χ : AddChar (ZMod M) ℂ) (hχ : e.symm χ ∈ S) :
      1 / 8 ≤ 𝔼 t ∈ T, X χ t := by
    have hh := hl _ hχ
    rw [← hz] at hh
    have hne : z (e.symm χ) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hEq : (𝔼 t ∈ T, χ t) = z (e.symm χ) := by simp [z]
    have hreal := (align_mean hne).2
    change 1 / 8 ≤ 𝔼 t ∈ T, (d χ * χ t).re
    rw [mean_re_mul, hEq]
    dsimp only [d]
    rw [ite_eq_left hχ, div_mul_eq_mul_div]
    change 1 / 8 ≤ (_ / ((4 : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re, hreal]
    linarith
  have hlog :
      (S.card : ℝ) / 16 ≤ 𝔼 t ∈ T, Real.log (F t) := by
    have hlprod (t : ZMod M) : Real.log (F t) = ∑ χ : AddChar (ZMod M) ℂ, Real.log (1 + X χ t) := by
      apply Real.log_prod
      intro χ _
      exact ne_of_gt (by linarith [(abs_le.mp (hX χ t)).1])
    simp_rw [hlprod, expect_sum_comm]
    let U := S.map e.toEquiv.toEmbedding
    have hU (χ : AddChar (ZMod M) ℂ) : χ ∈ U ↔ e.symm χ ∈ S := by simp [U, AddEquiv.toEquiv_eq_coe]
    rw [← sum_subset (subset_univ U) (fun χ _ hn => ?_)]
    · calc
        (S.card : ℝ) / 16 = ∑ _χ ∈ U, (1 / 16 : ℝ) := by simp [U, div_eq_mul_inv]
        _ ≤ ∑ χ ∈ U, 𝔼 t ∈ T, Real.log (1 + X χ t) := by
          apply sum_le_sum
          intro χ hχ
          have hlower (t : ZMod M) : X χ t - 1 / 16 ≤ Real.log (1 + X χ t) := by
            have hh := abs_le.mp (hX χ t)
            linarith [log_factor_bound (hX χ t),
              mul_nonneg (show 0 ≤ 1 / 4 - X χ t by linarith)
                (show 0 ≤ 1 / 4 + X χ t by linarith)]
          calc
            (1 : ℝ) / 16 ≤ (𝔼 t ∈ T, X χ t) - 1 / 16 := by linarith [hmean χ ((hU χ).1 hχ)]
            _ = 𝔼 t ∈ T, (X χ t - 1 / 16) := by rw [expect_sub_distrib, expect_const hT]
            _ ≤ _ := Finset.expect_le_expect fun t _ => hlower t
    · have hχ : e.symm χ ∉ S := mt (hU χ).2 hn
      simp [X, d, hχ]
  have hjensen : (𝔼 t ∈ T, Real.log (F t)) ≤ Real.log (𝔼 t ∈ T, F t) := by
    simpa only [expect_eq_sum_div_card, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using
      (ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
        (t := T) (w := fun _ => (T.card : ℝ)⁻¹) (p := F)
        (fun _ _ => inv_nonneg.mpr (by positivity))
        (by simp [hT.card_ne_zero])
        (fun t _ => hpos t))
  have hmean_pos : 0 < 𝔼 t ∈ T, F t := by
    rw [expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun t _ => hpos t) hT) (by exact_mod_cast hT.card_pos)
  have := hlog.trans (hjensen.trans (Real.log_le_log hmean_pos hupper))
  linarith

theorem largeSpectrum : largeSpectrumStatement := by
  intro M _ T hT
  let L := Finset.univ.filter fun n : ZMod M => 1 / 2 ≤ ‖uniformCoefficient T n‖
  let B := 16 * Real.log (2 / density T)
  have hB : 0 ≤ B := by
    unfold B
    have hd := density_pos hT
    have h := density_le_one T
    exact mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith)))
  have hCard (S : Finset (ZMod M)) (hS : S ⊆ L) (hd : AddDissociated (S : Set (ZMod M))) :
      S.card ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    have hv := dissociated_card_bound T hT S hd fun n hn => (Finset.mem_filter.mp (hS hn)).2
    refine hv.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity [density_pos hT]) ?_) (by norm_num))
    exact div_le_div_of_nonneg_right (by norm_num) (density_pos hT).le
  obtain ⟨S, _, hS, hspan⟩ := Finset.exists_subset_addSpan_card_le_of_forall_addDissociated hCard
  exact ⟨S, ((Nat.le_floor_iff hB).mp hS), fun n hn => hspan (mem_filter.mpr ⟨mem_univ _, hn⟩)⟩


local notation "χ" => cyclicCharacters M

private theorem uniformCoefficient_norm_le_one (T : Finset (ZMod M)) (hT : T.Nonempty)
    (n : ZMod M) : ‖uniformCoefficient T n‖ ≤ 1 := by
  change ‖𝔼 t ∈ T, conj (χ n t)‖ ≤ 1
  calc
    _ ≤ 𝔼 t ∈ T, ‖conj (χ n t)‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 1 := by simp [AddChar.norm_apply, hT]

omit [NeZero M] in
private theorem ofReal_finiteAverage (A : Finset (ZMod M)) (f : ZMod M → ℝ) :
    ((finiteAverage A f : ℝ) : ℂ) = finiteAverage A (fun a => (f a : ℂ)) :=
  algebraMap.coe_expect (N := ℂ) A f

private theorem smooth_expansion (T : Finset (ZMod M)) (g : ZMod M → ℝ) (p : ℕ) (x : ZMod M) :
    (smooth T g p x : ℂ) =
      ∑ n : ZMod M, (cyclicFourier (fun y => (g y : ℂ)) n * uniformCoefficient T n ^ p) * χ n x := by
  induction p generalizing x with
  | zero =>
    simpa only [smooth, pow_zero, mul_one] using
      (FiniteFourier.cyclicInversion (fun y => (g y : ℂ)) x)
  | succ p ih =>
    rw [smooth, ofReal_finiteAverage]
    simp only [finiteAverage, ih, expect_sum_comm]
    apply sum_congr rfl
    intro n _
    simp only [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj, ← mul_assoc]
    rw [← mul_expect]
    change _ * uniformCoefficient T n = _
    rw [pow_succ]
    ring

private theorem smooth_average_expansion (A T : Finset (ZMod M)) (g : ZMod M → ℝ)
    (p : ℕ) (x : ZMod M) :
    (averageTranslate A (smooth T g p) x : ℂ) =
      ∑ n : ZMod M, (cyclicFourier (fun y => (g y : ℂ)) n * conj (uniformCoefficient A n)) *
        uniformCoefficient T n ^ p * χ n x := by
  have hc (n : ZMod M) : conj (uniformCoefficient A n) = (𝔼 t ∈ A, χ n t) := by
    simp [uniformCoefficient, finiteAverage, expect_eq_sum_div_card]
  rw [averageTranslate, ofReal_finiteAverage]
  simp only [finiteAverage, smooth_expansion, expect_sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [AddChar.map_add_eq_mul, ← mul_assoc]
  rw [← mul_expect, hc]
  ring

private theorem uniformCoefficient_parseval (A : Finset (ZMod M)) (hA : A.Nonempty) :
    (∑ n : ZMod M, ‖uniformCoefficient A n‖ ^ 2) = 1 / density A := by
  let f (t : ZMod M) : ℂ := if t ∈ A then ((1 / density A : ℝ) : ℂ) else 0
  have hd := density_pos hA
  have hm := modulus_pos M
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hcoeff (n : ZMod M) : cyclicFourier f n = uniformCoefficient A n := by
    simp only [cyclicFourier, coefficient, uniformCoefficient, finiteAverage,
      LocalUniformity.conjugate, ← starRingEnd_apply,
      expect_eq_sum_div_card, f, ite_mul, zero_mul, ← sum_filter]
    rw [Finset.filter_mem_eq_inter, univ_inter, ← mul_sum, Finset.card_univ, ZMod.card]
    have h : (((1 / density A : ℝ) : ℂ) / (M : ℂ)) = 1 / (A.card : ℂ) := by
      push_cast [density]
      have hc' : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
      have hm' : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
      field_simp
    linear_combination (norm := ring_nf) (∑ t ∈ A, conj (χ n t)) * h
  simp_rw [← hcoeff]
  rw [FiniteFourier.cyclicParseval]
  change (𝔼 t : ZMod M, ‖f t‖ ^ 2) = _
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [f, apply_ite (fun v : ℂ => ‖v‖ ^ 2), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / density A), norm_zero, zero_pow (by decide : 2 ≠ 0), ← sum_filter]
  rw [Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  unfold density
  field_simp


omit [NeZero M] in
private theorem profile_bounds (A : Finset (ZMod M)) (hA : A.Nonempty) (x : ZMod M) :
    0 ≤ profile A x ∧ profile A x ≤ 1 := by
  change 0 ≤ (𝔼 a ∈ A, sumsetIndicator A (x + a)) ∧ _ ≤ 1
  constructor
  · apply Finset.expect_nonneg
    intro a _
    unfold sumsetIndicator
    split <;> norm_num
  · rw [← Finset.expect_const hA (1 : ℝ)]
    exact Finset.expect_le_expect fun a _ => by unfold sumsetIndicator; split <;> norm_num

private theorem profile_fourier_mass (A : Finset (ZMod M)) (hA : A.Nonempty) :
    (∑ n : ZMod M, ‖cyclicFourier (fun y => (profile A y : ℂ)) n *
      conj (uniformCoefficient A n)‖) ≤ 1 / Real.sqrt (density A) := by
  let F := fun n : ZMod M => ‖cyclicFourier (fun y => (profile A y : ℂ)) n‖
  let G := fun n : ZMod M => ‖uniformCoefficient A n‖
  have hF : ∑ n, F n ^ 2 ≤ 1 := by
    change (∑ n, ‖cyclicFourier (fun y => (profile A y : ℂ)) n‖ ^ 2) ≤ 1
    rw [FiniteFourier.cyclicParseval]
    change (𝔼 y : ZMod M, ‖(profile A y : ℂ)‖ ^ 2) ≤ 1
    rw [← Fintype.expect_one (ι := ZMod M)]
    apply Finset.expect_le_expect
    intro y _
    obtain ⟨hy, hy'⟩ := profile_bounds A hA y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    nlinarith
  have hG : ∑ n, G n ^ 2 = 1 / density A := uniformCoefficient_parseval A hA
  simp only [norm_mul, Complex.norm_conj]
  change (∑ n, F n * G n) ≤ _
  calc
    _ ≤ Real.sqrt (∑ n, F n ^ 2) * Real.sqrt (∑ n, G n ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      rw [hG, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      exact mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr hF)

private theorem character_variation (n x : ZMod M) :
    ‖χ n x - 1‖ ≤ 8 * ‖ZMod.toAddCircle (n * x)‖ := by
  let u : ℝ := (n * x).val / M
  let v : ℝ := u - round u
  have hu : ZMod.toAddCircle (n * x) = (u : UnitAddCircle) := ZMod.toAddCircle_apply _
  have hv : (v : UnitAddCircle) = (u : UnitAddCircle) := by
    change (↑(u - (round u : ℝ)) : UnitAddCircle) = _
    rw [AddCircle.coe_sub]
    have h : (↑((round u : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [show ((round u : ℤ) : ℝ) = (round u : ℤ) • (1 : ℝ) by simp,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [h, sub_zero]
  have hχ : χ n x = ((AddCircle.toCircle (v : UnitAddCircle)) : ℂ) := by
    rw [hv, ← hu]
    rfl
  rw [hu, UnitAddCircle.norm_eq, hχ, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * v)
  have he : (2 * Real.pi / 1 * v : ℝ) * (Complex.I : ℂ) = Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  refine hb.trans ?_
  change ‖2 * Real.pi * v‖ ≤ 8 * |v|
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg v)

private theorem span_bohr_bound {S S' : Finset (ZMod M)} (hSS' : S ⊆ S') {ρ : ℝ}
    {x ℓ : ZMod M} (hx : x ∈ bohr S' ρ) (hℓ : ℓ ∈ S.addSpan) (hρ : 0 ≤ ρ) :
    ‖χ ℓ x - 1‖ ≤ 8 * (S'.card : ℝ) * ρ := by
  obtain ⟨ε, hε, rfl⟩ := Finset.mem_addSpan.mp hℓ
  have h : ‖ZMod.toAddCircle ((∑ a ∈ S, ε a • a) * x)‖ ≤ (S.card : ℝ) * ρ := by
    let f : ZMod M →+ UnitAddCircle := ZMod.toAddCircle.comp (AddMonoidHom.mulRight x)
    change ‖f (∑ a ∈ S, ε a • a)‖ ≤ _
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro a ha
    rw [map_zsmul]
    have H : ‖f a‖ ≤ ρ := hx a (hSS' ha)
    rcases hε a with he | he | he
    · simpa [he] using H
    · simpa [he] using hρ
    · simpa [he] using H
  refine (character_variation _ _).trans ?_
  have hs : (S.card : ℝ) ≤ S'.card := by exact_mod_cast card_le_card hSS'
  calc
    _ ≤ 8 * ((S.card : ℝ) * ρ) := by gcongr
    _ ≤ 8 * (S'.card : ℝ) * ρ := by rw [mul_assoc]; gcongr

private theorem exponent_tail {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) :
    (1 / 2 : ℝ) ^ exponent α ≤ Real.sqrt α / 32 := by
  have hl₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hla : Real.log α ≤ 0 := Real.log_nonpos ha.le ha₁
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hp : 20 * Real.log (4 / α) ≤ (exponent α : ℝ) := Nat.le_ceil _
  rw [Real.log_div (by norm_num) ha.ne', h4] at hp
  have hpow : (1 / 2 : ℝ) ^ exponent α ≤ α / 32 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      Real.log_div ha.ne' (by norm_num), h32]
    have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ Real.log 2 by linarith)
    have hc := mul_nonneg (show 0 ≤ 20 * (2 * Real.log 2 - Real.log α) by linarith)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith)
    nlinarith
  exact hpow.trans (div_le_div_of_nonneg_right
    (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha₁)])) (by norm_num))

private theorem rank_bound {C α δ : ℝ} (hC : 0 < C) (ha : 0 < α) (ha₁ : α ≤ 1)
    (hδ : α ^ sampleSize C α / 2 ≤ δ) :
    16 * Real.log (2 / δ) + 1 ≤ (16 * (C * 21 ^ 3 + 3) + 1) * (2 + Real.log (1 / α)) ^ 4 := by
  let L := 2 + Real.log (1 / α)
  have hL : 2 ≤ L := by
    have h := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using ha₁))
    dsimp [L]; linarith
  have hlog₄ : Real.log 4 ≤ 2 := by
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hp : (exponent α : ℝ) ≤ 21 * L := by
    have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
    have he : (exponent α : ℝ) < 20 * Real.log (4 / α) + 1 := Nat.ceil_lt_add_one
      (by positivity)
    rw [Real.log_div (by norm_num) ha.ne'] at he
    unfold L at hL ⊢
    rw [Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub] at hL ⊢
    linarith
  have hm : (sampleSize C α : ℝ) ≤ (C * 21 ^ 3 + 1) * L ^ 3 := by
    have he : (sampleSize C α : ℝ) < C * (exponent α : ℝ) * (exponent α : ℝ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc : C * (exponent α : ℝ) * (exponent α : ℝ) ^ 2 ≤ C * (21 * L) * (21 * L) ^ 2 := by
      gcongr
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have hh : C * (21 * L) * (21 * L) ^ 2 = (C * 21 ^ 3) * L ^ 3 := by ring
    linarith
  have hδpos : 0 < δ := (by positivity : 0 < α ^ sampleSize C α / 2).trans_le hδ
  have hlog : Real.log (2 / δ) ≤ Real.log (4 / α ^ sampleSize C α) := by
    apply Real.log_le_log (by positivity)
    calc
      2 / δ ≤ 2 / (α ^ sampleSize C α / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hδ
      _ = _ := by ring
  rw [Real.log_div (by norm_num) (pow_ne_zero _ ha.ne'), Real.log_pow] at hlog
  have hmul : (sampleSize C α : ℝ) * (-Real.log α) ≤ (C * 21 ^ 3 + 1) * L ^ 3 * L := by
    have hla : -Real.log α ≤ L := by
      unfold L
      rw [Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub]
      linarith
    have hnon : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos ha.le ha₁)
    gcongr
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
  nlinarith only [hlog, hlog₄, hmul, hL4]


omit [NeZero M] in
private theorem profile_average_zero (A : Finset (ZMod M)) (hA : A.Nonempty) :
    averageTranslate A (profile A) 0 = 1 := by
  change (𝔼 a ∈ A, profile A (0 + a)) = 1
  rw [← Finset.expect_const hA (1 : ℝ)]
  apply expect_congr rfl
  intro a ha
  change (𝔼 b ∈ A, sumsetIndicator A (0 + a + b)) = 1
  rw [← Finset.expect_const hA (1 : ℝ)]
  apply expect_congr rfl
  intro b hb
  simp [sumsetIndicator, Finset.add_mem_add ha hb]

omit [NeZero M] in
private theorem mem_sumset_of_average_pos (A : Finset (ZMod M)) (x : ZMod M)
    (h : 0 < averageTranslate A (profile A) x) : x ∈ A + A - (A + A) := by
  by_contra hn
  have hz : averageTranslate A (profile A) x = 0 := by
    change (𝔼 a ∈ A, 𝔼 b ∈ A, sumsetIndicator A (x + a + b)) = 0
    apply expect_eq_zero
    intro a ha
    apply expect_eq_zero
    intro b hb
    have hnot : x + a + b ∉ A + A := by
      intro hmem
      apply hn
      apply Finset.mem_sub.mpr
      exact ⟨x + a + b, hmem, a + b, Finset.add_mem_add ha hb, by abel⟩
    simp [sumsetIndicator, hnot]
  linarith

private theorem smoothed_profile_variation {A T S S' : Finset (ZMod M)} (hA : A.Nonempty)
    (hT : T.Nonempty) (hSS' : S ⊆ S')
    (hspan : ∀ n : ZMod M, 1 / 2 ≤ ‖uniformCoefficient T n‖ → n ∈ S.addSpan)
    {x : ZMod M} (hx : x ∈ bohr S' (radius (density A) S')) :
    |averageTranslate A (smooth T (profile A) (exponent (density A))) x -
      averageTranslate A (smooth T (profile A) (exponent (density A))) 0| ≤ 1 / 8 := by
  let α := density A
  let r := Real.sqrt α
  let p := exponent α
  let g := profile A
  let F := fun n : ZMod M => cyclicFourier (fun y => (g y : ℂ)) n * conj (uniformCoefficient A n)
  let w := uniformCoefficient T
  let b₁ := averageTranslate A (smooth T g p)
  have hα := density_pos hA
  have hr : 0 < r := Real.sqrt_pos.mpr hα
  have hcoeff (n : ZMod M) : ‖w n ^ p * (χ n x - 1)‖ ≤ r / 8 := by
    have hw : ‖w n‖ ≤ 1 := uniformCoefficient_norm_le_one T hT n
    have hwp : ‖w n‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
    rw [norm_mul, norm_pow]
    by_cases hn : (1 : ℝ) / 2 ≤ ‖w n‖
    · have hρ : 0 ≤ radius α S' := by unfold radius; positivity
      have hvar := span_bohr_bound hSS' hx (hspan n hn) hρ
      have hsmall : 8 * (S'.card : ℝ) * radius α S' ≤ r / 8 := by
        unfold radius
        change 8 * (S'.card : ℝ) * (r / (1000 * (1 + (S'.card : ℝ)))) ≤ r / 8
        have hd : (0 : ℝ) < 1000 * (1 + (S'.card : ℝ)) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hd]
        nlinarith [mul_nonneg hr.le (show (0 : ℝ) ≤ S'.card by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hwp).trans (hvar.trans hsmall)
    · have htwo : ‖χ n x - 1‖ ≤ 2 := by
        calc
          _ ≤ ‖χ n x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = _ := by simp [AddChar.norm_apply]; norm_num
      have htt : ‖w n‖ ^ p ≤ (1 / 2 : ℝ) ^ p := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hn) _
      calc
        _ ≤ (1 / 2 : ℝ) ^ p * 2 := mul_le_mul htt htwo (norm_nonneg _) (by positivity)
        _ ≤ r / 8 := by
          have hh := exponent_tail hα (density_le_one A)
          change (1 / 2 : ℝ) ^ p ≤ r / 32 at hh
          linarith
  change |b₁ x - b₁ 0| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  have hB (y : ZMod M) : (b₁ y : ℂ) = ∑ n : ZMod M, F n * w n ^ p * χ n y :=
    smooth_average_expansion A T g p y
  rw [hB, hB, ← sum_sub_distrib]
  simp only [AddChar.map_zero_eq_one, mul_assoc, ← mul_sub]
  calc
    _ ≤ ∑ n : ZMod M, ‖F n * (w n ^ p * (χ n x - 1))‖ := norm_sum_le _ _
    _ ≤ ∑ n : ZMod M, ‖F n‖ * (r / 8) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcoeff n) (norm_nonneg _)
    _ = (∑ n : ZMod M, ‖F n‖) * (r / 8) := (sum_mul ..).symm
    _ ≤ (1 / r) * (r / 8) := by
      gcongr
      exact profile_fourier_mass A hA
    _ = 1 / 8 := by field_simp

theorem bohrNeighborhood : bohrNeighborhoodStatement := by
  obtain ⟨C, hC, hperiods⟩ := InvPeriods.almostPeriods
  refine ⟨16 * (C * 21 ^ 3 + 3) + 1, by positivity, ?_⟩
  intro M _ A hA
  dsimp only
  let α := density A
  let p := exponent α
  let m := sampleSize C α
  let g := profile A
  have hα := density_pos hA
  obtain ⟨T, hT, hTsize, _, _, hclose⟩ := hperiods C le_rfl M A hA
  obtain ⟨S, hS, hspan⟩ := largeSpectrum M T hT
  let S' := insert 1 S
  have hSS' : S ⊆ S' := subset_insert _ _
  refine ⟨S', mem_insert_self _ _, ?_, ?_⟩
  · have hcard : (S'.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast card_insert_le (s := S) (a := (1 : ZMod M))
    have hd : α ^ m / 2 ≤ density T := by
      change α ^ m / 2 ≤ (T.card : ℝ) / M
      apply (le_div_iff₀ (modulus_pos M)).2
      calc
        _ = α ^ m * M / 2 := by ring
        _ ≤ _ := hTsize
    exact (hcard.trans (add_le_add_left hS 1)).trans (rank_bound hC hα (density_le_one A) hd)
  · intro x hx
    apply mem_sumset_of_average_pos
    let b := averageTranslate A g
    let b₁ := averageTranslate A (smooth T g p)
    have hvar : |b₁ x - b₁ 0| ≤ 1 / 8 := smoothed_profile_variation hA hT hSS' hspan hx
    have h₀ : b 0 = 1 := profile_average_zero A hA
    have hnear (y : ZMod M) : |b₁ y - b y| < 1 / 8 := (hclose y).1.trans_lt (hclose y).2
    change 0 < b x
    linarith [(abs_lt.mp (hnear 0)).1, (abs_lt.mp (hnear x)).2, (abs_le.mp hvar).1]

end
end LocalUniformity.InvBohr
