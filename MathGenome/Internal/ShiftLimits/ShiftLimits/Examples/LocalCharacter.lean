import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.LocalCharacter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletionAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeRaise
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology ENNReal

namespace ShiftLimits.LocalCharacter

open LocalCharacterSpec
open LocalUniformity (ShortInterval)
open LocalUniformity.CubeSpec
open LocalUniformity.BoxSpec (cyclicExtend)
open private groupGowers_mul_character norm_groupGowers_le_one cyclicExtend_oneBounded
  sum_cyclicExtend_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletionAverage
open private interval_cast_inj from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

noncomputable section

private theorem norm_twist (t : ℝ) (n : ℕ) : ‖twistValue t n‖ = 1 :=
  Circle.norm_coe _

private theorem twist_ne_zero (t : ℝ) (n : ℕ) : twistValue t n ≠ 0 := by
  intro h
  simpa [h] using norm_twist t n

private theorem twist_ratio (t : ℝ) (n j : ℕ) (hn : 0 < n) :
    ‖twistValue t (n + j) / twistValue t n - 1‖ ≤ |t| * ((j : ℝ) / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hjR : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  let x : ℝ := ((n : ℝ) + j) / n
  have hx1 : 1 ≤ x := by dsimp [x]; exact (le_div_iff₀ hnR).2 (by linarith)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hlog : Real.log x ≤ (j : ℝ) / n := by
    have h := Real.log_le_sub_one_of_pos hx
    convert h using 1
    dsimp [x]
    field_simp
    ring
  have hlogeq : Real.log x = Real.log ((n : ℝ) + j) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) hnR.ne'
  change ‖(Circle.exp (t * Real.log ((n + j : ℕ) : ℝ)) : ℂ) /
    (Circle.exp (t * Real.log (n : ℝ)) : ℂ) - 1‖ ≤ _
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_sub, Nat.cast_add]
  have he : ((↑(t * Real.log ((n : ℝ) + j)) : ℂ) * Complex.I -
      (↑(t * Real.log (n : ℝ)) : ℂ) * Complex.I) =
      Complex.I * (↑(t * Real.log x) : ℂ) := by
    rw [hlogeq]
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖t * Real.log x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |t| * Real.log x := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hx1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)

theorem twist_variation : twistVariation := by
  intro t n m j hn hj
  exact (twist_ratio t n j hn).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)) (abs_nonneg _))

variable {d : ℕ} [NeZero d]

private theorem norm_frequency (k x : ZMod d) : ‖frequency k x‖ = 1 := by
  change ‖ZMod.stdAddChar ((-k) * x)‖ = 1
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem dft_sum (χ : DirichletCharacter ℂ d) (k : ZMod d) :
    ZMod.dft (fun x ↦ χ x) k = ∑ x, χ x * frequency k x := by
  rw [ZMod.dft_apply]
  apply Finset.sum_congr rfl
  intro x _
  change ZMod.stdAddChar (-(x * k)) * χ x = χ x * ZMod.stdAddChar (-k * x)
  rw [neg_mul, mul_comm k x, mul_comm (χ x)]

theorem periodic_coefficient_exists : periodicCoefficientExists := by
  intro d _ χ
  by_contra! h
  have hdft : ZMod.dft (fun x ↦ χ x) = 0 := by
    ext k
    exact (div_eq_zero_iff.mp (h k)).resolve_right (by exact_mod_cast NeZero.ne d)
  have hz : (fun x ↦ χ x) = 0 := ZMod.dft.injective (hdft.trans (map_zero _).symm)
  have h1 : χ (1 : ZMod d) = 0 := congrFun hz (1 : ZMod d)
  exact one_ne_zero ((map_one χ).symm.trans h1)

private theorem norm_weight (χ : DirichletCharacter ℂ d) (k x : ZMod d) :
    ‖χ x * frequency k x‖ ≤ 1 := by
  rw [norm_mul, norm_frequency, mul_one]
  exact χ.norm_le_one x

private theorem periodic_error (χ : DirichletCharacter ℂ d) (k : ZMod d) (n m : ℕ) :
    ‖∑ j ∈ Finset.range m,
        (χ ((n + j : ℕ) : ZMod d) * frequency k ((n + j : ℕ) : ZMod d) -
        coefficient χ k)‖ ≤ 2 * (d : ℝ) := by
  let a (x : ZMod d) := χ x * frequency k x
  let c := coefficient χ k
  change ‖∑ j ∈ Finset.range m, (a ((n + j : ℕ) : ZMod d) - c)‖ ≤ _
  have hcs : (∑ x, a x) = (d : ℂ) * c := by
    rw [show c = (∑ x, a x) / (d : ℂ) from congrArg (· / (d : ℂ)) (dft_sum χ k)]
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]
  have hc : ‖c‖ ≤ 1 := by
    have hh := norm_sum_le Finset.univ a
    rw [hcs, norm_mul, Complex.norm_natCast] at hh
    have hle := hh.trans (Finset.sum_le_sum (g := fun _ : ZMod d ↦ (1 : ℝ))
      (fun x _ ↦ norm_weight χ k x))
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hle
    nlinarith [show 0 < (d : ℝ) by exact_mod_cast (NeZero.pos d)]
  have hfull : (∑ j ∈ Finset.range d, (a ((n + j : ℕ) : ZMod d) - c)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin d ≃ ZMod d := (ZMod.finEquiv d).toEquiv.trans (Equiv.addLeft (n : ZMod d))
    calc
      _ = ∑ x : ZMod d, (a x - c) := by
        apply Fintype.sum_equiv e
        intro j
        congr 2
        change ((n + (j : ℕ) : ℕ) : ZMod d) = (n : ZMod d) + ZMod.finEquiv d j
        rw [Nat.cast_add]
        congr 1
        apply ZMod.val_injective d
        rw [ZMod.val_cast_of_lt j.isLt]
        cases d with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ d => rfl
      _ = 0 := by rw [Finset.sum_sub_distrib, hcs]; simp [ZMod.card, nsmul_eq_mul]
  -- A full period contributes zero to the centered sum.
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < d
    · calc
        _ ≤ ∑ j ∈ Finset.range m, ‖a ((n + j : ℕ) : ZMod d) - c‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range m, (2 : ℝ) := Finset.sum_le_sum (fun j _ ↦ by
          linarith [norm_sub_le (a ((n + j : ℕ) : ZMod d)) c,
            norm_weight χ k ((n + j : ℕ) : ZMod d)])
        _ ≤ _ := by simp [nsmul_eq_mul]; exact_mod_cast (show m * 2 ≤ 2 * d by omega)
    · have hdm : d + (m - d) = m := Nat.add_sub_of_le (by omega)
      conv_lhs => rw [← hdm, Finset.sum_range_add, hfull, zero_add]
      have hshift (j : ℕ) : ((n + (d + j) : ℕ) : ZMod d) = ((n + j : ℕ) : ZMod d) := by
        push_cast
        simp
      simp only [hshift]
      exact ih (m - d) (by have := NeZero.pos d; omega)

theorem local_coefficient_estimate : localCoefficientEstimate := by
  intro d _ χ k t n m hn hm
  let c := coefficient χ k
  let u := twistValue t n
  let a (j : ℕ) := χ ((n + j : ℕ) : ZMod d) * frequency k ((n + j : ℕ) : ZMod d)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu : ‖u‖ = 1 := norm_twist t n
  let S := Finset.range m
  have ha (j : ℕ) : ‖a j‖ ≤ 1 := norm_weight χ k _
  have hdiff (j : ℕ) (hj : j ∈ S) :
      ‖twistValue t (n + j) - u‖ ≤ |t| * ((m : ℝ) / n) := by
    have he : (twistValue t (n + j) / u - 1) * u = twistValue t (n + j) - u := by
      rw [sub_mul, div_mul_cancel₀ _ (twist_ne_zero t n), one_mul]
    rw [← he, norm_mul, hu, mul_one]
    exact twist_variation t n m j hn (Finset.mem_range.mp hj)
  let T := ∑ j ∈ S, a j * (twistValue t (n + j) - u)
  let P := ∑ j ∈ S, (a j - c)
  have hT : ‖T‖ ≤ (m : ℝ) * (|t| * ((m : ℝ) / n)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ S, |t| * ((m : ℝ) / n) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, ← one_mul (|t| * ((m : ℝ) / n))]
        exact mul_le_mul (ha j) (hdiff j hj) (norm_nonneg _) zero_le_one
      _ = _ := by simp [S, nsmul_eq_mul]
  have hP : ‖P‖ ≤ 2 * (d : ℝ) := periodic_error χ k n m
  have he : localCoefficient (twistedCharacter χ t) k n m - u * c =
      (T + u * P) / (m : ℂ) := by
    unfold localCoefficient twistedCharacter
    change (∑ j ∈ S, χ ((n + j : ℕ) : ZMod d) * twistValue t (n + j) *
      frequency k ((n + j : ℕ) : ZMod d)) / (m : ℂ) - u * c = _
    rw [show ∑ j ∈ S, χ ((n + j : ℕ) : ZMod d) * twistValue t (n + j) *
        frequency k ((n + j : ℕ) : ZMod d) = ∑ j ∈ S, a j * twistValue t (n + j) by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      ring]
    dsimp only [T, P]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      show S.card = m by simp [S], nsmul_eq_mul]
    field_simp [hmC]
    ring
  have huc : ‖u * c‖ = ‖c‖ := by rw [norm_mul, hu, one_mul]
  calc
    _ = |‖localCoefficient (twistedCharacter χ t) k n m‖ - ‖u * c‖| := by rw [huc]
    _ ≤ ‖localCoefficient (twistedCharacter χ t) k n m - u * c‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := by
      rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ hmR]
      have hh := norm_add_le T (u * P)
      rw [norm_mul, hu, one_mul] at hh
      apply hh.trans ((add_le_add hT hP).trans_eq _)
      rw [add_mul, div_mul_cancel₀ _ hmR.ne']
      ring

open OrdinaryV89.AffineCubeTransferSpec (translatedBlock)

private theorem sum_translatedBlock (n m : ℕ) (f : ℤ → ℂ) :
    (∑ x ∈ (translatedBlock n m).integers, f x) =
      ∑ j ∈ Finset.range m, f ((n : ℤ) + j) := by
  rw [OrdinaryV89.AffineCubeTransfer.translatedBlockIntegers]
  let e : ℕ ↪ ℤ := ⟨fun j ↦ (n : ℤ) + j, fun i j h ↦ by simpa using h⟩
  have he : (Finset.range m).map e = Finset.Ico (n : ℤ) ((n : ℤ) + m) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Ico]
    change (∃ j : ℕ, j < m ∧ (n : ℤ) + j = x) ↔ _
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hl, hr⟩
      exact ⟨(x - n).toNat, by omega, by omega⟩
  rw [← he, Finset.sum_map]
  rfl

theorem fourier_bound_by_u2 : fourierBoundByU2 := by
  intro d _ b k n m hn hm
  let I := translatedBlock n m
  -- Taking a multiple of d lets the same frequency descend to the larger cyclic group.
  let M := d * (8 * m / d) + d
  have hdecomp := Nat.mod_add_div (8 * m) d
  have hrem := Nat.mod_lt (8 * m) (NeZero.pos d)
  have hlarge : 8 * m < M := by dsimp [M]; omega
  have hsmall : M ≤ 8 * m + d := by dsimp [M]; omega
  have hdvd : d ∣ M := dvd_add (dvd_mul_right _ _) (dvd_refl _)
  let : NeZero M := ⟨by omega⟩
  have hcard : I.integers.card = m := OrdinaryV89.AffineCubeTransfer.translatedBlockCard _ _
  have hM : 2 * I.integers.card < M := by rw [hcard]; omega
  let bZ := OrdinaryV89.zeroExtend b
  let F := cyclicExtend M I.integers bZ
  let e : AddChar (ZMod M) ℂ :=
    (frequency k).compAddMonoidHom (ZMod.castHom hdvd (ZMod d)).toAddMonoidHom
  have he (x : ℤ) : e (x : ZMod M) = frequency k (x : ZMod d) := by
    change frequency k (ZMod.castHom hdvd (ZMod d) (x : ZMod M)) = _
    rw [map_intCast]
  have hsum : (∑ x : ZMod M, F x * e x) =
      ∑ j ∈ Finset.range m, b (n + j) * frequency k ((n + j : ℕ) : ZMod d) := by
    rw [sum_cyclicExtend_mul, sum_translatedBlock]
    apply Finset.sum_congr rfl
    intro j _
    rw [he, Int.cast_add, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add]
    change (if 0 < (n : ℤ) + j then b ((n : ℤ) + j).toNat else 0) * _ = _
    rw [ite_eq_left (by omega), show ((n : ℤ) + j).toNat = n + j by omega, Nat.cast_add]
  have havg : ‖(∑ x : ZMod M, F x * e x) / (M : ℂ)‖ ≤ groupGowers 2 F := by
    have h := OrdinaryV89.AffineCubeRaise.groupGowersMonotone
      (fun x ↦ F x * e x) (r := 1) (j := 2) (by omega) (by omega)
    rw [LocalUniformity.CubeK.gowersOne, groupGowers_mul_character (by omega) F e] at h
    simpa [LocalUniformity.finiteAverage, Finset.expect_eq_sum_div_card, ZMod.card] using h
  have hnonempty : I.integers.Nonempty := Finset.card_pos.mp (hcard ▸ hm)
  have hfactor : groupGowers 2 (cyclicExtend M I.integers (fun _ ↦ 1)) ≤ 1 := by
    apply norm_groupGowers_le_one _ (by omega)
    apply cyclicExtend_oneBounded I.integers _ (interval_cast_inj I hM)
    intro x _
    simp
  have hnorm := LocalUniformity.Box.intervalGowers_cyclicExtend I bZ (by decide : 0 < 2)
      hnonempty hM
  have hI : intervalGowers 2 I bZ = OrdinaryV89.A 2 m b n := by
    apply OrdinaryV89.CubeIntervals.unitCell 2 m b n ((n : ℝ) - 1) hn le_rfl
    linarith
  have hnon : 0 ≤ intervalGowers 2 I bZ := Real.rpow_nonneg
    (LocalUniformity.Box.intervalCube_nonneg I bZ (by decide : 0 < 2)).2 _
  have hbound : ‖(∑ x : ZMod M, F x * e x) / (M : ℂ)‖ ≤ OrdinaryV89.A 2 m b n := by
    apply havg.trans
    change groupGowers 2 (cyclicExtend M I.integers bZ) ≤ _
    rw [hnorm, ← hI]
    exact mul_le_of_le_one_left hnon hfactor
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [hsum, norm_div, Complex.norm_natCast, div_le_iff₀ hMR] at hbound
  unfold localCoefficient
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hmR]
  have hMR' : (M : ℝ) ≤ (8 + (d : ℝ)) * m := by
    have hs : (M : ℝ) ≤ 8 * (m : ℝ) + d := by exact_mod_cast hsmall
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hm1)]
  calc
    _ ≤ OrdinaryV89.A 2 m b n * (M : ℝ) := hbound
    _ ≤ OrdinaryV89.A 2 m b n * ((8 + (d : ℝ)) * m) :=
      mul_le_mul_of_nonneg_left hMR' (hI ▸ hnon)
    _ = _ := by ring

theorem local_u2_lower_bound : localU2LowerBound := by
  intro d _ χ t
  obtain ⟨k, hk⟩ := periodic_coefficient_exists χ
  let δ := ‖coefficient χ k‖
  have hδ : 0 < δ := norm_pos_iff.mpr hk
  let C : ℝ := 8 + d
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ / 2 / C, by positivity, ?_⟩
  intro n m hn hm hmTop hratio
  have herr : Tendsto (fun i ↦ 2 * (d : ℝ) / m i + |t| * ((m i : ℝ) / n i)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ))).comp hmTop).add
      (tendsto_const_nhds (x := |t|) |>.mul hratio)
  filter_upwards [(tendsto_order.mp herr).2 (δ / 2) (by positivity)] with i hi
  have hdiff := (neg_le_abs (‖localCoefficient (twistedCharacter χ t) k (n i) (m i)‖ - δ)).trans
    (local_coefficient_estimate χ k t (n i) (m i) (hn i) (hm i))
  apply (div_le_iff₀ hC).2
  rw [mul_comm _ C]
  exact (show δ / 2 ≤ ‖localCoefficient (twistedCharacter χ t) k (n i) (m i)‖ by
    linarith only [hi, hdiff]).trans (fourier_bound_by_u2 _ k _ _ (hn i) (hm i))

private theorem finite_entropy_zero {X : Type*} [Fintype X] [Nonempty X] [UniformSpace X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  classical
  open Dynamics in
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (coverEntropy_nonneg _ Set.univ_nonempty)
  have hcover (j : ℕ) : IsDynCoverOf T Set.univ U j (Finset.univ : Finset X) := by
    intro x _
    exact ⟨x, by simp, mem_dynEntourage.mpr (fun _ _ ↦ refl_mem_uniformity hU)⟩
  have hbound (j : ℕ) : (coverMincard T Set.univ U j).toENNReal ≤ (Fintype.card X : ℝ≥0∞) := by
    simpa using ENat.toENNReal_mono ((hcover j).coverMincard_le_card)
  exact (ExpGrowth.expGrowthSup_monotone hbound).trans_eq
    (ExpGrowth.expGrowthSup_const (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

theorem periodic_witness : periodicWitness := by
  intro d _ χ
  refine ⟨Set.toFinite _ |>.isCompact, continuous_of_discreteTopology,
    continuous_of_discreteTopology, ?_, ?_, ?_⟩
  · intro n
    have hiter (j : ℕ) : (rotation (d := d))^[j] 0 = (j : ZMod d) := by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih, rotation, Nat.cast_succ]
    rw [hiter]
  · intro n
    simp [Nat.cast_add]
  · exact @finite_entropy_zero (ZMod d) inferInstance inferInstance ⊥ rotation

end

end ShiftLimits.LocalCharacter
