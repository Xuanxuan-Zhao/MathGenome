import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSparse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPositiveForm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.StirlingMoments
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPositiveForm
namespace OrdinaryV89.SexticSparse

open SexticPositiveForm
open LocalUniformity (archimedeanTwist)
open scoped BigOperators

private theorem prime_power_injective :
    Function.Injective (fun pa : Nat.Primes × ℕ+ => (pa.1 : ℕ) ^ (pa.2 : ℕ)) := by
  let e := (Equiv.prodCongr (Equiv.refl Nat.Primes) Equiv.pnatEquivNat).trans
    Nat.Primes.prodNatEquiv
  have he (pa : Nat.Primes × ℕ+) : (e pa : ℕ) = (pa.1 : ℕ) ^ (pa.2 : ℕ) := by
    change (pa.1 : ℕ) ^ (Equiv.pnatEquivNat pa.2 + 1) = _
    rw [show Equiv.pnatEquivNat pa.2 + 1 = (pa.2 : ℕ) from Nat.sub_add_cancel pa.2.pos]
  intro a b h
  exact e.injective (Subtype.ext (by simpa only [he] using h))

private theorem weight_majorant (m : ℕ) (pa : Nat.Primes × ℕ+) :
    0 ≤ primePowerWeight m pa ∧ primePowerWeight m pa ≤
      (2 : ℝ) ^ m * (((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
  let x : ℝ := (((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) : ℝ)
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact_mod_cast (show 1 ≤ (pa.1 : ℕ) ^ (pa.2 : ℕ) from
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ pa.1.prop.ne_zero))
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxlog := Real.log_nonneg hx
  have ha : (1 : ℝ) ≤ (pa.2 : ℕ) := by exact_mod_cast pa.2.pos
  have hbase : ((pa.1 : ℕ) : ℝ) ^ (2 * (pa.2 : ℕ)) = x ^ 2 := by
    rw [Nat.mul_comm 2, pow_mul]
    simp [x]
  unfold primePowerWeight
  change 0 ≤ Real.log x ^ m / _ ∧ Real.log x ^ m / _ ≤ _
  rw [hbase]
  have hden : 0 < (m.factorial : ℝ) * x ^ 2 := by positivity
  refine ⟨div_nonneg (pow_nonneg hxlog _) (by positivity), ?_⟩
  calc
    _ ≤ Real.log x ^ m / ((m.factorial : ℝ) * x ^ 2) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hxlog _) hden
      rw [mul_assoc]
      exact le_mul_of_one_le_left hden.le ha
    _ = 2 ^ m * ((Real.log x / 2) ^ m / (m.factorial : ℝ)) / x ^ 2 := by
      have hh : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [div_pow]
      field_simp
    _ ≤ 2 ^ m * Real.exp (Real.log x / 2) / x ^ 2 := by
      gcongr
      exact Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) m
    _ = 2 ^ m * x ^ (-3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hxpos,
        Real.rpow_ofNat, Real.rpow_def_of_pos hxpos, mul_div_assoc]
      rw [show Real.log x / 2 = Real.log x * (1 / 2) by ring]

private theorem twist_norm (v : ℝ) (n : ℕ) : ‖archimedeanTwist v n‖ = 1 := by
  rw [archimedeanTwist, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero]

private theorem positive_form_summable {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (m : ℕ) (d : Fin J → ℂ) :
    Summable (fun pa : Nat.Primes × ℕ+ => primePowerWeight m pa *
      ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
        archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2) := by
  have hs := ((Real.summable_nat_rpow (p := (-3 / 2 : ℝ))).2 (by norm_num))
    |>.comp_injective prime_power_injective
  refine ((hs.mul_left ((2 : ℝ) ^ m)).mul_right ((∑ j, ‖d j‖) ^ 2)).of_nonneg_of_le
    (fun pa => mul_nonneg (weight_majorant m pa).1 (sq_nonneg _)) (fun pa => ?_)
  have hnorm :
      ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
        archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ≤ ∑ j, ‖d j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, twist_norm, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) ((χ j).norm_le_one _)
  exact mul_le_mul (weight_majorant m pa).2
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))

private theorem twist_eq {p : ℕ} (hp : p.Prime) (v : ℝ) :
    archimedeanTwist v p = LocalUniformity.GramSpec.twist p v := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [LocalUniformity.GramSpec.twist, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
    show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← Complex.ofReal_log hp'.le, archimedeanTwist]
  congr 1
  ring

private theorem prime_band_le_positive_form {q J : ℕ} [NeZero q] (χ : Fin J → DirichletCharacter ℂ q)
    (t : Fin J → ℝ) (m : ℕ) (d : Fin J → ℂ) (P : ℝ) (left right : Bool)
    (w : ℝ) (hw : ∀ p : ℝ, P ≤ p → p ≤ 2 * P →
      w ≤ Real.log p ^ m / ((m.factorial : ℝ) * p ^ 2)) :
    w * (∑ p ∈ primeBand P left right,
      ‖∑ j, d j * χ j p * LocalUniformity.GramSpec.twist p (t j)‖ ^ 2) ≤
      positiveForm χ t m d := by
  classical
  let s := primeBand P left right
  have hp (p : ℕ) (h : p ∈ s) : p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
    have hh := Finset.mem_filter.mp h
    obtain ⟨hleft, hright⟩ := hh.2
    refine ⟨(Finset.mem_filter.mp hh.1).2, ?_, ?_⟩
    · cases left
      · exact le_of_lt hleft
      · exact hleft
    · cases right
      · exact le_of_lt hright
      · exact hright
  let e : {p // p ∈ s} ↪ Nat.Primes × ℕ+ :=
    ⟨fun p => (⟨p, (hp p p.prop).1⟩, 1),
      fun _ _ h => Subtype.ext (congrArg (fun pa : Nat.Primes × ℕ+ => (pa.1 : ℕ)) h)⟩
  let F : Nat.Primes × ℕ+ → ℝ := fun pa => primePowerWeight m pa *
    ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
      archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2
  have hterm (p : {p // p ∈ s}) :
      F (e p) = (Real.log (p : ℕ) ^ m / ((m.factorial : ℝ) * ((p : ℕ) : ℝ) ^ 2)) *
        ‖∑ j, d j * χ j (p : ℕ) * LocalUniformity.GramSpec.twist p (t j)‖ ^ 2 := by
    have he : e p = (⟨(p : ℕ), (hp p p.prop).1⟩, (1 : ℕ+)) := rfl
    rw [he]
    simp [F, primePowerWeight, LocalUniformity.characterSequence, twist_eq (hp p p.prop).1]
  calc
    _ = ∑ p ∈ s.attach, w *
        ‖∑ j, d j * χ j (p : ℕ) * LocalUniformity.GramSpec.twist p (t j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_attach s (fun p => w *
        ‖∑ j, d j * χ j p * LocalUniformity.GramSpec.twist p (t j)‖ ^ 2)).symm
    _ ≤ ∑ p ∈ s.attach, F (e p) := by
      apply Finset.sum_le_sum
      intro p _
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hw p (hp p p.prop).2.1 (hp p p.prop).2.2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_map]
      exact (positive_form_summable χ t m d).sum_le_tsum _ fun pa _ =>
        mul_nonneg (weight_majorant m pa).1 (sq_nonneg _)

private theorem finite_duality {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : ι → κ → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ d : ι → ℂ, (∑ p ∈ s, ‖∑ j, d j * A j p‖ ^ 2) ≤ K * ∑ j, ‖d j‖ ^ 2)
    (c : κ → ℂ) (hc : ∀ p ∈ s, ‖c p‖ ≤ 1) :
    (∑ j, ‖∑ p ∈ s, c p * A j p‖ ^ 2) ≤ K * s.card := by
  let y : ι → ℂ := fun j => ∑ p ∈ s, c p * A j p
  let b : κ → ℂ := fun p => ∑ j, star (y j) * A j p
  let S : ℝ := ∑ j, ‖y j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∑ p ∈ s, c p * b p = (S : ℂ) := by
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, star (y j) * y j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [S, Complex.ofReal_sum, Complex.sq_norm, Complex.star_def,
          Complex.normSq_eq_conj_mul_self]
  have hcs : S ^ 2 ≤ (∑ p ∈ s, ‖c p‖ ^ 2) * (∑ p ∈ s, ‖b p‖ ^ 2) := by
    have hnorm := norm_sum_le s (fun p => c p * b p)
    rw [hpair, Complex.norm_real, Real.norm_of_nonneg hS] at hnorm
    simp only [norm_mul] at hnorm
    exact (pow_le_pow_left₀ hS hnorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun p => ‖c p‖) (fun p => ‖b p‖))
  have hcoeff : (∑ p ∈ s, ‖c p‖ ^ 2) ≤ (s.card : ℝ) := by
    simpa using (Finset.sum_le_sum fun p hp =>
      pow_le_one₀ (norm_nonneg _) (hc p hp) (n := 2))
  have hb : (∑ p ∈ s, ‖b p‖ ^ 2) ≤ K * S := by
    simpa only [b, S, norm_star] using h (fun j => star (y j))
  change S ≤ _
  rcases hS.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · have hfull := hcs.trans (mul_le_mul hcoeff hb
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_comm K (s.card : ℝ),
      mul_assoc] using hfull : S * S ≤ K * (s.card : ℝ) * S) hpos

/-- The direct estimate is conditional on the prime-power positive form. -/
theorem sparse_mean_square_conditional (hform : SexticPositiveForm.Spec.positiveFormBound) :
    Spec.sparseMeanSquare := by
  obtain ⟨C, Xform, hC, hXform, hform⟩ := hform
  obtain ⟨w, Xweight, hw, _, hweight⟩ := StirlingMoments.primeWeightBound
  obtain ⟨a, _, Xcount, ha, _, _, hcount⟩ := PrimeCounts.dyadicPrimesAllEndpoints
  refine ⟨2 * (C / w / a), max Xform (max Xweight (max Xcount (Real.exp 2))),
    by positivity, hXform.trans (le_max_left _ _), ?_⟩
  intro P hP q J _ V χ t htwist hsparse left right c hc
  rw [max_le_iff, max_le_iff, max_le_iff] at hP
  obtain ⟨hPf, hPw, hPc, hPe⟩ := hP
  have hPpos : 0 < P := (Real.exp_pos _).trans_le hPe
  have hlog : 2 ≤ Real.log P := (Real.le_log_iff_exp_le hPpos).mpr hPe
  have hlogpos : 0 < Real.log P := by linarith
  let m := ⌊Real.log P⌋₊
  have hmone : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega : 0 < m)
  have hmle : (m : ℝ) ≤ Real.log P := Nat.floor_le hlogpos.le
  have hloglt : Real.log P < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmone
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hsm : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
  let s := primeBand P left right
  let M : ℝ := s.card
  let K : ℝ := C / w * (P / Real.sqrt m)
  let A : Fin J → ℕ → ℂ := fun j p => χ j p * LocalUniformity.GramSpec.twist p (t j)
  have hK : 0 ≤ K := by positivity
  have hM : a * (P / Real.log P) ≤ M := (hcount P hPc left right).1
  have hMpos : 0 < M := (mul_pos ha (div_pos hPpos hlogpos)).trans_le hM
  have hop (d : Fin J → ℂ) : (∑ p ∈ s, ‖∑ j, d j * A j p‖ ^ 2) ≤
      K * ∑ j, ‖d j‖ ^ 2 := by
    have hh := (prime_band_le_positive_form χ t m d P left right (w / (P * Real.sqrt m))
      (hweight P hPw)).trans (hform P hPf V χ t htwist hsparse d)
    have hdiv : 0 < w / (P * Real.sqrt m) := by positivity
    calc
      _ ≤ (C / (m : ℝ) * ∑ j, ‖d j‖ ^ 2) / (w / (P * Real.sqrt m)) :=
        (le_div_iff₀ hdiv).mpr (by
          simpa only [s, A, mul_assoc, mul_comm (w / (P * Real.sqrt m))] using hh)
      _ = _ := by
        dsimp only [K]
        field_simp
        rw [hsm]
        ring
  have hdual := finite_duality s A K hK hop c hc
  have hnormalize :
      (∑ j, ‖bandAverage P left right c (χ j) (t j)‖ ^ 2) =
        (∑ j, ‖∑ p ∈ s, c p * A j p‖ ^ 2) / M ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [bandAverage, bandSum, LocalUniformity.GramSpec.bandSum, norm_div,
      Complex.norm_natCast, div_pow, primeBandCard, M, s, A, mul_assoc]
  rw [hnormalize]
  calc
    _ ≤ (K * M) / M ^ 2 := div_le_div_of_nonneg_right hdual (sq_nonneg _)
    _ = K / M := by field_simp
    _ ≤ K / (a * (P / Real.log P)) :=
      div_le_div_of_nonneg_left hK (by positivity) hM
    _ = (C / w / a) * (Real.log P / Real.sqrt m) := by
      dsimp only [K]
      field_simp
    _ ≤ (C / w / a) * (2 * Real.sqrt (Real.log P)) := by
      gcongr
      calc
        Real.log P / Real.sqrt m ≤ (2 * (m : ℝ)) / Real.sqrt m := by
          gcongr
          linarith
        _ = 2 * Real.sqrt m := by field_simp; rw [hsm]
        _ ≤ 2 * Real.sqrt (Real.log P) := by gcongr
    _ = _ := by ring

end OrdinaryV89.SexticSparse

theorem _root_.«OrdinaryV89».«SexticSparse».«sparse_mean_square» : _root_.«OrdinaryV89».«SexticSparse».«Spec».«sparseMeanSquare» :=
  @_root_.«OrdinaryV89».«SexticSparse».«sparse_mean_square_conditional» (@_root_.«OrdinaryV89».«SexticPositiveForm».«positive_form_bound»)
