import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SeparateHigh
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalizedPrimes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalizedPrimes
open scoped BigOperators
open Filter Finset Real LocalUniformity
open DirichletCharacter

namespace OrdinaryV89.SeparateHigh

noncomputable section

private abbrev weight (U : ℝ) (p : ℕ) : ℝ :=
  gramCutoff ((p : ℝ) / U) * Real.log p

private theorem weight_nonneg (U : ℝ) (p : ℕ) : 0 ≤ weight U p :=
  mul_nonneg (gramCutoff_valid.2.2.2.1 _) (log_natCast_nonneg _)

private theorem weight_support {U : ℝ} (hU : 0 < U) {p : ℕ} (hp : weight U p ≠ 0) :
    U / 2 < (p : ℝ) ∧ (p : ℝ) < 3 * U := by
  have hΦ : gramCutoff ((p : ℝ) / U) ≠ 0 := fun h => hp (by simp [h])
  have h := gramCutoff_valid.2.2.1 (subset_tsupport _ hΦ)
  exact ⟨by linarith [(lt_div_iff₀ hU).mp h.1], (div_lt_iff₀ hU).mp h.2⟩

private theorem weight_le {U : ℝ} (hU : 3 ≤ U) {p : ℕ}
    (hp : p ∈ primesUpTo (3 * U)) :
    weight U p ≤ 6 * (U * Real.log U) / (p : ℝ) := by
  obtain ⟨hpp, hpU⟩ := (LocalUniformity.mem_primesUpTo _ _).mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have hU0 : 0 < U := by linarith
  have hlog : 0 ≤ Real.log U := log_nonneg (by linarith)
  have hlogp : Real.log p ≤ 2 * Real.log U := calc
    Real.log p ≤ Real.log (3 * U) := log_le_log hp0 hpU
    _ = Real.log 3 + Real.log U := log_mul (by norm_num) hU0.ne'
    _ ≤ 2 * Real.log U := by linarith [log_le_log (by norm_num : 0 < (3 : ℝ)) hU]
  have hcut : gramCutoff ((p : ℝ) / U) ≤ 1 := ContDiffBump.le_one _
  have hw : weight U p ≤ Real.log p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut (log_natCast_nonneg p)
  apply (le_div_iff₀ hp0).2
  calc
    weight U p * (p : ℝ) ≤ (2 * Real.log U) * (3 * U) :=
      mul_le_mul (hw.trans hlogp) hpU hp0.le (by positivity)
    _ = _ := by ring

private theorem untwisted_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, 3 ≤ U →
      c * U ≤ ∑ p ∈ primesUpTo (3 * U), weight U p := by
  obtain ⟨c, C, hc, _, hband⟩ := PrimeCounts.dyadicPrimesHalfOpen
  refine ⟨c, hc, fun U hU => ?_⟩
  have hU0 : 0 < U := by linarith
  have hlog : 0 < Real.log U := log_pos (by linarith)
  have hmem {p : ℕ} (hp : p ∈ primeBand U false true) :
      p.Prime ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U := (mem_primeBand _ _ _ _).mp hp
  calc
    c * U ≤ ((primeBand U false true).card : ℝ) * Real.log U := by
      have h := mul_le_mul_of_nonneg_right (hband U hU).1 hlog.le
      rwa [show c * (U / Real.log U) * Real.log U = c * U by field_simp] at h
    _ = ∑ _p ∈ primeBand U false true, Real.log U := by simp
    _ ≤ ∑ p ∈ primeBand U false true, weight U p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, hp1, hp2⟩ := hmem hp
      have hcut : 1 ≤ gramCutoff ((p : ℝ) / U) :=
        gramCutoff_valid.2.2.2.2 _ ⟨(le_div_iff₀ hU0).2 (by linarith),
          (div_le_iff₀ hU0).2 hp2⟩
      simpa only [one_mul] using mul_le_mul hcut (log_le_log hU0 hp1.le)
        hlog.le (gramCutoff_valid.2.2.2.1 _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro p hp
      obtain ⟨hpp, _, hp2⟩ := hmem hp
      exact (LocalUniformity.mem_primesUpTo _ _).mpr ⟨hpp, by linarith⟩)
      (fun p _ _ => weight_nonneg U p)

private abbrev loss {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℝ) (p : ℕ) : ℝ :=
  1 - (χ p * LocalUniformity.GramSpec.twist p w).re

private theorem loss_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℝ) {p : ℕ} (hp : p.Prime) : 0 ≤ loss χ w p := by
  have ht : ‖LocalUniformity.GramSpec.twist p w‖ = 1 := by
    rw [LocalUniformity.GramSpec.twist,
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.natCast_log, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, exp_zero]
  apply sub_nonneg.mpr
  calc
    _ ≤ ‖χ p * LocalUniformity.GramSpec.twist p w‖ := Complex.re_le_norm _
    _ ≤ 1 := by rw [norm_mul, ht, mul_one]; exact χ.norm_le_one _

private theorem weighted_loss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w U : ℝ) (hU : 3 ≤ U) (c : ℝ)
    (hu : c * U ≤ ∑ p ∈ primesUpTo (3 * U), weight U p)
    (hk : ‖primeKernel (fun x => (gramCutoff x : ℂ)) χ U w‖ / U ≤ c / 2) :
    (c / 2) * U ≤ ∑ p ∈ primesUpTo (3 * U), weight U p * loss χ w p := by
  have hK := primeKernel_finite _ (gramCutoff_to_kernel _ gramCutoff_valid) χ U w (by linarith)
  have hre : (primeKernel (fun x => (gramCutoff x : ℂ)) χ U w).re =
      ∑ p ∈ primesUpTo (3 * U), weight U p * (χ p * LocalUniformity.GramSpec.twist p w).re := by
    rw [hK, Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [mul_assoc ((gramCutoff _ : ℂ) * _), ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp only [loss, mul_sub, mul_one, sum_sub_distrib, ← hre]
  linarith [Complex.re_le_norm (primeKernel (fun x => (gramCutoff x : ℂ)) χ U w),
    (div_le_iff₀ (show 0 < U by linarith)).mp hk]

private def block (U : ℝ) : Finset ℕ :=
  (primesUpTo (3 * U)).filter (fun p => weight U p ≠ 0)

private theorem block_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w U c : ℝ) (hU : 3 ≤ U)
    (h : (c / 2) * U ≤ ∑ p ∈ primesUpTo (3 * U), weight U p * loss χ w p) :
    (c / 12) * (Real.log U)⁻¹ ≤ ∑ p ∈ block U, loss χ w p / (p : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hlog : 0 < Real.log U := log_pos (by linarith)
  have hs : (∑ p ∈ block U, weight U p * loss χ w p) =
      ∑ p ∈ primesUpTo (3 * U), weight U p * loss χ w p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    have hz : weight U p = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hp, hn⟩)
    simp [hz]
  calc
    (c / 12) * (Real.log U)⁻¹ = ((c / 2) * U) / (6 * (U * Real.log U)) := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0 < 6 * (U * Real.log U) by positivity)).mpr
      rw [sum_mul]
      rw [← hs] at h
      refine h.trans (sum_le_sum fun p hp => ?_)
      have hp' := (mem_filter.mp hp).1
      have hnon := loss_nonneg χ w ((LocalUniformity.mem_primesUpTo _ _).mp hp').1
      calc
        _ ≤ (6 * (U * Real.log U) / (p : ℝ)) * loss χ w p :=
          mul_le_mul_of_nonneg_right (weight_le hU hp') hnon
        _ = _ := by ring

private def scale (k : ℕ) : ℝ := 8 ^ k

private theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

private theorem scale_spacing {i j : ℕ} (h : i < j) : 8 * scale i ≤ scale j := by
  calc
    8 * scale i = scale (i + 1) := by simp [scale, pow_succ, mul_comm]
    _ ≤ scale j := pow_le_pow_right₀ (by norm_num) h

private theorem scale_log (k : ℕ) : Real.log (scale k) = (k : ℝ) * Real.log 8 :=
  log_pow _ _

private theorem sum_blocks {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w R X : ℝ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 3 * R ≤ scale k ∧ 3 * scale k ≤ X)
    (hR : 0 < R) :
    (∑ k ∈ s, ∑ p ∈ block (scale k), loss χ w p / (p : ℝ)) ≤
      ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)), loss χ w p / (p : ℝ) := by
  classical
  have hdisj : (s : Set ℕ).PairwiseDisjoint (fun k => block (scale k)) := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    apply disjoint_left.mpr
    intro p hpi hpj
    have hps := (weight_support (scale_pos _) (mem_filter.mp hpi).2).2
    have hpl := (weight_support (scale_pos _) (mem_filter.mp hpj).2).1
    linarith [scale_spacing hlt, scale_pos i]
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨k, hk, hpk⟩ := mem_biUnion.mp hp
    have hsp := weight_support (scale_pos _) (mem_filter.mp hpk).2
    have hprime := ((LocalUniformity.mem_primesUpTo _ _).mp (mem_filter.mp hpk).1).1
    exact mem_filter.mpr ⟨(LocalUniformity.mem_primesUpTo _ _).mpr
      ⟨hprime, hsp.2.le.trans (hs k hk).2⟩, by linarith [(hs k hk).1, hsp.1]⟩
  · intro p hp _
    have hprime := ((LocalUniformity.mem_primesUpTo _ _).mp (mem_filter.mp hp).1).1
    exact div_nonneg (loss_nonneg χ w hprime) (Nat.cast_nonneg _)

private theorem harmonic_lower {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Real.log (n : ℝ) - Real.log (m : ℝ) ≤ ∑ k ∈ Ico m n, (k : ℝ)⁻¹ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [sum_Ico_succ_top hmn]
    have hn : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le hmn
    have h := log_le_sub_one_of_pos (div_pos (show 0 < (n : ℝ) + 1 by positivity) hn)
    rw [log_div (by positivity : (n : ℝ) + 1 ≠ 0) hn.ne',
      show ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ by field_simp; ring] at h
    push_cast
    linarith

private theorem exp_dominates (b : ℝ) (hb : 0 < b) (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, K * t ^ n ≤ exp (t * b) := by
  have h := (tendsto_exp_mul_div_rpow_atTop (n : ℝ) b hb).eventually_ge_atTop K
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [rpow_natCast] at ht
  simpa only [mul_comm b t] using (le_div_iff₀ (pow_pos ht0 _)).mp ht

private theorem grid :
    ∀ᶠ t : ℝ in atTop,
      let m : ℕ := ⌈exp (t / 4)⌉₊
      let n : ℕ := ⌈exp (t / 2)⌉₊
      (∀ k ∈ Ico m n, 3 * exp (t ^ 2) ≤ scale k ∧ 3 * scale k ≤ exp (exp t)) ∧
      t / (8 * Real.log 8) ≤ ∑ k ∈ Ico m n, (Real.log (scale k))⁻¹ := by
  have hlog8 : 0 < Real.log 8 := log_pos (by norm_num)
  have hlow := exp_dominates (1 / 4) (by norm_num)
    ((Real.log 3 + 1) / Real.log 8) 2
  have hhigh : ∀ᶠ t : ℝ in atTop, Real.log 3 + Real.log 8 ≤ exp (t / 2) := by
    have ht : Tendsto (fun t : ℝ => exp (t / 2)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
    exact ht.eventually_ge_atTop _
  filter_upwards [hlow, hhigh, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (8 * Real.log 2)] with t hl hh ht ht'
  let m : ℕ := ⌈exp (t / 4)⌉₊
  let n : ℕ := ⌈exp (t / 2)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (exp_pos _)
  have hn : 0 < (n : ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmn : m ≤ n := Nat.ceil_mono (exp_le_exp.mpr (by linarith))
  have hex : 1 ≤ exp (t / 2) := one_le_exp (by linarith)
  have hex' : 1 ≤ exp (t / 4) := one_le_exp (by linarith)
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨hmk, hkn⟩ := mem_Ico.mp hk
    have hk₁ : exp (t / 4) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hmk)
    have hk₂ : (k : ℝ) < exp (t / 2) := Nat.lt_ceil.mp hkn
    have h₁ : Real.log 3 + t ^ 2 ≤ (k : ℝ) * Real.log 8 := calc
      _ ≤ (Real.log 3 + 1) * t ^ 2 := by
        nlinarith [mul_nonneg (log_nonneg (show (1 : ℝ) ≤ 3 by norm_num))
          (show 0 ≤ t ^ 2 - 1 by nlinarith)]
      _ ≤ exp (t / 4) * Real.log 8 := by
        have h := mul_le_mul_of_nonneg_right hl hlog8.le
        rw [show t * (1 / 4) = t / 4 by ring,
          show (Real.log 3 + 1) / Real.log 8 * t ^ 2 * Real.log 8 = (Real.log 3 + 1) * t ^ 2 by
            field_simp] at h
        exact h
      _ ≤ _ := mul_le_mul_of_nonneg_right hk₁ hlog8.le
    have h₂ : Real.log 3 + (k : ℝ) * Real.log 8 ≤ exp t := calc
      _ ≤ exp (t / 2) * (Real.log 3 + Real.log 8) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hex) (log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)),
          mul_le_mul_of_nonneg_right hk₂.le hlog8.le]
      _ ≤ exp (t / 2) * exp (t / 2) := mul_le_mul_of_nonneg_left hh (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
    constructor
    · calc
        3 * exp (t ^ 2) = exp (Real.log 3 + t ^ 2) := by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
        _ ≤ exp ((k : ℝ) * Real.log 8) := exp_le_exp.mpr h₁
        _ = scale k := by rw [← scale_log, exp_log (scale_pos k)]
    · calc
        3 * scale k = exp (Real.log 3 + (k : ℝ) * Real.log 8) := by
          rw [← scale_log, ← log_mul (by norm_num : (3 : ℝ) ≠ 0) (scale_pos k).ne',
            exp_log (mul_pos (by norm_num : (0 : ℝ) < 3) (scale_pos k))]
        _ ≤ _ := exp_le_exp.mpr h₂
  · have hmlog : Real.log (m : ℝ) ≤ t / 4 + Real.log 2 := calc
      _ ≤ Real.log (2 * exp (t / 4)) :=
        log_le_log hm' ((Nat.ceil_lt_add_one (exp_pos (t / 4)).le).le.trans (by linarith))
      _ = Real.log 2 + Real.log (exp (t / 4)) :=
        Real.log_mul (by norm_num) (exp_pos (t / 4)).ne'
      _ = _ := by rw [log_exp, add_comm]
    have hnlog : t / 2 ≤ Real.log (n : ℝ) := by
      simpa only [log_exp] using log_le_log (exp_pos (t / 2)) (Nat.le_ceil (exp (t / 2)))
    have hsum : t / 8 ≤ ∑ k ∈ Ico m n, (k : ℝ)⁻¹ := by
      linarith [harmonic_lower hm hmn]
    have heq : (∑ k ∈ Ico m n, (Real.log (scale k))⁻¹) =
        (∑ k ∈ Ico m n, (k : ℝ)⁻¹) / Real.log 8 := by
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      rw [scale_log, mul_inv, div_eq_mul_inv]
    rw [heq, show t / (8 * Real.log 8) = (t / 8) / Real.log 8 by ring]
    exact div_le_div_of_nonneg_right hsum hlog8.le

private abbrev modulus (a b : ModelPair) : ℕ := (a.xi.level : ℕ) * b.xi.level

private instance modulusNeZero (a b : ModelPair) : NeZero (modulus a b) :=
  ⟨mul_ne_zero a.xi.level.ne_zero b.xi.level.ne_zero⟩

private def quotientCharacter (a b : ModelPair) : DirichletCharacter ℂ (modulus a b) :=
  changeLevel (dvd_mul_right _ _) a.xi.character *
    (changeLevel (dvd_mul_left _ _) b.xi.character)⁻¹

private theorem modulus_le {X : ℝ} {a b : ModelPair}
    (ha : ModelSpec.AdmissiblePair X a) (hb : ModelSpec.AdmissiblePair X b) :
    (modulus a b : ℝ) ≤ modelCutoff X := by
  have ha' : (a.xi.level : ℝ) ≤ sqrt (modelCutoff X) := by
    simpa only [(isPrimitive_def _).mp a.xi.primitive] using ha.1
  have hb' : (b.xi.level : ℝ) ≤ sqrt (modelCutoff X) := by
    simpa only [(isPrimitive_def _).mp b.xi.primitive] using hb.1
  rw [Nat.cast_mul, ← sq_sqrt (show 0 ≤ modelCutoff X from (exp_pos _).le)]
  simpa only [sq] using mul_le_mul ha' hb' (Nat.cast_nonneg _) (sqrt_nonneg _)

private theorem quotient_apply (a b : ModelPair) {p : ℕ} (hp : p.Prime)
    (hq : (modulus a b : ℝ) < p) :
    quotientCharacter a b p =
      characterSequence a.xi.character p * star (characterSequence b.xi.character p) := by
  have hlt : modulus a b < p := by exact_mod_cast hq
  have hcp : p.Coprime (modulus a b) := Nat.coprime_of_lt_prime
    (NeZero.ne _) hlt hp
  let u := ZMod.unitOfCoprime p hcp
  have hu : (u : ZMod (modulus a b)) = p := ZMod.coe_unitOfCoprime _ _
  have hc₁ := changeLevel_eq_cast_of_dvd a.xi.character
    (dvd_mul_right (a.xi.level : ℕ) (b.xi.level : ℕ)) u
  have hc₂ := changeLevel_eq_cast_of_dvd b.xi.character
    (dvd_mul_left (b.xi.level : ℕ) (a.xi.level : ℕ)) u
  rw [hu, ZMod.cast_natCast (dvd_mul_right (a.xi.level : ℕ) (b.xi.level : ℕ))] at hc₁
  rw [hu, ZMod.cast_natCast (dvd_mul_left (b.xi.level : ℕ) (a.xi.level : ℕ))] at hc₂
  rw [quotientCharacter, MulChar.mul_apply, ← MulChar.star_apply', hc₁, hc₂]
  rfl

private theorem twist_eq {p : ℕ} (hp : p.Prime) (w : ℝ) :
    LocalUniformity.GramSpec.twist p w = archimedeanTwist w p := by
  rw [LocalUniformity.GramSpec.twist, archimedeanTwist,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero), ← Complex.natCast_log]
  congr 1
  ring

private theorem quotient_distance {X : ℝ} {a b : ModelPair}
    (ha : ModelSpec.AdmissiblePair X a) (hb : ModelSpec.AdmissiblePair X b) :
    (∑ p ∈ (primesUpTo X).filter (fun p : ℕ => modelCutoff X < (p : ℝ)),
      loss (quotientCharacter a b) (a.tau - b.tau) p / (p : ℝ)) =
      roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
        b.xi.character b.tau := by
  classical
  unfold roughDistanceSq
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpX, hRp⟩ := mem_filter.mp hp
  have hprime := ((LocalUniformity.mem_primesUpTo _ _).mp hpX).1
  have ht : archimedeanTwist (a.tau - b.tau) p =
      archimedeanTwist a.tau p * archimedeanTwist (-b.tau) p := by
    unfold archimedeanTwist
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [loss, quotient_apply a b hprime ((modulus_le ha hb).trans_lt hRp),
    twist_eq hprime, ht, LocalUniformity.characterTwist, conjugate, mul_left_comm,
    mul_assoc, mul_comm]

private theorem height_log_bound {X : ℝ} (hX : 0 < X) (hL : 1 ≤ modelLog X)
    (h10 : Real.log 10 ≤ modelLog X) (ht : 0 ≤ modelLogLog X)
    (htL : modelLogLog X ≤ modelLog X)
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ modelCutoff X)
    {w : ℝ} (hw : |w| ≤ 2 * modelHeight X) :
    Real.log (2 * (q : ℝ) * (3 + |w|)) ≤ 3 * (modelLog X) ^ 2 := by
  let L := modelLog X
  let t := modelLogLog X
  have he : modelHeight X = exp (L * t) := rpow_def_of_pos hX _
  have hh : 1 ≤ modelHeight X := by rw [he]; exact one_le_exp (by positivity)
  have hR : 0 < modelCutoff X := exp_pos _
  have ha : 0 < 2 * (q : ℝ) * (3 + |w|) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  calc
    _ ≤ Real.log (10 * modelCutoff X * modelHeight X) := by
      apply log_le_log ha
      calc
        _ ≤ (2 * modelCutoff X) * (5 * modelHeight X) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    _ = Real.log 10 + t ^ 2 + L * t := by
      calc
        _ = Real.log (10 * modelCutoff X) + Real.log (modelHeight X) :=
          Real.log_mul (mul_ne_zero (by norm_num) hR.ne') (zero_lt_one.trans_le hh).ne'
        _ = _ := by
          rw [Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) hR.ne', he]
          simp only [modelCutoff, t, log_exp]
    _ ≤ _ := by
      change Real.log 10 + t ^ 2 + L * t ≤ 3 * L ^ 2
      have htL' : t ≤ L := htL
      have hL' : 1 ≤ L := hL
      have ht' : 0 ≤ t := ht
      have h10' : Real.log 10 ≤ L := h10
      nlinarith [mul_nonneg (sub_nonneg.mpr htL') (show 0 ≤ L + t by linarith),
        mul_nonneg (sub_nonneg.mpr htL') (show 0 ≤ L by linarith),
        mul_nonneg (sub_nonneg.mpr hL') (show 0 ≤ L by linarith)]

private theorem kernel_small
    (hkernel : LocalizedPrimesSpec.localizedPrimeBoundStatement) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ U : ℝ, 3 ≤ U → modelCutoff X ≤ U →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ modelCutoff X →
      ∀ w : ℝ, |w| ≤ 2 * modelHeight X →
        exp (modelLog X ^ (1 / 3 : ℝ)) < |w| →
        ‖primeKernel (fun x => (gramCutoff x : ℂ)) χ U w‖ / U ≤ c / 2 := by
  classical
  obtain ⟨C, hC, hbound⟩ := hkernel _ (gramCutoff_to_kernel _ gramCutoff_valid) 1 le_rfl
  have hρ : 0 < 8 * rho0 := by norm_num [rho0]
  have htLog : Tendsto modelLog atTop atTop := tendsto_log_atTop
  have htLogLog : Tendsto modelLogLog atTop atTop := tendsto_log_atTop.comp htLog
  have hex := htLogLog.eventually (exp_dominates (1 / 3) (by norm_num) 1 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), htLog.eventually_ge_atTop
    (max 1 (max (Real.log 10) (8 * C / c))),
    ModelDefs.cutoff_eventually_gt (3 / (8 * rho0)), hex, htLogLog.eventually_ge_atTop 0]
    with X hX hlarge hcut hExp ht U hU hRU q hq0 χ hq w hw hw'
  have hL : 1 ≤ modelLog X := (le_max_left _ _).trans hlarge
  have hL0 : 0 < modelLog X := zero_lt_one.trans_le hL
  have h10 : Real.log 10 ≤ modelLog X := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hC' : 8 * C / c ≤ modelLog X := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have htL : modelLogLog X ≤ modelLog X := by
    exact (log_le_sub_one_of_pos hL0).trans (by linarith)
  have hwL : modelLog X ≤ |w| := calc
    modelLog X = exp (modelLogLog X) := (exp_log hL0).symm
    _ ≤ exp (modelLog X ^ (1 / 3 : ℝ)) := by
      apply exp_le_exp.mpr
      rw [rpow_def_of_pos hL0]
      simpa only [one_mul, pow_one, modelLogLog] using hExp
    _ ≤ |w| := hw'.le
  have hpow : U ^ (-(8 * rho0)) ≤ ((modelLog X) ^ 3)⁻¹ := calc
    _ ≤ ((modelLog X) ^ (3 / (8 * rho0))) ^ (-(8 * rho0)) :=
      rpow_le_rpow_of_nonpos (rpow_pos_of_pos hL0 _) (hcut.le.trans hRU) (by linarith)
    _ = _ := by
      rw [← rpow_mul hL0.le, show 3 / (8 * rho0) * (-(8 * rho0)) = -3 by
        rw [mul_neg, div_mul_cancel₀ _ hρ.ne'], rpow_neg hL0.le]
      norm_cast
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hk := hbound U (by linarith) χ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    χ.conductor_dvd_level χ.changeLevel_primitiveCharacter w
  have hfirst : (if (⟨χ.conductor, χ.primitiveCharacter⟩ :
      Σ j : ℕ, DirichletCharacter ℂ j) ∈ sexticExceptionalCharacters then (1 : ℝ) else 0) /
      (1 + |w|) ^ (1 : ℝ) ≤ (modelLog X)⁻¹ := by
    rw [rpow_one, ← one_div]
    apply div_le_div₀ zero_le_one (by split <;> norm_num) hL0
    linarith
  have hlog := height_log_bound hX hL h10 ht htL hq hw
  have hlognon : 0 ≤ Real.log (2 * (q : ℝ) * (3 + |w|)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    apply log_nonneg
    nlinarith [abs_nonneg w, mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) (abs_nonneg w)]
  have herr : U ^ (-(8 * rho0)) * Real.log (2 * (q : ℝ) * (3 + |w|)) ≤
      3 * (modelLog X)⁻¹ := calc
    _ ≤ ((modelLog X) ^ 3)⁻¹ * (3 * (modelLog X) ^ 2) :=
      mul_le_mul hpow hlog hlognon (by positivity)
    _ = _ := by field_simp
  calc
    _ ≤ _ := hk
    _ ≤ C * ((modelLog X)⁻¹ + 3 * (modelLog X)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst herr) hC.le
    _ = 4 * C / modelLog X := by ring
    _ ≤ c / 2 := (div_le_iff₀ hL0).mpr (by nlinarith [(div_le_iff₀ hc).mp hC'])

/-- Large separation follows from the localized kernel estimate, with its
primitive inducer allowed to be either exceptional character. -/
theorem separate_high_conditional (hkernel : LocalizedPrimesSpec.localizedPrimeBoundStatement) :
    SeparateHighSpec.separateHighStatement := by
  classical
  obtain ⟨c, hc, hu⟩ := untwisted_lower
  have hl8 : 0 < Real.log 8 := log_pos (by norm_num)
  refine ⟨c / (96 * Real.log 8), by positivity, ?_⟩
  have htLogLog : Tendsto modelLogLog atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [kernel_small hkernel hc, htLogLog.eventually grid,
    eventually_ge_atTop (exp 1)] with X hk hg hX a b ha hb hw
  let t := modelLogLog X
  let s := Ico ⌈exp (t / 4)⌉₊ ⌈exp (t / 2)⌉₊
  let R := modelCutoff X
  let χ := quotientCharacter a b
  let w := a.tau - b.tau
  have hR : 1 ≤ R := one_le_exp (sq_nonneg t)
  have hXeq : exp (exp t) = X := by
    have hX0 : 0 < X := (exp_pos _).trans_le hX
    have hL : 0 < modelLog X := by
      have := log_le_log (exp_pos 1) hX
      rw [log_exp] at this
      exact zero_lt_one.trans_le this
    change exp (exp (Real.log (modelLog X))) = X
    rw [exp_log hL]
    exact exp_log hX0
  have hs : ∀ k ∈ s, 3 * R ≤ scale k ∧ 3 * scale k ≤ X := by
    intro k hks
    obtain ⟨h₁, h₂⟩ := hg.1 k hks
    exact ⟨h₁, h₂.trans_eq hXeq⟩
  have hbnd : ∀ k ∈ s, (c / 12) * (Real.log (scale k))⁻¹ ≤
      ∑ p ∈ block (scale k), loss χ w p / (p : ℝ) := by
    intro k hks
    have hU : 3 ≤ scale k := by linarith [(hs k hks).1]
    have hk' := hk (scale k) hU (by linarith [(hs k hks).1]) χ (modulus_le ha hb)
      w (by linarith [abs_sub a.tau b.tau, ha.2, hb.2]) hw
    exact block_lower χ w _ c hU (weighted_loss χ w _ hU c (hu _ hU) hk')
  calc
    c / (96 * Real.log 8) * t = (c / 12) * (t / (8 * Real.log 8)) := by ring
    _ ≤ (c / 12) * (∑ k ∈ s, (Real.log (scale k))⁻¹) :=
      mul_le_mul_of_nonneg_left hg.2 (by positivity)
    _ ≤ ∑ k ∈ s, ∑ p ∈ block (scale k), loss χ w p / (p : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum hbnd
    _ ≤ ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)), loss χ w p / (p : ℝ) :=
      sum_blocks χ w R X s hs (by linarith)
    _ = _ := quotient_distance ha hb

end
end OrdinaryV89.SeparateHigh

theorem _root_.«OrdinaryV89».«SeparateHigh».«separate_high» : _root_.«OrdinaryV89».«SeparateHighSpec».«separateHighStatement» :=
  @_root_.«OrdinaryV89».«SeparateHigh».«separate_high_conditional» (@_root_.«OrdinaryV89».«LocalizedPrimes».«localized_prime_bound»)
