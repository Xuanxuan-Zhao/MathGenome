import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.Ring.GeomSum

noncomputable section

open MeasureTheory Finset
open LocalUniformity (primesUpTo)
open Complex (I)
open scoped ArithmeticFunction

namespace ArithmeticShiftLaws.EulerMeans

abbrev positivePower := EulerMeansSpec.positivePower
abbrev eulerProduct := EulerMeansSpec.eulerProduct
abbrev IsWindow := EulerMeansSpec.IsWindow
abbrev logWindow := EulerMeansSpec.logWindow
abbrev truncatedMean := EulerMeansSpec.truncatedMean

theorem exists_window : EulerMeansSpec.exists_windowStatement := by
  intro δ hδ _
  let L (x : ℝ) := (x - δ / 2) / (δ / 2)
  let R (x : ℝ) := (1 + δ - x) / δ
  let w (x : ℝ) := Real.smoothTransition (L x) * Real.smoothTransition (R x)
  have hL : ContDiff ℝ 2 L := by dsimp [L]; fun_prop
  have hR : ContDiff ℝ 2 R := by dsimp [R]; fun_prop
  have hd : 0 < δ / 2 := by positivity
  refine ⟨w, (Real.smoothTransition.contDiff.comp hL).mul
    (Real.smoothTransition.contDiff.comp hR), ?_, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one (R x))⟩
  · intro x hx
    change w x ≠ 0 at hx
    constructor
    · by_contra! h
      apply hx
      change Real.smoothTransition (L x) * Real.smoothTransition (R x) = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hd.le : L x ≤ 0), zero_mul]
    · by_contra! h
      apply hx
      change Real.smoothTransition (L x) * Real.smoothTransition (R x) = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hδ.le : R x ≤ 0), mul_zero]
  · intro x hx
    change w x = 1
    have hl : 1 ≤ L x := (le_div_iff₀ hd).2 (by linarith [hx.1])
    have hr : 1 ≤ R x := (le_div_iff₀ hδ).2 (by linarith [hx.2])
    simp [w, Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hr]

private theorem logWindow_regular {δ : ℝ} {w : ℝ → ℝ} (hδ : 0 < δ) (hw : IsWindow δ w) :
    HasCompactSupport (logWindow w) ∧ ContDiff ℝ 2 (logWindow w) := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (Real.log (δ / 2)) (Real.log (1 + δ))) isCompact_Icc ?_, ?_⟩
  · intro u hu
    have hwu : w (Real.exp u) ≠ 0 := by
      intro h
      exact hu (by simp [logWindow, EulerMeansSpec.logWindow, h])
    have hx := hw.2.2.1 hwu
    exact ⟨(Real.log_le_iff_le_exp (by positivity)).2 hx.1,
      (Real.le_log_iff_exp_le (by positivity)).2 hx.2⟩
  · exact Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.mul (hw.1.comp Real.contDiff_exp))

private theorem mem_primes {N p : ℕ} :
    p ∈ primesUpTo (N : ℝ) ↔ p.Prime ∧ p ≤ N := by
  simp only [primesUpTo, Nat.floor_natCast, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

private def cutoffProduct (N : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo (N : ℝ), p ^ Nat.log p N

private theorem cutoffProduct_pos (N : ℕ) : 0 < cutoffProduct N :=
  Finset.prod_pos fun _ hp => pow_pos (mem_primes.mp hp).1.pos _

private theorem cutoffProduct_factorization (N p : ℕ) :
    (cutoffProduct N).factorization p = if p ∈ primesUpTo (N : ℝ) then Nat.log p N else 0 := by
  rw [cutoffProduct, Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (mem_primes.mp hq).1.ne_zero)]
  calc
    _ = ∑ q ∈ primesUpTo (N : ℝ), if q = p then Nat.log q N else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(mem_primes.mp hq).1.factorization_pow]
      by_cases he : q = p
      · subst q
        simp
      · simp [he, Ne.symm he]
    _ = _ := by simp

private theorem prefix_dvd_cutoffProduct {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    n ∣ cutoffProduct N := by
  have hn' := Finset.mem_Icc.mp hn
  apply (Nat.factorization_le_iff_dvd (by omega) (cutoffProduct_pos N).ne').mp
  intro p
  by_cases hp : p ∈ n.primeFactors
  · have hprime := Nat.prime_of_mem_primeFactors hp
    have hpN := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn'.2
    rw [cutoffProduct_factorization N p, ite_eq_left (mem_primes.mpr ⟨hprime, hpN⟩)]
    exact Nat.le_log_of_pow_le hprime.one_lt
      ((Nat.le_of_dvd (by omega) ((hprime.pow_dvd_iff_le_factorization (by omega)).2 le_rfl)).trans hn'.2)
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]

private theorem positivePower_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : ℂ) :
    positivePower (m * n) z = positivePower m z * positivePower n z := by
  simp only [positivePower, EulerMeansSpec.positivePower, Nat.cast_mul,
    Real.log_mul (by positivity : (m : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0),
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem positivePower_pow (p k : ℕ) (s : ℂ) :
    positivePower (p ^ k) (-s) = positivePower p (-(k : ℂ) * s) := by
  simp only [positivePower, EulerMeansSpec.positivePower, Nat.cast_pow, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

private def weightedPhase (v : Phase) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (v n : ℂ) * positivePower n (-s), ite_eq_left rfl⟩

private theorem weightedPhase_apply (v : Phase) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    weightedPhase v s n = (v n : ℂ) * positivePower n (-s) := ite_eq_right hn

private theorem weightedPhase_mul (v : Phase) (hv : IsMultiplicative v) (s : ℂ) :
    (weightedPhase v s).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [weightedPhase_apply v s Nat.one_ne_zero, hv.1]
    simp [positivePower, EulerMeansSpec.positivePower]
  · intro m n h
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [weightedPhase_apply v s (Nat.mul_ne_zero hm hn),
      weightedPhase_apply v s hm, weightedPhase_apply v s hn,
      hv.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h,
      Circle.coe_mul, positivePower_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
    ring

private theorem sum_range_zero_add {A : Type*} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    (∑ i ∈ range (k + 1), f i) = f 0 + ∑ i ∈ Icc 1 k, f i := by
  rw [Finset.sum_range_eq_add_Ico f (Nat.succ_pos k)]
  exact congrArg (f 0 + ·) (congrArg (fun s : Finset ℕ => ∑ i ∈ s, f i)
    (Finset.Ico_add_one_right_eq_Icc (a := 1) (b := k)))

private theorem expand_eulerProduct (N : ℕ) (v : Phase) (hv : IsMultiplicative v) (s : ℂ) :
    eulerProduct N v s =
      ∑ n ∈ (cutoffProduct N).divisors, (v n : ℂ) * positivePower n (-s) := by
  let f := weightedPhase v s
  let F : ArithmeticFunction ℂ := f * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  have hf : f.IsMultiplicative := weightedPhase_mul v hv s
  have hF : F.IsMultiplicative := hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hfac (m : ℕ) : F m = ∑ n ∈ m.divisors, f n :=
    ArithmeticFunction.coe_mul_zeta_apply
  calc
    eulerProduct N v s = ∏ p ∈ primesUpTo (N : ℝ), F (p ^ Nat.log p N) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := (mem_primes.mp hp).1
      rw [hfac, Nat.sum_divisors_prime_pow hprime, sum_range_zero_add]
      change 1 + _ = f (p ^ 0) + _
      rw [pow_zero, hf.map_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show f (p ^ k) = _ from weightedPhase_apply v s (pow_ne_zero _ hprime.ne_zero),
        positivePower_pow]
    _ = F (cutoffProduct N) := by
      rw [cutoffProduct, hF.map_prod]
      intro p hp q hq hpq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (mem_primes.mp hp).1
        (mem_primes.mp hq).1).2 hpq)
    _ = _ := by
      rw [hfac]
      exact Finset.sum_congr rfl (fun _ hn => weightedPhase_apply v s (Nat.pos_of_mem_divisors hn).ne')

private theorem norm_positivePower_twist (N : ℕ) (t : ℝ) :
    ‖positivePower N (-I * t)‖ = 1 := by
  rw [positivePower, EulerMeansSpec.positivePower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  simp

private theorem norm_positivePower_line {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖positivePower p (-(1 - I * t))‖ = (p : ℝ)⁻¹ := by
  rw [positivePower, EulerMeansSpec.positivePower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.neg_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im]
  rw [show Real.log (p : ℝ) * -(1 - (0 - 1 * 0)) = -Real.log (p : ℝ) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]

private theorem geom_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ range (k + 1), ((p : ℝ)⁻¹) ^ i) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hr : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt
  rw [one_div, ← one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ (sub_pos.mpr hr), geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

private theorem norm_eulerProduct (N : ℕ) (v : Phase) (t : ℝ) :
    ‖eulerProduct N v (1 - I * t)‖ ≤
      ∏ p ∈ primesUpTo (N : ℝ), (1 - 1 / (p : ℝ))⁻¹ := by
  rw [eulerProduct, EulerMeansSpec.eulerProduct, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hprime := (mem_primes.mp hp).1
  calc
    _ ≤ 1 + ∑ k ∈ Icc 1 (Nat.log p N), ((p : ℝ)⁻¹) ^ k := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      apply add_le_add_right
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]
      change ‖positivePower p _‖ ≤ _
      rw [← positivePower_pow,
        norm_positivePower_line (pow_pos hprime.pos _), Nat.cast_pow, inv_pow]
    _ = ∑ k ∈ range (Nat.log p N + 1), ((p : ℝ)⁻¹) ^ k := by
      rw [sum_range_zero_add, pow_zero]
    _ ≤ _ := geom_bound hprime _

private theorem log_two_mul_pos {N : ℕ} (hN : 0 < N) :
    0 < Real.log (2 * (N : ℝ)) := by
  apply Real.log_pos
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private theorem eulerProduct_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (v : Phase) (t : ℝ),
      ‖eulerProduct N v (1 - I * t)‖ ≤ C * Real.log (2 * (N : ℝ)) := by
  obtain ⟨_, C, _, hC, hprod⟩ := PrimeEstimates.primeProduct
  refine ⟨C + 2 / Real.log 2, by positivity, fun N hN v t => ?_⟩
  refine (norm_eulerProduct N v t).trans ?_
  by_cases hN3 : 3 ≤ N
  · have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N)
      (by linarith : (N : ℝ) ≤ 2 * N)
    calc
      _ ≤ C * Real.log (N : ℝ) := (hprod _ hN3').2
      _ ≤ C * Real.log (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hlog hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (log_two_mul_pos hN).le
  · have he : N = 1 ∨ N = 2 := by omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log 2 ≤ Real.log (2 * (N : ℝ)) := by
      apply Real.log_le_log (by norm_num)
      have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hb : (2 : ℝ) ≤ (C + 2 / Real.log 2) * Real.log (2 * (N : ℝ)) := by
      calc
        _ = (2 / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (2 / Real.log 2) * Real.log (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (log_two_mul_pos hN).le
    refine le_trans ?_ hb
    have h1 : primesUpTo (1 : ℝ) = ∅ := by
      rw [← Nat.cast_one (R := ℝ)]
      rw [primesUpTo, Nat.floor_natCast]
      decide
    have h2 : primesUpTo (2 : ℝ) = {2} := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
      rw [primesUpTo, Nat.floor_natCast]
      decide
    rcases he with rfl | rfl <;> norm_num [h1, h2]

private def spectrum (N : ℕ) (v : Phase) (w : ℝ → ℝ) (t : ℝ) : ℂ :=
  RealFourier.transformNeg (logWindow w) t *
    positivePower N (-I * t) * eulerProduct N v (1 - I * t)

private theorem integrable_fourier {w : ℝ → ℝ} (hs : HasCompactSupport (logWindow w))
    (hc : ContDiff ℝ 2 (logWindow w)) :
    Integrable (RealFourier.transformNeg (logWindow w)) := by
  change Integrable (fun t => RealFourier.transformNeg (logWindow w) t)
  simpa only [RealFourier.transform_neg, neg_one_mul] using
    (RealFourier.integrable_transform _ hs hc).comp_mul_left' (R := -1) (by norm_num)

private theorem positivePower_mellin {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (t : ℝ) :
    positivePower N (-I * t) * positivePower n (-(1 - I * t)) =
      ((n : ℂ)⁻¹) * Complex.exp (I * t * (Real.log ((n : ℝ) / N) : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hNR : 0 < (N : ℝ) := by positivity
  have he : Complex.exp (-(Real.log (n : ℝ) : ℂ)) = (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hnR]
    push_cast
    rfl
  rw [positivePower, EulerMeansSpec.positivePower, EulerMeansSpec.positivePower,
    ← Complex.exp_add, ← he, ← Complex.exp_add, Real.log_div hnR.ne' hNR.ne', Complex.ofReal_sub]
  congr 1
  ring

private def smoothedMean (N : ℕ) (v : Phase) (w : ℝ → ℝ) : ℂ :=
  (∑ n ∈ (cutoffProduct N).divisors, (v n : ℂ) * (w ((n : ℝ) / N) : ℂ)) / (N : ℂ)

private theorem full_inversion {N : ℕ} (hN : 0 < N) {v : Phase} (hv : IsMultiplicative v)
    {w : ℝ → ℝ} (hs : HasCompactSupport (logWindow w)) (hc : ContDiff ℝ 2 (logWindow w)) :
    smoothedMean N v w = (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, spectrum N v w t := by
  let D := (cutoffProduct N).divisors
  let f := RealFourier.transformNeg (logWindow w)
  let K (n : ℕ) (t : ℝ) := Complex.exp (I * t * (Real.log ((n : ℝ) / N) : ℝ))
  let a (n : ℕ) := (v n : ℂ) * (n : ℂ)⁻¹
  have hspectrum (t : ℝ) : spectrum N v w t = ∑ n ∈ D, a n * (f t * K n t) := by
    unfold spectrum
    rw [expand_eulerProduct N v hv, mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [a, K, f]
    calc
      _ = (v n : ℂ) * RealFourier.transformNeg (logWindow w) t *
          (positivePower N (-I * t) * positivePower n (-(1 - I * t))) := by ring
      _ = _ := by rw [positivePower_mellin hN (Nat.pos_of_mem_divisors hn)]; ring
  have hi (n : ℕ) : Integrable (fun t => f t * K n t) := by
    have hK : Continuous (K n) := by dsimp [K]; fun_prop
    refine (integrable_fourier hs hc).mul_bdd hK.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun t => ?_)
    have he : I * (t : ℂ) * (Real.log ((n : ℝ) / N) : ℝ) =
        ((t * Real.log ((n : ℝ) / N) : ℝ) : ℂ) * I := by push_cast; ring
    exact le_of_eq (by dsimp [K]; rw [he, Complex.norm_exp_ofReal_mul_I])
  simp_rw [hspectrum]
  rw [integral_finsetSum D (fun n _ => (hi n).const_mul (a n)), mul_sum]
  simp_rw [integral_const_mul, ← mul_left_comm (a _)]
  rw [smoothedMean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hinv := RealFourier.inversionNeg (logWindow w) hs hc (Real.log ((n : ℝ) / N))
  change logWindow w _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f t * K n t at hinv
  rw [← hinv]
  have hratio : 0 < (n : ℝ) / N := by
    have := Nat.pos_of_mem_divisors hn
    positivity
  unfold logWindow EulerMeansSpec.logWindow
  rw [Real.exp_log hratio]
  push_cast
  dsimp [a]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  field_simp

private theorem sum_norm_le_card {S : Finset ℕ} (f : ℕ → ℂ)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ 1) : ‖∑ n ∈ S, f n‖ ≤ (S.card : ℝ) := by
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum hf)

private theorem endpoint_error {δ : ℝ} (hδ : 0 < δ) {w : ℝ → ℝ} (hw : IsWindow δ w)
    {N : ℕ} (hN : 0 < N) (v : Phase) :
    ‖prefixAverage N (fun n => (v n : ℂ)) - smoothedMean N v w‖ ≤ 2 * δ := by
  let P := Icc 1 N
  let D := (cutoffProduct N).divisors
  let l (n : ℕ) := (v n : ℂ) * (1 - (w ((n : ℝ) / N) : ℂ))
  let r (n : ℕ) := (v n : ℂ) * (w ((n : ℝ) / N) : ℂ)
  let L := P.filter fun (n : ℕ) => (n : ℝ) / N < δ
  let R := (D \ P).filter fun (n : ℕ) => (n : ℝ) / N ≤ 1 + δ
  have hNR : 0 < (N : ℝ) := by positivity
  have hPD : P ⊆ D := fun _ hn =>
    Nat.mem_divisors.mpr ⟨prefix_dvd_cutoffProduct hn, (cutoffProduct_pos N).ne'⟩
  have hL : (∑ n ∈ L, l n) = ∑ n ∈ P, l n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnL
    have hlow : δ ≤ (n : ℝ) / N := le_of_not_gt (fun h => hnL (mem_filter.mpr ⟨hn, h⟩))
    have hu : (n : ℝ) / N ≤ 1 := (div_le_iff₀ hNR).mpr (by
      rw [one_mul]
      exact_mod_cast (mem_Icc.mp hn).2)
    have he := hw.2.2.2 (show (n : ℝ) / N ∈ Set.Icc δ 1 from ⟨hlow, hu⟩)
    simp [l, he]
  have hR : (∑ n ∈ R, r n) = ∑ n ∈ D \ P, r n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnR
    have hhigh : ¬ (n : ℝ) / N ≤ 1 + δ := fun h => hnR (mem_filter.mpr ⟨hn, h⟩)
    have hz : w ((n : ℝ) / N) = 0 := by
      by_contra h
      exact hhigh (hw.2.2.1 h).2
    simp [r, hz]
  have hdiff :
      prefixAverage N (fun n => (v n : ℂ)) - smoothedMean N v w =
        ((∑ n ∈ L, l n) - ∑ n ∈ R, r n) / (N : ℂ) := by
    rw [hL, hR, Finset.sum_sdiff_eq_sub hPD]
    unfold prefixAverage CoreSpec.prefixAverage smoothedMean
    dsimp only [l]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    dsimp only [P, D, r]
    ring
  have hLc : (L.card : ℝ) ≤ δ * (N : ℝ) := by
    have hsub : L ⊆ Icc 1 ⌊δ * (N : ℝ)⌋₊ := by
      intro n hn
      obtain ⟨hnP, hnδ⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp hnP).1,
        (Nat.le_floor_iff (by positivity)).2 ((div_lt_iff₀ hNR).mp hnδ).le⟩
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact (show (L.card : ℝ) ≤ (⌊δ * (N : ℝ)⌋₊ : ℝ) by exact_mod_cast hle).trans
      (Nat.floor_le (by positivity))
  have hRc : (R.card : ℝ) ≤ δ * (N : ℝ) := by
    let M := ⌊(1 + δ) * (N : ℝ)⌋₊
    have hM : N ≤ M := (Nat.le_floor_iff (by positivity)).2 (by nlinarith)
    have hsub : R ⊆ Ioc N M := by
      intro n hn
      obtain ⟨hnD, hnδ⟩ := mem_filter.mp hn
      obtain ⟨hd, hnP⟩ := mem_sdiff.mp hnD
      have hpos := Nat.pos_of_mem_divisors hd
      apply mem_Ioc.mpr
      exact ⟨lt_of_not_ge (fun h => hnP (mem_Icc.mpr ⟨hpos, h⟩)),
        (Nat.le_floor_iff (by positivity)).2 ((div_le_iff₀ hNR).mp hnδ)⟩
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Ioc] at hle
    have hc : (R.card : ℝ) ≤ (M - N : ℕ) := by exact_mod_cast hle
    rw [Nat.cast_sub hM] at hc
    have hfloor : (M : ℝ) ≤ (1 + δ) * (N : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hl := sum_norm_le_card l (S := L) fun n _ => by
    rw [show l n = (v n : ℂ) * ((1 - w ((n : ℝ) / N) : ℝ) : ℂ) by simp [l],
      norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw.2.1 _).2)]
    linarith [(hw.2.1 ((n : ℝ) / N)).1]
  have hr := sum_norm_le_card r (S := R) fun n _ => by
    simp [r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.2.1 _).1, (hw.2.1 _).2]
  rw [hdiff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hNR).2
  linarith [norm_sub_le (∑ n ∈ L, l n) (∑ n ∈ R, r n)]

private theorem tail_norm {f : ℝ → ℂ} (hf : Integrable f) {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hb : ∀ t : ℝ, ‖f t‖ ≤ C / (1 + t ^ 2)) :
    ‖∫ t in (Set.Icc (-T) T)ᶜ, f t‖ ≤ 2 * C / T := by
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul C
  have hint : (∫ t in Set.Ioi T, C * t ^ (-2 : ℝ)) = C / T := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hmono (t : ℝ) (ht : t ∈ Set.Ioi T) : C / (1 + t ^ 2) ≤ C * t ^ (-2 : ℝ) := by
    have ht' := hT.trans ht
    rw [Real.rpow_neg ht'.le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  have hupper : ‖∫ t in Set.Ioi T, f t‖ ≤ C / T := by
    rw [← hint]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hf.norm.integrableOn hi measurableSet_Ioi
        (fun t ht => (hb t).trans (hmono t ht)))
  have hlower : ‖∫ t in Set.Iio (-T), f t‖ ≤ C / T := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi T, ← hint]
    have hneg : Integrable (fun t => f (-t)) := by
      simpa only [neg_one_mul] using hf.comp_mul_left' (R := -1) (by norm_num)
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hneg.norm.integrableOn hi measurableSet_Ioi
        (fun t ht => le_trans (by simpa only [neg_sq] using hb (-t)) (hmono t ht)))
  have hset : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hd : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun x hx hy => by
      have h₁ : x < -T := hx
      have h₂ : T < x := hy
      linarith
  rw [hset, setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ C / T + C / T := add_le_add hlower hupper
    _ = _ := by ring

theorem euler_mean : EulerMeansSpec.euler_meanStatement := by
  obtain ⟨C, hC, heuler⟩ := eulerProduct_bound
  refine ⟨2, by norm_num, fun w => ?_⟩
  by_cases h : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w
  · obtain ⟨δ₀, hδ₀, _, hw₀⟩ := h
    obtain ⟨hs, hc⟩ := logWindow_regular hδ₀ hw₀
    obtain ⟨K, hK, hdecay⟩ := RealFourier.decayNeg _ hs hc
    let a : ℂ := (2 * (Real.pi : ℂ))⁻¹
    refine ⟨‖a‖ * (2 * (K * C)), by positivity, fun δ hδ hδ' hw N v hN hv => ?_⟩
    let b := Real.log (2 * (N : ℝ))
    let T := b ^ 2
    have hb : 0 < b := log_two_mul_pos hN
    have hT : 0 < T := by dsimp [T]; positivity
    have hpoint (t : ℝ) : ‖spectrum N v w t‖ ≤ (K * C * b) / (1 + t ^ 2) := by
      rw [spectrum, norm_mul, norm_mul, norm_positivePower_twist, mul_one]
      calc
        _ ≤ (K / (1 + t ^ 2)) * (C * b) :=
          mul_le_mul (hdecay t) (heuler N hN v t) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hi : Integrable (spectrum N v w) := by
      have hcont : Continuous (fun t : ℝ =>
          positivePower N (-I * t) * eulerProduct N v (1 - I * t)) := by
        unfold eulerProduct EulerMeansSpec.eulerProduct positivePower EulerMeansSpec.positivePower
        fun_prop
      have hs' : Integrable (fun t : ℝ => RealFourier.transformNeg (logWindow w) t *
          (positivePower N (-I * t) * eulerProduct N v (1 - I * t))) :=
        (integrable_fourier hs hc).mul_bdd hcont.aestronglyMeasurable
          (c := C * b) (ae_of_all _ fun t => by
            rw [norm_mul, norm_positivePower_twist, one_mul]
            exact heuler N hN v t)
      change Integrable (fun t => spectrum N v w t)
      simpa only [spectrum, mul_assoc] using hs'
    have htail := tail_norm hi hT (by positivity : 0 ≤ K * C * b) hpoint
    have hd :
        smoothedMean N v w - truncatedMean N v w =
          a * ∫ t in (Set.Icc (-T) T)ᶜ, spectrum N v w t := by
      rw [full_inversion hN hv hs hc]
      change a * (∫ t, spectrum N v w t) -
        a * (∫ t in Set.Icc (-T) T, spectrum N v w t) = _
      rw [← integral_add_compl measurableSet_Icc hi]
      ring
    have hn : ‖smoothedMean N v w - truncatedMean N v w‖ ≤
        ‖a‖ * (2 * (K * C)) / b := by
      rw [hd, norm_mul]
      calc
        _ ≤ ‖a‖ * (2 * (K * C * b) / T) :=
          mul_le_mul_of_nonneg_left htail (norm_nonneg _)
        _ = _ := by dsimp [T]; field_simp
    calc
      _ ≤ ‖prefixAverage N (fun n => (v n : ℂ)) - smoothedMean N v w‖ +
            ‖smoothedMean N v w - truncatedMean N v w‖ := by
              calc
                _ = ‖(prefixAverage N (fun n => (v n : ℂ)) - smoothedMean N v w) +
                    (smoothedMean N v w - truncatedMean N v w)‖ := by congr 1; ring
                _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * (δ + (N : ℝ)⁻¹) + ‖a‖ * (2 * (K * C)) / b := by
        have hpos : 0 ≤ (N : ℝ)⁻¹ := by positivity
        linarith [endpoint_error hδ hw hN v]
  · exact ⟨0, le_rfl, fun δ hδ hδ' hw => (h ⟨δ, hδ, hδ', hw⟩).elim⟩

end ArithmeticShiftLaws.EulerMeans
