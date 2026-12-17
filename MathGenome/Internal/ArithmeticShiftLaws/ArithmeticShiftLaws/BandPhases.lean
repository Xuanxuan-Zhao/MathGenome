import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BandPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseClass
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.Analysis.Fourier.ZMod

open Filter MeasureTheory ProbabilityTheory
open LocalUniformity (primesUpTo mem_primesUpTo)
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws

open BandPhasesSpec

noncomputable section

private theorem poissonPrimeBand_eq (θ : ℝ) (N : ℕ) :
    poissonPrimeBand θ N =
      primesUpTo ((BitDataSpec.bitBase N) ^ Real.exp θ) \ primesUpTo (BitDataSpec.bitBase N) := by
  ext p
  rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  simp only [poissonPrimeBand, CountRowsSpec.poissonPrimeBand, BitDataSpec.primeBand,
    Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle, hp, hx⟩
    exact ⟨⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hle⟩, fun hh => hx.not_ge hh.2⟩
  · rintro ⟨⟨hp, hy⟩, hx⟩
    exact ⟨Nat.le_floor hy, hp, lt_of_not_ge (fun h => hx ⟨hp, h⟩)⟩

private theorem poissonPrimeBand_prime {θ : ℝ} {N p : ℕ} (hp : p ∈ poissonPrimeBand θ N) :
    p.Prime := by
  rw [poissonPrimeBand_eq, Finset.mem_sdiff, mem_primesUpTo] at hp
  exact hp.1.1

private theorem poissonPrimeBand_reciprocal_bound (θ : ℝ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (∑ p ∈ poissonPrimeBand θ N, (1 : ℝ) / p) ≤ C := by
  obtain ⟨C, hC, hinterval⟩ := PrimeEstimates.reciprocalInterval
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨θ + C / Real.log 3, by positivity, fun N => ?_⟩
  let x := BitDataSpec.bitBase N
  have hx : 3 ≤ x := le_max_left _ _
  have hx₀ : 0 < x := by linarith
  have hxlog := hlog3.trans_le (Real.log_le_log (by norm_num) hx)
  have hxy : x ≤ x ^ Real.exp θ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Real.one_le_exp (le_of_lt hθ))
  rw [poissonPrimeBand_eq]
  have h := hinterval x (x ^ Real.exp θ) hx hxy
  rw [Real.log_rpow hx₀, mul_div_cancel_right₀ _ hxlog.ne', Real.log_exp] at h
  have hb := (abs_le.mp h).2
  have hd := div_le_div_of_nonneg_left hC hlog3 (Real.log_le_log (by norm_num) hx)
  linarith

private theorem poissonPrimeCount_average_le (θ : ℝ) (N : ℕ) (hN : 0 < N) :
    CoreSpec.prefixAverage N (fun n => (poissonPrimeCount θ N n : ℝ)) ≤
      ∑ p ∈ poissonPrimeBand θ N, (1 : ℝ) / p := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold CoreSpec.prefixAverage
  have heq : (∑ n ∈ Finset.Icc 1 N, (poissonPrimeCount θ N n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ poissonPrimeBand θ N, (if p ∣ n then 1 else 0 : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [poissonPrimeCount, CountRowsSpec.poissonPrimeCount, hn₀]
  rw [heq, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (poissonPrimeBand_prime hp).pos
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hIcc,
    Nat.Ioc_filter_dvd_card_eq_div]
  apply (div_le_iff₀ hN').2
  have hmul : ((N / p : ℕ) : ℝ) * (p : ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N p
  simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hp').2 hmul

theorem poissonPrimeCount_mean_bound : poissonPrimeCount_mean_boundStatement := by
  intro θ hθ
  obtain ⟨C, hC, h⟩ := poissonPrimeBand_reciprocal_bound θ hθ
  exact ⟨C, hC, fun N hN => (poissonPrimeCount_average_le θ N hN).trans (h N)⟩

private theorem poissonPrimeCount_add (θ : ℝ) (N : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    poissonPrimeCount θ N (m * n) =
      poissonPrimeCount θ N m + poissonPrimeCount θ N n := by
  simp only [poissonPrimeCount, CountRowsSpec.poissonPrimeCount, hm.ne', hn.ne',
    (Nat.mul_pos hm hn).ne', ite_false, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := poissonPrimeBand_prime hp
  have hdisjoint : ¬ (p ∣ m ∧ p ∣ n) := by
    rintro ⟨hpm, hpn⟩
    exact hprime.not_dvd_one (hc ▸ Nat.dvd_gcd hpm hpn)
  by_cases hpm : p ∣ m <;> by_cases hpn : p ∣ n <;> simp_all [hprime.dvd_mul]

private theorem poissonPrimeCount_one (θ : ℝ) (N : ℕ) : poissonPrimeCount θ N 1 = 0 := by
  simp only [poissonPrimeCount, CountRowsSpec.poissonPrimeCount, one_ne_zero, ite_false]
  exact Finset.sum_eq_zero (fun p hp => ite_eq_right (poissonPrimeBand_prime hp).not_dvd_one)

private theorem prefix_count_tail_le (N m : ℕ) (hN : 0 < N) (hm : 0 < m)
    (k : ℕ → ℕ) {C : ℝ} (hmean : CoreSpec.prefixAverage N (fun n => (k n : ℝ)) ≤ C) :
    (((Finset.Icc 1 N).filter (fun n => m ≤ k n)).card : ℝ) / N ≤ C / m := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let s := Finset.Icc 1 N
  let t := s.filter (fun n => m ≤ k n)
  have hsum : (t.card : ℝ) * m ≤ ∑ n ∈ s, (k n : ℝ) := calc
    _ = ∑ _n ∈ t, (m : ℝ) := by simp
    _ ≤ ∑ n ∈ t, (k n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast (Finset.mem_filter.mp hn).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => Nat.cast_nonneg (k n))
  apply (le_div_iff₀ hm').2
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hsum hN'.le).trans hmean

private theorem uniformPrefix_count_tail (N m : ℕ) (hN : 0 < N) (k : ℕ → ℕ) :
    (CoreSpec.uniformPrefix N hN : Measure ℕ) {n | m ≤ k n} =
      ENNReal.ofReal ((((Finset.Icc 1 N).filter (fun n => m ≤ k n)).card : ℝ) / N) := by
  let s := Finset.Icc 1 N
  let t := s.filter (fun n => m ≤ k n)
  have hst : Set.Icc 1 N ∩ {n | m ≤ k n} = (t : Set ℕ) := by ext n; simp [s, t]
  change uniformOn (Set.Icc 1 N) {n | m ≤ k n} = _
  rw [← uniformOn_inter_self (Set.finite_Icc _ _), hst, ← Finset.coe_Icc,
    uniformOn_apply_finset]
  change (((s ∩ t).card : ℝ≥0∞) / s.card) = _
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hs : s.card = N := by simp [s, Nat.card_Icc]
  rw [hs, ENNReal.ofReal_div_of_pos (by exact_mod_cast hN)]
  simp only [s, ENNReal.ofReal_natCast]

private def bandFourierCoeff {m : ℕ} [NeZero m] (g : ℕ → ℂ) (a : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ZMod.dft (fun x : ZMod m => g x.val) a

private theorem norm_bandFourierCoeff_le {m : ℕ} [NeZero m]
    (g : ℕ → ℂ) {B : ℝ} (hg : ∀ k, ‖g k‖ ≤ B) (a : ZMod m) :
    ‖bandFourierCoeff g a‖ ≤ B := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [bandFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast, ZMod.dft_apply]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ x : ZMod m, ‖ZMod.stdAddChar (-(x * a)) • g x.val‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _x : ZMod m, B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      apply Finset.sum_le_sum
      intro x _
      simpa [smul_eq_mul, norm_mul, ZMod.stdAddChar_apply] using hg x.val
    _ = B := by simp [ZMod.card, hm.ne']

private theorem sum_bandFourierCoeff {m : ℕ} [NeZero m] (g : ℕ → ℂ) (z : ZMod m) :
    (∑ a : Fin m, bandFourierCoeff g (ZMod.finEquiv m a) *
      (ZMod.toCircle (ZMod.finEquiv m a * z) : ℂ)) = g z.val := by
  calc
    _ = ∑ a : ZMod m, bandFourierCoeff g a * (ZMod.toCircle (a * z) : ℂ) :=
      Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ (fun _ => rfl)
    _ = (ZMod.dft.symm (ZMod.dft (fun x : ZMod m => g x.val))) z := by
      rw [ZMod.invDFT_apply]
      simp only [bandFourierCoeff, smul_eq_mul, ZMod.stdAddChar_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = g z.val := by rw [LinearEquiv.symm_apply_apply]

theorem poissonPrimeCount_phaseApproximable : poissonPrimeCount_phaseApproximableStatement := by
  intro θ hθ N hN g ⟨B, hg⟩
  obtain ⟨C, _, hC⟩ := poissonPrimeCount_mean_bound θ hθ
  let k := fun j n => poissonPrimeCount θ (N j) n
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  refine ⟨⟨B, fun j n _ => hg (k j n)⟩, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max B (2 * B * C / ε))
  have hmB : B < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hm' : 0 < (m : ℝ) := hB.trans_lt hmB
  have hm₀ : 0 < m := by exact_mod_cast hm'
  let : NeZero m := ⟨hm₀.ne'⟩
  let c : ℕ → Fin m → ℂ := fun _ a => bandFourierCoeff g (ZMod.finEquiv m a)
  let v : ℕ → Fin m → CoreSpec.Phase := fun j a n =>
    ZMod.toCircle (ZMod.finEquiv m a * (k j n : ZMod m))
  refine ⟨m, c, v, fun j a => (norm_bandFourierCoeff_le g hg _).trans hmB.le, ?_, ?_⟩
  · intro j a
    constructor
    · change ZMod.toCircle (ZMod.finEquiv m a * (k j 1 : ZMod m)) = 1
      simp [k, poissonPrimeCount_one]
    · intro u w hu hw hc
      change ZMod.toCircle (ZMod.finEquiv m a * (k j (u * w) : ZMod m)) = _
      rw [show k j (u * w) = k j u + k j w from poissonPrimeCount_add θ (N j) hu hw hc,
        Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
  · let err := fun j n => ‖g (k j n) - ∑ a : Fin m, c j a * (v j a n : ℂ)‖
    have herr (j n : ℕ) : err j n ≤ if m ≤ k j n then 2 * B else 0 := by
      have hfourier : (∑ a : Fin m, c j a * (v j a n : ℂ)) =
          g (k j n : ZMod m).val := sum_bandFourierCoeff g _
      change ‖g (k j n) - ∑ a : Fin m, c j a * (v j a n : ℂ)‖ ≤ _
      rw [hfourier]
      by_cases ht : m ≤ k j n
      · rw [ite_eq_left ht]
        exact (norm_sub_le _ _).trans (by linarith [hg (k j n), hg (k j n : ZMod m).val])
      · rw [ite_eq_right ht, ZMod.val_natCast_of_lt (lt_of_not_ge ht), sub_self, norm_zero]
    have hrow (j : ℕ) : CoreSpec.prefixAverage (N j) (err j) ≤ 2 * B * (C / m) := by
      have htail := prefix_count_tail_le (N j) m (hN.1 j) hm₀ (k j) (hC (N j) (hN.1 j))
      calc
        _ ≤ CoreSpec.prefixAverage (N j) (fun n => if m ≤ k j n then 2 * B else 0) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _ => herr j n)) (by positivity)
        _ = 2 * B * ((((Finset.Icc 1 (N j)).filter (fun n => m ≤ k j n)).card : ℝ) / N j) := by
          rw [CoreSpec.prefixAverage, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm _ (2 * B), mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
    have hsmall : 2 * B * (C / (m : ℝ)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hm', mul_comm ε]
      exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
    have hnonneg (j : ℕ) : 0 ≤ CoreSpec.prefixAverage (N j) (err j) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    exact (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
      (Frequently.of_forall hnonneg)) (Eventually.of_forall hrow)).trans_lt hsmall

theorem poissonPrimeCount_inPhaseApproximationClass :
    poissonPrimeCount_inPhaseApproximationClassStatement := by
  intro θ hθ N hN
  constructor
  · intro ε hε
    obtain ⟨C, hC₀, hC⟩ := poissonPrimeCount_mean_bound θ hθ
    obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
    have hm' : 0 < (m : ℝ) := (div_nonneg hC₀ hε.le).trans_lt hm
    have hm₀ : 0 < m := by exact_mod_cast hm'
    refine ⟨m, fun j => ?_⟩
    let k := poissonPrimeCount θ (N j)
    have hsubset : {n : ℕ | (m : ℝ) < ‖(k n : ℝ)‖} ⊆ {n : ℕ | m ≤ k n} := by
      intro n hn
      have h : (m : ℝ) < ‖(k n : ℝ)‖ := hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
      exact_mod_cast h.le
    refine (measure_mono hsubset).trans_lt ?_
    rw [uniformPrefix_count_tail (N j) m (hN.1 j) k]
    apply (ENNReal.ofReal_le_ofReal
      (prefix_count_tail_le (N j) m (hN.1 j) hm₀ k (hC (N j) (hN.1 j)))).trans_lt
    have hsmall : C / (m : ℝ) < ε :=
      (div_lt_iff₀ hm').2 (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hm)
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall
  · intro ψ
    exact poissonPrimeCount_phaseApproximable θ hθ N hN (fun k => ψ (k : ℝ))
      ⟨‖ψ‖, fun k => BoundedContinuousFunction.norm_coe_le_norm ψ (k : ℝ)⟩

theorem poissonPrimeCount_complex_inPhaseApproximationClass :
    poissonPrimeCount_complex_inPhaseApproximationClassStatement := by
  intro θ hθ N hN
  constructor
  · intro ε hε
    obtain ⟨K, hK⟩ := (poissonPrimeCount_inPhaseApproximationClass θ hθ N hN).1 ε hε
    refine ⟨K, fun j => ?_⟩
    simpa only [Complex.norm_natCast, Real.norm_natCast] using hK j
  · intro ψ
    exact poissonPrimeCount_phaseApproximable θ hθ N hN (fun k => ψ (k : ℂ))
      ⟨‖ψ‖, fun k => BoundedContinuousFunction.norm_coe_le_norm ψ (k : ℂ)⟩

end

end ArithmeticShiftLaws
