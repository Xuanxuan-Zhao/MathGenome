import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Tail
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield

open Filter
open scoped BigOperators Topology Classical

namespace LocalUniformity.Tail

noncomputable section

abbrev smoothTailTerm := TailSpec.smoothTailTerm
abbrev roughCount := TailSpec.roughCount

private theorem loglog_tendsto : Tendsto modelLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem cutoff_ge_two : ∀ᶠ X : ℝ in atTop, 2 ≤ modelCutoff X := by
  filter_upwards [loglog_tendsto.eventually_ge_atTop 2] with X hX
  calc
    2 ≤ Real.exp (modelLogLog X ^ 2) := by
      have := Real.add_one_le_exp (modelLogLog X ^ 2)
      nlinarith
    _ = modelCutoff X := rfl

theorem density_scale : TailSpec.densityScaleStatement := by
  obtain ⟨c, C, hc, hC, h⟩ := Ordinary.primeProduct
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [cutoff_ge_two] with X hX
  simpa only [roughDensity, one_div] using h (modelCutoff X) hX

private theorem smooth_eq_factored (R : ℝ) :
    smoothNumbers R = Nat.factoredNumbers (primesUpTo R) := by
  ext n
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  change (0 < n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) ≤ R)) ↔
    n ≠ 0 ∧ n.primeFactors ⊆ primesUpTo R
  simp only [ne_eq, Nat.pos_iff_ne_zero]
  apply and_congr_right
  intro _
  exact ⟨fun h p hp => (mem_primesUpTo R p).mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩,
    fun h p hp => ((mem_primesUpTo R p).mp (h hp)).2⟩

private def rankinWeight (s : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n.primeFactors.card * (n : ℝ) ^ (-s)

private theorem rankinWeight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ rankinWeight s n := by
  unfold rankinWeight
  positivity

private theorem rankinWeight_mul (s : ℝ) {m n : ℕ} (h : m.Coprime n) :
    rankinWeight s (m * n) = rankinWeight s m * rankinWeight s n := by
  by_cases hm : m = 0
  · subst m
    have : n = 1 := by simpa using h
    subst n
    simp [rankinWeight]
  by_cases hn : n = 0
  · subst n
    have : m = 1 := by simpa using h
    subst m
    simp [rankinWeight]
  have hd := h.disjoint_primeFactors
  rw [rankinWeight, Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint hd,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), pow_add]
  unfold rankinWeight
  ring

private theorem rankinWeight_prime_pow (s : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rankinWeight s (p ^ (k + 1)) = 2 * ((p : ℝ) ^ (-s)) ^ (k + 1) := by
  rw [rankinWeight, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
    Finset.card_singleton, pow_one, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm (↑(k + 1) : ℝ) (-s),
    Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]

private theorem local_rankin_sum {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖rankinWeight s (p ^ k)‖) ∧
    (∑' k : ℕ, rankinWeight s (p ^ k)) =
      1 + 2 * (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)) := by
  let q : ℝ := (p : ℝ) ^ (-s)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (2 * q)
  have hsucc : HasSum (fun k : ℕ => rankinWeight s (p ^ (k + 1))) (2 * q * (1 - q)⁻¹) := by
    convert hgeom using 1
    ext k
    rw [rankinWeight_prime_pow s hp, pow_succ]
    change 2 * (q ^ k * q) = 2 * q * q ^ k
    ring
  have hone : rankinWeight s 1 = 1 := by simp [rankinWeight]
  have hall : HasSum (fun k : ℕ => rankinWeight s (p ^ k)) (2 * q * (1 - q)⁻¹ + 1) := by
    simpa [hone, add_comm] using (hsucc.zero_add (f := fun k : ℕ => rankinWeight s (p ^ k)))
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (rankinWeight_nonneg s _)] using hall.summable
  · rw [hall.tsum_eq]
    simp only [q, div_eq_mul_inv]
    ring

private theorem rankin_product (R : ℝ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : smoothNumbers R => rankinWeight s n)
      (∏ p ∈ primesUpTo R, (1 + 2 * (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))) := by
  rw [smooth_eq_factored]
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := rankinWeight s) (by simp [rankinWeight]) (rankinWeight_mul s)
    (fun hp => (local_rankin_sum hs hp).1) (primesUpTo R)).2
  rw [Finset.filter_true_of_mem (fun p hp => (mem_primesUpTo R p |>.mp hp).1)] at h
  convert h using 1
  exact Finset.prod_congr rfl (fun p hp => (local_rankin_sum hs ((mem_primesUpTo R p).mp hp).1).2.symm)

private theorem local_factor_bound {R : ℝ} (hR : 2 ≤ Real.log R)
    {p : ℕ} (hp : p ∈ primesUpTo R) :
    1 + 2 * (p : ℝ) ^ (-(1 - (Real.log R)⁻¹)) /
      (1 - (p : ℝ) ^ (-(1 - (Real.log R)⁻¹))) ≤ 1 + (8 * Real.exp 1) * (p : ℝ)⁻¹ := by
  obtain ⟨hpp, hpR⟩ := (mem_primesUpTo R p).mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  let α := (Real.log R)⁻¹
  let q := (p : ℝ) ^ (-(1 - α))
  change 1 + 2 * q / (1 - q) ≤ 1 + (8 * Real.exp 1) * (p : ℝ)⁻¹
  have hlog : 0 < Real.log R := by linarith
  have hα : α ≤ 1 / 2 := by
    dsimp [α]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hR
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ^ 2 ≤ (2 : ℝ)⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    change (p : ℝ) ^ (-(1 - α) * (2 : ℝ)) ≤ (2 : ℝ)⁻¹
    calc
      (p : ℝ) ^ (-(1 - α) * 2) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ)⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ (by norm_num) hp2
  have hq : q ≤ 3 / 4 := by
    norm_num at hq2
    by_contra! h
    nlinarith [sq_nonneg (q - 3 / 4)]
  have hqe : q ≤ Real.exp 1 * (p : ℝ)⁻¹ := by
    have hl : Real.log (p : ℝ) ≤ Real.log R := Real.log_le_log hp0 hpR
    have hb : Real.log (p : ℝ) * α ≤ 1 := by
      dsimp [α]
      rw [← div_eq_mul_inv, div_le_one hlog]
      exact hl
    calc
      q = Real.exp (Real.log (p : ℝ) * α) * (p : ℝ)⁻¹ := by
        dsimp [q]
        rw [Real.rpow_def_of_pos hp0, show Real.log (p : ℝ) * -(1 - α) =
          Real.log (p : ℝ) * α + -Real.log (p : ℝ) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hp0]
      _ ≤ Real.exp 1 * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by positivity)
  have hden : 0 < 1 - q := by linarith
  have hbound : 2 * q / (1 - q) ≤ 8 * (Real.exp 1 * (p : ℝ)⁻¹) := by
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 - q by linarith)
      (show 0 ≤ 8 * (Real.exp 1 * (p : ℝ)⁻¹) by positivity)
    linarith
  linarith

private theorem tail_le_rankin (X : ℝ) (hlog : 2 ≤ Real.log (modelCutoff X)) :
    Summable (smoothTailTerm X) ∧
    (∑' n, smoothTailTerm X n) ≤
      Real.exp (-(modelLogLog X ^ 2)) *
        ∏ p ∈ primesUpTo (modelCutoff X),
          (1 + 2 * (p : ℝ) ^ (-(1 - (Real.log (modelCutoff X))⁻¹)) /
            (1 - (p : ℝ) ^ (-(1 - (Real.log (modelCutoff X))⁻¹)))) := by
  let R := modelCutoff X
  let α := (Real.log R)⁻¹
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα : α ≤ 1 / 2 := by
    dsimp [α]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlog
  let A := Real.exp (-(modelLogLog X ^ 2))
  have hprod := (rankin_product R (s := 1 - α) (by linarith)).mul_left A
  have hprod := (hasSum_subtype_iff_indicator (f := fun n => A * rankinWeight (1 - α) n)
    (s := smoothNumbers R)).mp hprod
  have hnonneg (n : ℕ) : 0 ≤ smoothTailTerm X n := by
    unfold smoothTailTerm TailSpec.smoothTailTerm
    split <;> positivity
  have hle (n : ℕ) :
      smoothTailTerm X n ≤ (smoothNumbers R).indicator (fun n => A * rankinWeight (1 - α) n) n := by
    unfold smoothTailTerm TailSpec.smoothTailTerm
    split_ifs with hn
    · rw [Set.indicator_of_mem hn.1]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1.1
      have hD : 0 < modelDivisorCutoff X := Real.exp_pos _
      have hαlog : Real.log (modelDivisorCutoff X) * α = modelLogLog X ^ 2 := by
        dsimp [modelDivisorCutoff, α, R, modelCutoff]
        rw [Real.log_exp, Real.log_exp, ← div_eq_mul_inv]
        have hpos : 2 ≤ modelLogLog X ^ 2 := by simpa [modelCutoff] using hlog
        apply (div_eq_iff (by linarith)).mpr
        ring
      have hlexp : 1 ≤ A * (n : ℝ) ^ α := by
        dsimp [A]
        rw [Real.rpow_def_of_pos hn0, ← Real.exp_add, Real.one_le_exp_iff]
        have := mul_le_mul_of_nonneg_right (Real.log_le_log hD hn.2.le) hα0.le
        linarith
      calc
        (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ≤
            (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) * (A * (n : ℝ) ^ α) :=
          le_mul_of_one_le_right (by positivity) hlexp
        _ = A * rankinWeight (1 - α) n := by
          rw [rankinWeight, div_eq_mul_inv, ← Real.rpow_neg_one,
            show -(1 - α) = -1 + α by ring, Real.rpow_add hn0]
          ring
    · apply Set.indicator_nonneg
      intro _ _
      exact mul_nonneg (Real.exp_pos _).le (rankinWeight_nonneg _ _)
  have hs := Summable.of_nonneg_of_le hnonneg hle hprod.summable
  exact ⟨hs, (hs.tsum_le_tsum hle hprod.summable).trans_eq hprod.tsum_eq⟩

theorem smooth_tail : TailSpec.smoothTailStatement := by
  intro J hJ
  obtain ⟨B, C, hC, hM⟩ := Ordinary.reciprocalMertens
  let K := 8 * Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [loglog_tendsto.eventually_ge_atTop 2, cutoff_ge_two,
    loglog_tendsto.eventually_ge_atTop (J + K * (2 + |B| + C)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hl hR hlarge hL
  let l := modelLogLog X
  let R := modelCutoff X
  have hlogEq : Real.log R = l ^ 2 := Real.log_exp _
  have hlog : 2 ≤ Real.log R := by rw [hlogEq]; nlinarith [show 2 ≤ l from hl]
  have hM' := le_of_abs_le (hM R hR)
  have hC' : C / Real.log R ≤ C := div_le_self hC (by linarith)
  have hb := le_abs_self B
  have hlogl : Real.log (Real.log R) ≤ 2 * l := by
    rw [hlogEq, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < l by exact lt_of_lt_of_le (by norm_num) hl)
    norm_num
    linarith
  have hsum : ∑ p ∈ primesUpTo R, (p : ℝ)⁻¹ ≤ 2 * l + |B| + C := by linarith
  obtain ⟨hs, ht⟩ := tail_le_rankin X hlog
  refine ⟨hs, ?_⟩
  have hP := Finset.prod_le_prod₀ (s := primesUpTo R)
    (f := fun p : ℕ => 1 + 2 * (p : ℝ) ^ (-(1 - (Real.log R)⁻¹)) /
      (1 - (p : ℝ) ^ (-(1 - (Real.log R)⁻¹))))
    (g := fun p : ℕ => 1 + K * (p : ℝ)⁻¹) (by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast ((mem_primesUpTo R p).mp hp).1.one_lt
    have hα : (Real.log R)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hlog
    have hq := Real.rpow_lt_one_of_one_lt_of_neg hp1 (show -(1 - (Real.log R)⁻¹) < 0 by linarith)
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (sub_nonneg.mpr hq.le))) (fun p hp => local_factor_bound hlog hp)
  have he := Real.prod_one_add_le_exp_sum (primesUpTo R)
    (f := fun p : ℕ => K * (p : ℝ)⁻¹) (fun _ => by positivity)
  have hexponent : -(l ^ 2) + K * (∑ p ∈ primesUpTo R, (p : ℝ)⁻¹) ≤ l * (-J) := by
    have hl1 : 1 ≤ l := by linarith [show 2 ≤ l from hl]
    have hh : 2 * l + |B| + C ≤ (2 + |B| + C) * l := by
      nlinarith [mul_nonneg (abs_nonneg B) (show 0 ≤ l - 1 by linarith),
        mul_nonneg hC (show 0 ≤ l - 1 by linarith)]
    have h₁ := mul_le_mul_of_nonneg_left (hsum.trans hh) hK
    have h₂ := mul_le_mul_of_nonneg_right (show J + K * (2 + |B| + C) ≤ l from hlarge)
      (show 0 ≤ l by linarith)
    linarith
  rw [← Finset.mul_sum] at he
  calc
    (∑' n, smoothTailTerm X n) ≤ Real.exp (-(l ^ 2)) *
        Real.exp (K * (∑ p ∈ primesUpTo R, (p : ℝ)⁻¹)) :=
      ht.trans (mul_le_mul_of_nonneg_left (hP.trans he) (Real.exp_pos _).le)
    _ ≤ 1 * modelLog X ^ (-J) := by
      rw [← Real.exp_add, one_mul, Real.rpow_def_of_pos (show 0 < modelLog X from by
        exact lt_of_lt_of_le (by norm_num) hL)]
      exact Real.exp_le_exp.mpr hexponent

private def smallPrimeProduct (R : ℝ) : ℕ := ∏ p ∈ primesUpTo R, p

private theorem smallPrimeProduct_primeFactors (R : ℝ) :
    (smallPrimeProduct R).primeFactors = primesUpTo R :=
  Nat.primeFactors_prod (fun p hp => ((mem_primesUpTo R p).mp hp).1)

private theorem smallPrimeProduct_squarefree (R : ℝ) : Squarefree (smallPrimeProduct R) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have pp := ((mem_primesUpTo R p).mp hp).1
    have pq := ((mem_primesUpTo R q).mp hq).1
    have hc : p.Coprime q :=
      pp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq pp pq).mp h))
    intro d hdp hdq
    exact isUnit_iff_dvd_one.mpr (hc.gcd_eq_one ▸ Nat.dvd_gcd hdp hdq)
  · exact fun p hp => ((mem_primesUpTo R p).mp hp).1.squarefree

private theorem rough_iff_coprime (R : ℝ) {n : ℕ} (hn : 0 < n) :
    n ∈ roughNumbers R ↔ (smallPrimeProduct R).Coprime n := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  change (¬ (0 < n ∧ ∀ p ∈ n.primeFactors, R < (p : ℝ))) ↔ _
  simp only [hn, true_and, not_forall, exists_prop, not_lt]
  have hM := (smallPrimeProduct_squarefree R).ne_zero
  constructor
  · rintro ⟨p, hp, hpR⟩
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hpM : p ∈ (smallPrimeProduct R).primeFactors := by
      rw [smallPrimeProduct_primeFactors]
      exact (mem_primesUpTo R p).mpr ⟨hpp, hpR⟩
    exact ⟨p, hpp, (Nat.mem_primeFactors.mp hpM).2.1, hpn⟩
  · rintro ⟨p, hp, hpM, hpn⟩
    have hp' : p ∈ (smallPrimeProduct R).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hM⟩
    rw [smallPrimeProduct_primeFactors] at hp'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, ((mem_primesUpTo R p).mp hp').2⟩

private def moebiusReal (n : ℕ) : ℝ := ArithmeticFunction.moebius n

private theorem sum_moebius_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, moebiusReal d) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [moebiusReal, ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

private theorem rough_indicator (R : ℝ) {n : ℕ} (hn : 0 < n) :
    (if n ∈ roughNumbers R then (1 : ℝ) else 0) =
      ∑ d ∈ (smallPrimeProduct R).divisors, if d ∣ n then moebiusReal d else 0 := by
  let M := smallPrimeProduct R
  have hM : M ≠ 0 := (smallPrimeProduct_squarefree R).ne_zero
  have hG : M.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hM)).ne'
  have he : (M.divisors.filter (· ∣ n)) = (M.gcd n).divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hG⟩, fun h => ⟨⟨h.1.1, hM⟩, h.1.2⟩⟩
  rw [← Finset.sum_filter, he, sum_moebius_divisors, rough_iff_coprime R hn]
  simp [Nat.coprime_iff_gcd_eq_one, M]

private theorem roughCount_eq_divisor_sum (R Z : ℝ) :
    (roughCount R Z : ℝ) =
      ∑ d ∈ (smallPrimeProduct R).divisors, moebiusReal d * (⌊Z / (d : ℝ)⌋₊ : ℝ) := by
  unfold roughCount TailSpec.roughCount
  have hcard : (↑((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ roughNumbers R)).card : ℝ) =
      ∑ _ ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ roughNumbers R), (1 : ℝ) := by simp
  rw [hcard, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun n hn => rough_indicator R (Finset.mem_Ioc.mp hn).1), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.floor_div_natCast, mul_comm]

private theorem roughDensity_eq_divisor_sum (R : ℝ) :
    roughDensity R = ∑ d ∈ (smallPrimeProduct R).divisors, moebiusReal d * (d : ℝ)⁻¹ := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    refine ⟨by simp [f], fun {m n} _ _ _ => ?_⟩
    change ((↑(m * n) : ℝ)⁻¹) = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]
  have h := hf.prodPrimeFactors_one_sub_of_squarefree f (smallPrimeProduct_squarefree R)
  rw [smallPrimeProduct_primeFactors] at h
  simpa only [moebiusReal, f, ArithmeticFunction.coe_mk, roughDensity, one_div] using h

private theorem divisor_rounding_error {Z : ℝ} (hZ : 0 ≤ Z) (d : ℕ) :
    |moebiusReal d * ((⌊Z / (d : ℝ)⌋₊ : ℝ) - Z / (d : ℝ))| ≤ min 1 (Z / (d : ℝ)) := by
  have hz : 0 ≤ Z / (d : ℝ) := div_nonneg hZ (by positivity)
  have ha := Nat.floor_le hz
  have hb := Nat.lt_floor_add_one (Z / (d : ℝ))
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr ha)]
  have hμ : |moebiusReal d| ≤ 1 := by
    unfold moebiusReal
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  calc
    |moebiusReal d| * -((⌊Z / (d : ℝ)⌋₊ : ℝ) - Z / (d : ℝ)) ≤
        1 * -((⌊Z / (d : ℝ)⌋₊ : ℝ) - Z / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hμ (by linarith)
    _ ≤ _ := by rw [one_mul, le_min_iff]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ⌊Z / (d : ℝ)⌋₊]

private theorem count_error_le (X Z : ℝ) (hZ : 0 ≤ Z)
    (hs : Summable (smoothTailTerm X)) :
    |(roughCount (modelCutoff X) Z : ℝ) - roughDensity (modelCutoff X) * Z| ≤
      modelDivisorCutoff X + Z * ∑' n, smoothTailTerm X n := by
  let R := modelCutoff X
  let M := smallPrimeProduct R
  let D := modelDivisorCutoff X
  let small := M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D)
  let large := M.divisors.filter (fun d : ℕ => D < (d : ℝ))
  have hsplit : small ∪ large = M.divisors := by
    ext d
    simp only [small, large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (le_or_gt (d : ℝ) D).imp
      (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)⟩
  have hdisj : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    exact (not_lt_of_ge (Finset.mem_filter.mp hd).2) (Finset.mem_filter.mp he).2
  have hsmall : (small.card : ℝ) ≤ D := by
    have hD : 0 ≤ D := (Real.exp_pos _).le
    have hsub : small ⊆ Finset.Ioc 0 ⌊D⌋₊ := by
      intro d hd
      obtain ⟨hd, hle⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_Ioc]
      exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero
        (Nat.mem_divisors.mp hd).2 (Nat.mem_divisors.mp hd).1),
        (Nat.le_floor_iff hD).mpr hle⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hD)
  have hlarge (d : ℕ) (hd : d ∈ large) :
      Z / (d : ℝ) ≤ Z * smoothTailTerm X d := by
    obtain ⟨hd, hD⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdM, hM⟩ := Nat.mem_divisors.mp hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM hdM
    have hsm : d ∈ smoothNumbers R := by
      rw [smooth_eq_factored, Nat.mem_factoredNumbers_iff_primeFactors_subset]
      refine ⟨hd0, ?_⟩
      rw [← smallPrimeProduct_primeFactors]
      exact Nat.primeFactors_mono hdM hM
    have hw : 1 ≤ (2 : ℝ) ^ d.primeFactors.card := one_le_pow₀ (by norm_num)
    unfold smoothTailTerm TailSpec.smoothTailTerm
    rw [ite_eq_left ⟨hsm, hD⟩, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))).mpr hw) hZ
  rw [roughCount_eq_divisor_sum, roughDensity_eq_divisor_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_assoc, ← mul_sub, inv_mul_eq_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← show small ∪ large = (smallPrimeProduct (modelCutoff X)).divisors from hsplit,
    Finset.sum_union hdisj]
  apply add_le_add
  · refine le_trans (Finset.sum_le_sum (fun d _ => (divisor_rounding_error hZ d).trans
      (min_le_left _ _))) ?_
    simpa using hsmall
  · refine le_trans (Finset.sum_le_sum (fun d hd => (divisor_rounding_error hZ d).trans
      ((min_le_right _ _).trans (hlarge d hd)))) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hZ
    apply hs.sum_le_tsum
    intro d _
    unfold smoothTailTerm TailSpec.smoothTailTerm
    split <;> positivity

private theorem rounding_absorbed (J : ℝ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop, modelDivisorCutoff X ≤ modelLower X * modelLog X ^ (-J) := by
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 5)).def
    (show 0 < 1 / (2 + J) by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually hlo,
    loglog_tendsto.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with X hsmall hl hL hX
  let l := modelLogLog X
  have hl' : 1 ≤ l := hl
  have hL' : 0 < modelLog X := by change 0 < Real.log X; linarith
  have hsmall' : (2 + J) * l ^ 5 ≤ modelLog X := by
    change ‖l ^ 5‖ ≤ 1 / (2 + J) * ‖modelLog X‖ at hsmall
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hL'.le,
      one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hsmall
    linarith
  have hp4 : l ^ 4 ≤ l ^ 5 := by
    rw [pow_succ l 4]
    exact le_mul_of_one_le_right (by positivity) hl'
  have hp1 : l ≤ l ^ 5 := by simpa using (pow_le_pow_right₀ hl' (show 1 ≤ (5 : ℕ) by decide))
  have hbound : l ^ 4 ≤ modelLog X - l ^ 5 + l * (-J) := by
    linarith [mul_le_mul_of_nonneg_left hp1 hJ.le]
  change Real.exp (l ^ 4) ≤ X * Real.exp (-(l ^ 5)) * modelLog X ^ (-J)
  calc
    _ ≤ Real.exp (modelLog X - l ^ 5 + l * (-J)) := Real.exp_le_exp.mpr hbound
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hL']
      rw [show Real.exp (modelLog X) = X from Real.exp_log (by linarith)]
      rfl

theorem rough_count_asymptotic : TailSpec.roughCountAsymptoticStatement := by
  intro J hJ
  obtain ⟨C, hC, htail⟩ := smooth_tail J hJ
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [htail, rounding_absorbed J hJ, eventually_ge_atTop (1 : ℝ)] with X ht hD hX
  intro Z hZ _
  have hlow : 0 ≤ modelLower X := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hZ₀ := hlow.trans hZ
  have hpow : 0 ≤ modelLog X ^ (-J) := Real.rpow_nonneg
    (Real.log_nonneg hX) _
  calc
    _ ≤ modelDivisorCutoff X + Z * ∑' n, smoothTailTerm X n :=
      count_error_le X Z hZ₀ ht.1
    _ ≤ Z * modelLog X ^ (-J) + Z * (C * modelLog X ^ (-J)) :=
      add_le_add (hD.trans (mul_le_mul_of_nonneg_right hZ hpow))
        (mul_le_mul_of_nonneg_left ht.2 hZ₀)
    _ = (1 + C) * Z * modelLog X ^ (-J) := by ring

end
end LocalUniformity.Tail
