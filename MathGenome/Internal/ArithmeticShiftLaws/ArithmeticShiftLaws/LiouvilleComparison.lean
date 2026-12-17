import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LiouvilleComparison
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ACharacterLaws
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ProgressionIntervals
import Mathlib.Analysis.PSeries

open Filter Finset LocalUniformity
open scoped Topology

namespace ArithmeticShiftLaws.LiouvilleComparison

noncomputable section

private theorem liouville_apply_prime {p : ℕ} (hp : p.Prime) :
    (liouvillePhase p : ℂ) = -1 := by
  rw [liouvillePhase_eq_liouville p hp.pos, ArithmeticFunction.liouville_apply hp.ne_zero]
  simp [ArithmeticFunction.cardFactors_apply_prime hp]

private theorem archimedeanTwist_eq (t : ℝ) (n : ℕ) (hn : 0 < n) :
    archimedeanTwist t n = (twist t n : ℂ) := by
  rw [twist_apply t n hn, archimedeanTwist]
  congr 1
  ac_rfl

private theorem archimedeanTwist_double (t : ℝ) (n : ℕ) :
    archimedeanTwist (2 * t) n = (archimedeanTwist t n) ^ 2 := by
  unfold archimedeanTwist
  rw [pow_two, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem one_sub_sq_norm_le (z : Circle) :
    ‖(1 : ℂ) - (z : ℂ) ^ 2‖ ^ 2 ≤ 4 * ‖(-1 : ℂ) - (z : ℂ)‖ ^ 2 := by
  have hnorm : ‖(z : ℂ) - 1‖ ≤ 2 := by
    simpa only [Circle.norm_coe, norm_one, one_add_one_eq_two] using
      norm_sub_le (z : ℂ) (1 : ℂ)
  rw [show (1 : ℂ) - (z : ℂ) ^ 2 = (-1 - (z : ℂ)) * ((z : ℂ) - 1) by ring,
    norm_mul, mul_pow]
  have hsq : ‖(z : ℂ) - 1‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg ((z : ℂ) - 1)]
  simpa only [mul_comm (4 : ℝ)] using mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private theorem rough_pair_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (t : ℝ) (hqR : (q : ℝ) ≤ EDataSpec.roughCutoff (N : ℝ)) :
    EDataSpec.roughPairDistance (N : ℝ) ModelSpec.zeroPair
        ⟨inducingModelCharacter (χ ^ 2), 2 * t⟩ ≤
      4 * primeDistance N liouvillePhase (fun n => (characterStar χ * twist t) n) := by
  classical
  unfold EDataSpec.roughPairDistance EDataSpec.roughDistance EDataSpec.roughPrimeDistance
  unfold primeDistance CharacterPhaseSpec.primeDistance
  rw [Nat.floor_natCast, mul_sum]
  refine (sum_le_sum fun p hp => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity))
  obtain ⟨hpN, hpR⟩ := mem_filter.mp hp
  have hp' := (mem_filter.mp hpN).2
  have hcop : p.Coprime q := hp'.coprime_iff_not_dvd.mpr fun hd =>
    (not_lt_of_ge (show (p : ℝ) ≤ q by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd)) (hqR.trans_lt hpR)
  have hval : characterTwist (inducingModelCharacter (χ ^ 2)).character (2 * t) p =
      ((↑((characterStar χ * twist t) p) : ℂ)) ^ 2 := by
    have hc := inducingModelCharacter_apply (χ ^ 2) (p : ℤ)
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))
    push_cast at hc
    rw [characterTwist, characterSequence, hc, archimedeanTwist_double,
      ShiftLimits.Phase.mul_eval, Circle.coe_mul,
      characterStar_apply_coprime χ p hp'.pos hcop, ← archimedeanTwist_eq t p hp'.pos,
      mul_pow]
    rw [MulChar.pow_apply' χ (by decide : (2 : ℕ) ≠ 0)]
  have hone : characterTwist ModelSpec.zeroPair.xi.character ModelSpec.zeroPair.tau p = 1 := by
    change (1 : DirichletCharacter ℂ 1) (p : ZMod 1) * archimedeanTwist 0 p = 1
    rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
    simp [archimedeanTwist]
  rw [hval, hone, liouville_apply_prime hp', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (one_sub_sq_norm_le _) (Nat.cast_nonneg p)

private theorem eventually_short_frequency (hsep : EDataSpec.RoughSeparation)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ C →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ C * (N : ℝ) ^ C →
        primeDistance N liouvillePhase (fun n => (characterStar χ * twist t) n) ≤ C →
        |t| < 1 / 2 := by
  have hlog : Tendsto EDataSpec.logLog atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hR : Tendsto EDataSpec.roughCutoff atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop.2 fun b => ?_)
    filter_upwards [hlog.eventually_ge_atTop (max 1 b)] with x hx
    change b ≤ EDataSpec.logLog x ^ 2
    have h1 := (le_max_left (1 : ℝ) b).trans hx
    nlinarith [(le_max_right (1 : ℝ) b).trans hx]
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (hsep (4 * C + 1)),
    hcast.eventually (hR.eventually_ge_atTop ((max 1 C)^2)),
    hcast.eventually (hlog.eventually_ge_atTop (C + 1)),
    hcast.eventually (eventually_ge_atTop (max 1 (2 * C)))] with N hs hR hlog hN
  intro q hq hqC χ t ht hd
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNC : 2 * C ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hsqrt : max 1 C ≤ Real.sqrt (EDataSpec.roughCutoff (N : ℝ)) :=
    (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hR)).mpr hR
  have hqR : (q : ℝ) ≤ EDataSpec.roughCutoff (N : ℝ) := by
    have hm : (1 : ℝ) ≤ max 1 C := le_max_left _ _
    nlinarith [le_max_right (1 : ℝ) C]
  let a : ModelPair := ⟨inducingModelCharacter (χ ^ 2), 2 * t⟩
  have ha : EDataSpec.AdmissiblePair (N : ℝ) a := by
    constructor
    · change ((inducingModelCharacter (χ ^ 2)).character.conductor : ℝ) ≤ _
      rw [(DirichletCharacter.isPrimitive_def _).mp (inducingModelCharacter (χ ^ 2)).primitive]
      have hle : (χ ^ 2).conductor ≤ q :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (χ ^ 2).conductor_dvd_level
      exact (show ((χ ^ 2).conductor : ℝ) ≤ q by exact_mod_cast hle).trans
        (hqC.trans ((le_max_right _ _).trans hsqrt))
    · change |2 * t| ≤ (N : ℝ) ^ EDataSpec.logLog (N : ℝ)
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      calc
        2 * |t| ≤ 2 * (C * (N : ℝ) ^ C) := by gcongr
        _ = (2 * C) * (N : ℝ) ^ C := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ C := by gcongr
        _ = (N : ℝ) ^ (C + 1) := by
          rw [Real.rpow_add (by linarith : 0 < (N : ℝ)), Real.rpow_one, mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hlog
  have hzero : EDataSpec.AdmissiblePair (N : ℝ) ModelSpec.zeroPair := by
    constructor
    · change ((1 : DirichletCharacter ℂ 1).conductor : ℝ) ≤ _
      simpa [DirichletCharacter.conductor_one] using (le_max_left (1 : ℝ) C).trans hsqrt
    · change |(0 : ℝ)| ≤ (N : ℝ) ^ EDataSpec.logLog (N : ℝ)
      rw [abs_zero]
      positivity
  by_contra! htlarge
  have hfar : 1 ≤ |ModelSpec.zeroPair.tau - a.tau| := by
    change 1 ≤ |0 - 2 * t|
    rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith
  have hb := hs ModelSpec.zeroPair a hzero ha (Or.inr hfar)
  linarith [(rough_pair_bound χ N t hqR).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num : 0 ≤ (4 : ℝ)))]

private def weight (t : ℝ) (p : ℕ) : ℝ :=
  ‖(1 : ℂ) + archimedeanTwist t p‖ ^ 2 / (p : ℝ)

private theorem weight_nonneg (t : ℝ) (p : ℕ) : 0 ≤ weight t p := by
  unfold weight
  positivity

private theorem weight_continuous (p : ℕ) : Continuous (fun t => weight t p) := by
  unfold weight archimedeanTwist
  fun_prop

private theorem large_finite_subsum {q : ℕ} [NeZero q] (t C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ZMod q) = 1) ∧
      C < ∑ p ∈ S, weight t p := by
  classical
  by_contra! hbound
  -- In logarithmic coordinates the left endpoints are multiples of a period.
  -- At frequency zero any positive spacing works.
  let a : ℝ := if t = 0 then 1 else 2 * Real.pi / |t|
  have ha : 0 < a := by
    dsimp [a]
    split_ifs with h
    · norm_num
    · exact div_pos (by positivity) (abs_pos.mpr h)
  have hat : |t| * a ≤ 2 * Real.pi := by
    dsimp [a]
    split_ifs with h
    · subst t
      simp [Real.pi_pos.le]
    · have habs := abs_pos.mpr h
      field_simp
      ring_nf
      exact le_rfl
  have period (n : ℕ) : Circle.exp (t * (a * (n : ℝ))) = 1 := by
    by_cases ht : t = 0
    · simp [ht]
    by_cases ht' : 0 ≤ t
    · have heq : t * (a * (n : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
        dsimp [a]
        rw [ite_eq_right ht, abs_of_nonneg ht']
        field_simp
      rw [heq]
      exact_mod_cast Circle.exp_int_mul_two_pi (n : ℤ)
    · have heq : t * (a * (n : ℝ)) = -(n : ℝ) * (2 * Real.pi) := by
        dsimp [a]
        rw [ite_eq_right ht, abs_of_neg (lt_of_not_ge ht')]
        field_simp
      rw [heq]
      simp
  let δ := Real.exp (a / 8) - 1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let x (n : ℕ) := Real.exp (a * (n : ℝ))
  have hx (n : ℕ) : 0 < x n := Real.exp_pos _
  have hend (n : ℕ) : (1 + δ) * x n = Real.exp (a * (n : ℝ) + a / 8) := by
    dsimp [δ, x]
    rw [Real.exp_add, show 1 + (Real.exp (a / 8) - 1) = Real.exp (a / 8) by ring, mul_comm]
  let S (n : ℕ) := ProgressionIntervals.Spec.intervalPrimes (1 : ZMod q) δ (x n)
  have hmem {n p : ℕ} (hp : p ∈ S n) :
      x n ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x n ∧ p.Prime ∧ (p : ZMod q) = 1 := by
    obtain ⟨hI, hl, hprime, hclass⟩ := mem_filter.mp hp
    exact ⟨hl, (Nat.le_floor_iff (mul_nonneg (by linarith : 0 ≤ 1 + δ) (hx n).le)).mp (mem_Ioc.mp hI).2,
      hprime, hclass⟩
  have hdisj (i j : ℕ) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    suffices h : ∀ i j : ℕ, i < j → Disjoint (S i) (S j) by
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact h i j hij
      · exact (h j i hij).symm
    intro i j hij
    refine disjoint_left.mpr fun p hi hj => ?_
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hgap : (1 + δ) * x i < x j := by
      rw [hend]
      apply Real.exp_lt_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hij' ha.le]
    exact (not_lt_of_ge ((hmem hj).1.trans (hmem hi).2.1)) hgap
  have hweight {n p : ℕ} (hp : p ∈ S n) : (p : ℝ)⁻¹ ≤ weight t p := by
    obtain ⟨hl, hu, hp', _⟩ := hmem hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.pos
    have hlogL : a * (n : ℝ) ≤ Real.log (p : ℝ) := by
      simpa [x] using Real.log_le_log (hx n) hl
    have hlogU : Real.log (p : ℝ) ≤ a * (n : ℝ) + a / 8 := by
      rw [hend] at hu
      simpa using Real.log_le_log hp0 hu
    let v := t * (Real.log (p : ℝ) - a * (n : ℝ))
    have hv : |v| ≤ Real.pi / 2 := by
      dsimp [v]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlogL)]
      calc
        _ ≤ |t| * (a / 8) := by gcongr; linarith
        _ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hexp : archimedeanTwist t p = (Circle.exp v : ℂ) := by
      rw [archimedeanTwist_eq t p hp'.pos]
      change (Circle.exp (t * Real.log (p : ℝ)) : ℂ) = _
      rw [show t * Real.log (p : ℝ) = t * (a * (n : ℝ)) + v by dsimp [v]; ring,
        Circle.exp_add, period, one_mul]
    have hcos := Real.cos_nonneg_of_mem_Icc (abs_le.mp hv)
    have hre : 1 ≤ ((1 : ℂ) + archimedeanTwist t p).re := by
      rw [hexp, Circle.coe_exp, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
      linarith
    have hn := hre.trans (Complex.re_le_norm _)
    unfold weight
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hp0.le
  obtain ⟨c, hc, hmass⟩ := ProgressionIntervals.reciprocal_mass_lower_bound (q := q) hδ
  have hxt : Tendsto x atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id).comp tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hxt.eventually hmass)
  let m := k + 1
  -- After discarding the initial intervals, the lower bounds form a harmonic tail.
  have hsum : ∀ N : ℕ, (∑ i ∈ range N, (c / a) * (1 / ((m + i : ℕ) : ℝ))) ≤ C := by
    intro N
    have hupper := hbound ((range N).biUnion (fun i => S (m + i))) (by
      intro p hp
      obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
      exact (hmem hp).2.2)
    rw [sum_biUnion (fun i _ j _ hij => hdisj (m + i) (m + j) (by omega))] at hupper
    refine (sum_le_sum fun i _ => ?_).trans hupper
    have hmass' := hk (m + i) (by dsimp [m]; omega) (1 : ZMod q) isUnit_one
    have hlog : Real.log (x (m + i)) = a * ((m + i : ℕ) : ℝ) := Real.log_exp _
    rw [hlog, div_mul_eq_div_div, div_eq_mul_one_div] at hmass'
    exact hmass'.trans (sum_le_sum fun p hp => hweight hp)
  have hs := summable_of_sum_range_le (fun i => by positivity) hsum
  have hs' : Summable (fun i : ℕ => 1 / ((i + m : ℕ) : ℝ)) := by
    simpa only [add_comm m, inv_mul_cancel₀ (div_ne_zero hc.ne' ha.ne'), one_mul, ← mul_assoc]
      using hs.mul_left (c / a)⁻¹
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff m).mp hs')

private theorem eventually_large_for_short_frequency {q : ℕ} [NeZero q] (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ 1 / 2 →
      C < primeDistance N liouvillePhase (fun n => (characterStar χ * twist t) n) := by
  classical
  by_contra! h
  have hbad := frequently_atTop.mp (show ∃ᶠ N : ℕ in atTop,
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ 1 / 2 ∧
        primeDistance N liouvillePhase (fun n => (characterStar χ * twist t) n) ≤ C from h)
  choose N hN χ t ht hd using hbad
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  obtain ⟨t₀, _, φ, hφ, hlim⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).tendsto_subseq
    (fun n => abs_le.mp (ht n))
  -- The primes in class one give a common test for every character at this modulus.
  obtain ⟨S, hS, hlarge⟩ := large_finite_subsum (q := q) t₀ C
  have hsub : ∀ᶠ j : ℕ in atTop, ∀ p ∈ S, p ≤ N (φ j) :=
    S.eventually_all.mpr fun p _ => (hNt.comp hφ.tendsto_atTop).eventually_ge_atTop p
  have hle : ∀ᶠ j : ℕ in atTop, (∑ p ∈ S, weight (t (φ j)) p) ≤ C := by
    filter_upwards [hsub] with j hj
    refine le_trans ?_ (hd (φ j))
    let term (p : ℕ) := ‖(liouvillePhase p : ℂ) -
      (↑((characterStar (χ (φ j)) * twist (t (φ j))) p) : ℂ)‖ ^ 2 / (p : ℝ)
    change _ ≤ ∑ p ∈ (Icc 1 (N (φ j))).filter Nat.Prime, term p
    calc
      _ = ∑ p ∈ S, term p := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hprime, hclass⟩ := hS p hp
        have hcop : p.Coprime q := (ZMod.isUnit_iff_coprime p q).mp (by rw [hclass]; exact isUnit_one)
        dsimp only [weight, term]
        rw [liouville_apply_prime hprime, ShiftLimits.Phase.mul_eval, Circle.coe_mul,
          characterStar_apply_coprime _ _ hprime.pos hcop, hclass, map_one, one_mul,
          ← archimedeanTwist_eq _ _ hprime.pos]
        rw [show (-1 : ℂ) - archimedeanTwist (t (φ j)) p =
          -(1 + archimedeanTwist (t (φ j)) p) by ring, norm_neg]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun p hp => mem_filter.mpr
          ⟨mem_Icc.mpr ⟨(hS p hp).1.one_le, hj p hp⟩, (hS p hp).1⟩)
        (fun p _ _ => by dsimp [term]; positivity)
  have hcont : Continuous (fun u => ∑ p ∈ S, weight u p) := by
    exact continuous_finsetSum _ fun p _ => weight_continuous p
  exact (not_lt_of_ge (le_of_tendsto (hcont.continuousAt.tendsto.comp hlim) hle)) hlarge

theorem noComparison : LiouvilleComparisonSpec.noComparisonStatement := by
  intro hsep C hC
  have hfixed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ Icc 1 ⌊C⌋₊, ∀ [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ 1 / 2 →
        C < primeDistance N liouvillePhase (fun n => (characterStar χ * twist t) n) := by
    refine (Icc 1 ⌊C⌋₊).eventually_all.mpr fun q hq => ?_
    let hq₀ : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    filter_upwards [@eventually_large_for_short_frequency q hq₀ C] with N hN
    intro _
    exact hN
  filter_upwards [eventually_short_frequency hsep hC, hfixed] with N hshort hfixed
  intro q hq hqC χ t ht
  by_contra! hd
  have hsmall := hshort hqC χ t ht hd
  have hmem : q ∈ Icc 1 ⌊C⌋₊ := mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (NeZero.ne q), (Nat.le_floor_iff hC.le).mpr hqC⟩
  exact (not_lt_of_ge hd) (hfixed q hmem χ t hsmall.le)

end

end ArithmeticShiftLaws.LiouvilleComparison
