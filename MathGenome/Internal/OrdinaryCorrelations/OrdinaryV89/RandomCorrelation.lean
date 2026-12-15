import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RandomCorrelation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.PSeries

namespace OrdinaryV89.RandomCorrelation

open MeasureTheory ProbabilityTheory
open Specs.OrdinaryV89.ApSampling
open scoped ENNReal NNReal

noncomputable section

abbrev signValue := RandomCorrelationSpec.signValue
abbrev extendSigns := RandomCorrelationSpec.extendSigns
abbrev randomSign := RandomCorrelationSpec.randomSign
abbrev shiftProduct := @RandomCorrelationSpec.shiftProduct
abbrev correlationMean := @RandomCorrelationSpec.correlationMean
open RandomCorrelationSpec (squarePairs shiftDifferences)

private theorem extend_mul (bits : ℕ → Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    extendSigns bits (m * n) = extendSigns bits m * extendSigns bits n := by
  unfold extendSigns RandomCorrelationSpec.extendSigns
  simp_rw [← Nat.prod_factorization_eq_prod_primeFactors]
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.prod_add_index']
  · intro p
    simp
  · intro p a b
    exact pow_add _ _ _

private theorem extend_abs (bits : ℕ → Bool) (n : ℕ) :
    |extendSigns bits n| = 1 := by
  unfold extendSigns RandomCorrelationSpec.extendSigns
  rw [Finset.abs_prod]
  simp only [abs_pow]
  apply Finset.prod_eq_one
  intro p _
  cases bits p <;> simp [RandomCorrelationSpec.signValue]

theorem extension : RandomCorrelationSpec.Extension := by
  intro bits
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [RandomCorrelationSpec.extendSigns]
  · intro m n hm hn
    change (extendSigns bits (m * n) : ℂ) = (extendSigns bits m : ℂ) * (extendSigns bits n : ℂ)
    rw [extend_mul bits hm hn, Complex.ofReal_mul]
  · intro p hp
    simp [RandomCorrelationSpec.extendSigns, hp.primeFactors, hp.factorization_self]
  · intro n _
    have h := extend_abs bits n
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h

private theorem fair_singleton (b : Bool) : fairBit {b} = (1 / 2 : ℝ≥0∞) := by
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  cases b <;> norm_num [fairBit, bernoulliMeasure_apply, measurableSet_singleton,
    unitInterval.symm, unitInterval.toNNReal, ENNReal.ofReal] <;>
    apply congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
  all_goals
    apply NNReal.eq
    change (1 / 2 : ℝ) = ((1 / 2 : ℝ).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by norm_num)]

theorem finitePrimeLaw : RandomCorrelationSpec.FinitePrimeLaw := by
  intro s w
  obtain ⟨hm, hi, hd⟩ := ApSampling.independentFairDigits
  have hi' := hi.precomp (g := fun p : s => p.val.val) (by
    intro i j hij
    exact Subtype.ext (Subtype.ext hij))
  have he := hi'.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p : s => {w p}) (fun p _ => measurableSet_singleton (w p))
  have hh : (⋂ i ∈ (Finset.univ : Finset s), binaryDigit i.val.val ⁻¹' {w i}) =
      {x | ∀ p : s, binaryDigit p.val.val x = w p} := by ext x; simp
  rw [hh] at he
  rw [he]
  simp_rw [← Measure.map_apply (hm _) (measurableSet_singleton _), hd, fair_singleton,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private theorem product_pos {k : ℕ} (h : Fin (k+1) → ℕ) {n : ℕ} (hn : 0 < n) :
    0 < shiftProduct h n := Finset.prod_pos fun i _ => by omega

theorem squarefreeDivisor : RandomCorrelationSpec.SquarefreeDivisor := by
  intro k h m n hm hn hs
  change IsSquare (shiftProduct h m * shiftProduct h n) at hs
  obtain ⟨d, r, hd, hr, hrd, hsf⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < m + h 0 by omega)
  refine ⟨d, r, hd, hr, hsf, hrd, ?_⟩
  let rest := ∏ i : Fin k, (m + h i.succ)
  have he : shiftProduct h m = (m + h 0) * rest := Fin.prod_univ_succ _
  have hS : IsSquare ((r ^ 2) * (d * (rest * shiftProduct h n))) := by
    convert hs using 1
    rw [he, ← hrd]
    ac_rfl
  have hrest : d ∣ rest * shiftProduct h n := by
    apply hsf.dvd_of_isSquare_mul
    have hh : ∀ p : ℕ, p.Prime → Even ((d * (rest * shiftProduct h n)).factorization p) := by
      intro p hp
      have hh := Nat.isSquare_iff_even_factorization.mp hS p hp
      have hpos : 0 < d * (rest * shiftProduct h n) :=
        Nat.mul_pos hd (Nat.mul_pos (Finset.prod_pos fun i _ => by omega) (product_pos h hn))
      rw [Nat.factorization_mul (pow_ne_zero _ hr.ne') hpos.ne', Nat.factorization_pow] at hh
      simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hh
      rcases hh with ⟨q, hq⟩
      exact ⟨q - r.factorization p, by omega⟩
    exact Nat.isSquare_iff_even_factorization.mpr hh
  rw [← Nat.prod_primeFactors_of_squarefree hsf]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases pp.dvd_mul.mp (hpd.trans hrest) with hpR | hpN
    · obtain ⟨i, _, hpi⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff (fun i : Fin k => m + h i.succ)).mp hpR
      apply dvd_mul_of_dvd_right _ _
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem
        (fun i : Fin k => Int.natAbs ((h i.succ : ℤ) - h 0)) (Finset.mem_univ i))
      apply Int.natCast_dvd.mp
      have hpm : p ∣ m + h 0 := hpd.trans (hrd ▸ dvd_mul_left d (r ^ 2))
      have hh := Int.dvd_sub (Int.natCast_dvd_natCast.mpr hpi)
        (Int.natCast_dvd_natCast.mpr hpm)
      push_cast at hh
      convert hh using 1
      ring
    · exact dvd_mul_of_dvd_left hpN _

private instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ico]

theorem measurable_randomSign (n : ℕ) : Measurable (randomSign n) := by
  unfold randomSign RandomCorrelationSpec.randomSign RandomCorrelationSpec.extendSigns
  apply Finset.measurable_fun_prod
  intro p _
  exact ((measurable_of_finite (RandomCorrelationSpec.signValue)).comp
    (ApSampling.independentFairDigits.1 p)).pow_const _

theorem abs_randomSign (n : ℕ) (x : ℝ) : |randomSign n x| = 1 :=
  extend_abs _ n

private theorem integrable_randomSign (n : ℕ) : Integrable (randomSign n) unitLaw :=
  Integrable.of_bound (measurable_randomSign n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_randomSign])

private theorem integral_sign_pow (p e : ℕ) :
    (∫ x, signValue (binaryDigit p x) ^ e ∂unitLaw) = if Even e then 1 else 0 := by
  obtain ⟨hm, _, hd⟩ := ApSampling.independentFairDigits
  let f : Bool → ℝ := fun b => signValue b ^ e
  change (∫ x, f (binaryDigit p x) ∂unitLaw) = _
  rw [← integral_map (hm p).aemeasurable (measurable_of_finite f).aestronglyMeasurable, hd]
  simp only [fairBit, integral_bernoulliMeasure, f, signValue,
    RandomCorrelationSpec.signValue, ite_true, Bool.false_eq_true, ite_false, one_pow]
  change (1 / 2 : ℝ) * (-1)^e + (1 - 1 / 2) * 1 = _
  by_cases he : Even e
  · simp [he, he.neg_pow]
  · have ho : Odd e := Nat.not_even_iff_odd.mp he
    simp [he, ho.neg_pow]
    norm_num

theorem integral_randomSign (n : ℕ) :
    (∫ x, randomSign n x ∂unitLaw) = if IsSquare n then 1 else 0 := by
  classical
  let s := n.primeFactors
  have hi := ApSampling.independentFairDigits.2.1.precomp (g := fun p : s => p.val)
    Subtype.val_injective
  have he := hi.integral_fun_prod_comp
    (fun p => (ApSampling.independentFairDigits.1 p.val).aemeasurable)
    (f := fun (p : s) b => signValue b ^ n.factorization p.val)
    (fun p => (measurable_of_finite _).aestronglyMeasurable)
  unfold randomSign RandomCorrelationSpec.randomSign RandomCorrelationSpec.extendSigns
  have hprod (x : ℝ) :
      (∏ p ∈ n.primeFactors, RandomCorrelationSpec.signValue (binaryDigit p x) ^ n.factorization p) =
      ∏ p : s, signValue (binaryDigit p.val x) ^ n.factorization p.val :=
    (Finset.prod_coe_sort s (fun p => signValue (binaryDigit p x) ^ n.factorization p)).symm
  simp_rw [hprod]
  rw [he]
  simp_rw [integral_sign_pow]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro p _
    simp [Nat.isSquare_iff_even_factorization.mp h _
      (Nat.prime_of_mem_primeFactors p.property)]
  · have hex : ∃ (p : ℕ) (_ : p.Prime), ¬ Even (n.factorization p) := by
      simpa only [Nat.isSquare_iff_even_factorization, not_forall, not_imp] using h
    obtain ⟨p, _, hodd⟩ := hex
    have hmem : p ∈ s := by
      change p ∈ n.primeFactors
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact fun he => hodd (he ▸ Even.zero)
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨p, hmem⟩ : s)) (ite_eq_right hodd)

theorem secondMomentIdentity : RandomCorrelationSpec.SecondMomentIdentity := by
  classical
  intro k h N _
  let S := Finset.Icc 1 N
  have he (x : ℝ) :
      |correlationMean h N x| ^ 2 =
        (∑ mn ∈ S ×ˢ S, randomSign (shiftProduct h mn.1 * shiftProduct h mn.2) x) /
          (N : ℝ)^2 := by
    rw [sq_abs]
    unfold correlationMean RandomCorrelationSpec.correlationMean
    rw [div_pow, pow_two, Finset.sum_mul_sum, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    exact (extend_mul _ (product_pos h (Finset.mem_Icc.mp hm).1)
      (product_pos h (Finset.mem_Icc.mp hn).1)).symm
  change (∫ x, |correlationMean h N x| ^ 2 ∂unitLaw) = _
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ (fun mn _ => integrable_randomSign _)]
  simp_rw [integral_randomSign]
  congr 1
  unfold squarePairs
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]


/-- The divisor count is bounded by every positive power, up to a constant. -/
private theorem divisor_count_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → (l.divisors.card : ℝ) ≤ C * (l : ℝ)^ε := by
  let T := ⌈(2 : ℝ)^(1 / ε)⌉₊
  let δ : ℝ := (2 : ℝ)^ε - 1
  let K : ℝ := 1 + δ⁻¹
  have hd : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  have hK : 1 ≤ K := le_add_of_nonneg_right (inv_nonneg.mpr hd.le)
  have hKd : 1 ≤ K * δ := by
    dsimp [K]
    rw [add_mul, one_mul, inv_mul_cancel₀ hd.ne']
    linarith
  have hsmall (p e : ℕ) (hp : p.Prime) :
      (e : ℝ) + 1 ≤ K * ((p : ℝ)^ε)^e := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) e
    have hB : 1 + δ = (2 : ℝ)^ε := by dsimp [δ]; ring
    rw [hB] at hb
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hbase := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp2 hε.le
    calc
      (e : ℝ) + 1 ≤ K * (1 + (e : ℝ) * δ) := by
        have := mul_le_mul_of_nonneg_left hKd (Nat.cast_nonneg (α := ℝ) e)
        nlinarith only [this, hK]
      _ ≤ K * ((2 : ℝ)^ε)^e := mul_le_mul_of_nonneg_left hb (by linarith)
      _ ≤ K * ((p : ℝ)^ε)^e := by gcongr
  have hlarge (p e : ℕ) (hp : T ≤ p) : (e : ℝ) + 1 ≤ ((p : ℝ)^ε)^e := by
    have hp' : (2 : ℝ)^(1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have hh := Real.rpow_le_rpow (by positivity) hp' hε.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hε.ne', Real.rpow_one] at hh
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
    norm_num at hb
    exact (by simpa [add_comm] using hb : (e : ℝ) + 1 ≤ (2 : ℝ)^e).trans
      (pow_le_pow_left₀ (by norm_num) hh _)
  refine ⟨K^T, pow_pos (by linarith) _, fun l hl => ?_⟩
  classical
  let s := l.primeFactors
  let a (p : ℕ) := if p < T then K else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  have hprod : (∏ p ∈ s, a p) ≤ K^T := by
    have hf : (s.filter (· < T)).card ≤ T := by
      simpa using Finset.card_le_card (t := Finset.range T)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    dsimp [a]
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hK hf
  calc
    (l.divisors.card : ℝ) = ∏ p ∈ s, ((l.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hl.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ s, a p * ((p : ℝ)^ε)^l.factorization p := by
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
      dsimp [a]
      split_ifs with h
      · exact hsmall p _ (Nat.prime_of_mem_primeFactors hp)
      · simpa using hlarge p (l.factorization p) (Nat.le_of_not_gt h)
    _ = (∏ p ∈ s, a p) * (l : ℝ)^ε := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have he (p : ℕ) : ((p : ℝ)^ε)^l.factorization p =
          ((p : ℝ)^l.factorization p)^ε := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
          Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      simp_rw [he]
      rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      exact congrArg (fun x : ℝ => x ^ ε) (by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hl.ne').symm)
    _ ≤ K^T * (l : ℝ)^ε := by gcongr

private theorem fiber_card_bound {k : ℕ} (h : Fin (k + 1) → ℕ) {N n B : ℕ}
    (hn : 0 < n) (hB : N + h 0 ≤ B) (hD : 0 < shiftDifferences h) :
    ((Finset.Icc 1 N).filter fun m => IsSquare (shiftProduct h m * shiftProduct h n)).card ≤
      (shiftProduct h n * shiftDifferences h).divisors.card * B.sqrt := by
  classical
  let s := (Finset.Icc 1 N).filter fun m => IsSquare (shiftProduct h m * shiftProduct h n)
  let L := shiftProduct h n * shiftDifferences h
  have hL : L ≠ 0 := (Nat.mul_pos (product_pos h hn) hD).ne'
  have hw (m : s) : ∃ d r : ℕ, d ∈ L.divisors ∧ r ∈ Finset.Icc 1 B.sqrt ∧
      r ^ 2 * d = (m : ℕ) + h 0 := by
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp m.property
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    obtain ⟨d, r, hd, hr, _, he, hv⟩ := squarefreeDivisor h m.val n hlo hn hs
    refine ⟨d, r, Nat.mem_divisors.mpr ⟨hv, hL⟩,
      Finset.mem_Icc.mpr ⟨hr, Nat.le_sqrt'.mpr ?_⟩, he⟩
    calc
      r ^ 2 ≤ r ^ 2 * d := Nat.le_mul_of_pos_right _ hd
      _ = m.val + h 0 := he
      _ ≤ N + h 0 := Nat.add_le_add_right hhi _
      _ ≤ B := hB
  choose d r hd hr he using hw
  let f (m : s) : ↑(L.divisors ×ˢ Finset.Icc 1 B.sqrt) :=
    ⟨(d m, r m), Finset.mem_product.mpr ⟨hd m, hr m⟩⟩
  have hf : Function.Injective f := by
    intro m m' hff
    have hd' := congrArg (fun x : ↑(L.divisors ×ˢ Finset.Icc 1 B.sqrt) => x.val.1) hff
    have hr' := congrArg (fun x : ↑(L.divisors ×ˢ Finset.Icc 1 B.sqrt) => x.val.2) hff
    change d m = d m' at hd'
    change r m = r m' at hr'
    apply Subtype.ext
    have hh := he m
    rw [hd', hr', he m'] at hh
    exact Nat.add_right_cancel hh.symm
  simpa [L, Finset.card_product] using Finset.card_le_card_of_injective hf

theorem secondMomentBound : RandomCorrelationSpec.SecondMomentBound := by
  classical
  intro k h hh
  let D : ℕ := 1 + ∑ i, h i
  let E : ℕ := D^(k+1) * shiftDifferences h
  let ε : ℝ := 1 / (8 * (k + 1 : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hD : 0 < D := by dsimp [D]; omega
  have hdiff : 0 < shiftDifferences h := by
    unfold shiftDifferences
    apply Finset.prod_pos
    intro i _
    apply Nat.pos_of_ne_zero
    change Int.natAbs ((h i.succ : ℤ) - h 0) ≠ 0
    intro hz
    have hz' := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
    exact Fin.succ_ne_zero i (hh (by exact_mod_cast hz'))
  have hE : 0 < E := Nat.mul_pos (pow_pos hD _) hdiff
  have hshift (i : Fin (k + 1)) : h i + 1 ≤ D := by
    have hm := Finset.single_le_sum (f := h) (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, hCbound⟩ := divisor_count_bound ε hε
  let C₀ := C * (E : ℝ)^ε * (D : ℝ)^(1 / 2 : ℝ)
  refine ⟨C₀, by dsimp [C₀]; positivity, fun N hN => ?_⟩
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hl (n : ℕ) (hn : n ∈ Finset.Icc 1 N) (i : Fin (k + 1)) : n + h i ≤ D * N := by
    calc
      n + h i ≤ N + h i * N :=
        Nat.add_le_add (Finset.mem_Icc.mp hn).2 (Nat.le_mul_of_pos_right _ hN)
      _ = (h i + 1) * N := by ring
      _ ≤ D * N := Nat.mul_le_mul_right _ (hshift i)
  let s := Finset.Icc 1 N
  let F (n : ℕ) := s.filter fun m => IsSquare (shiftProduct h m * shiftProduct h n)
  have hs' : (squarePairs h N).card = ∑ n ∈ s, (F n).card := by
    calc
      _ = ∑ _ ∈ squarePairs h N, (1 : ℕ) := by simp
      _ = ∑ n ∈ s, ∑ _ ∈ F n, (1 : ℕ) := by
        apply Finset.sum_finset_product_right
        intro p
        simp only [squarePairs, F, s, Finset.mem_filter, Finset.mem_product]
        tauto
      _ = _ := by simp
  have hB : N + h 0 ≤ D * N := hl N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) 0
  have hcount (n : ℕ) (hn : n ∈ s) : ((F n).card : ℝ) ≤
      C₀ * (N : ℝ)^(5 / 8 : ℝ) := by
    let L := shiftProduct h n * shiftDifferences h
    have hn' := (Finset.mem_Icc.mp hn).1
    have hL : 0 < L := Nat.mul_pos (product_pos h hn') hdiff
    have hP : shiftProduct h n ≤ (D * N)^(k+1) := by
      unfold shiftProduct RandomCorrelationSpec.shiftProduct
      simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (k+1))))
        (fun i _ => hl n hn i)
    have hLE : L ≤ E * N^(k+1) := by
      unfold L E
      rw [mul_pow] at hP
      calc
        _ ≤ (D^(k+1) * N^(k+1)) * shiftDifferences h :=
          Nat.mul_le_mul_right _ hP
        _ = _ := by ac_rfl
    have hLP : (L : ℝ)^ε ≤ (E : ℝ)^ε * (N : ℝ)^(1 / 8 : ℝ) := by
      have hle := Real.rpow_le_rpow (Nat.cast_nonneg L)
        (show (L : ℝ) ≤ (E : ℝ) * (N : ℝ)^(k+1 : ℕ) by exact_mod_cast hLE) hε.le
      rw [Real.mul_rpow (Nat.cast_nonneg E) (by positivity), ← Real.rpow_natCast_mul hNr.le] at hle
      convert hle using 3
      push_cast
      dsimp [ε]
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp
    have hR : ((D * N).sqrt : ℝ) ≤ (D : ℝ)^(1 / 2 : ℝ) * (N : ℝ)^(1 / 2 : ℝ) := by
      refine Real.nat_sqrt_le_real_sqrt.trans_eq ?_
      rw [Nat.cast_mul, Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg D) hNr.le]
    have hF : ((F n).card : ℝ) ≤ (L.divisors.card : ℝ) * ((D * N).sqrt : ℝ) := by
      exact_mod_cast fiber_card_bound h hn' hB hdiff
    calc
      _ ≤ _ := hF
      _ ≤ (C * ((E : ℝ)^ε * (N : ℝ)^(1 / 8 : ℝ))) *
          ((D : ℝ)^(1 / 2 : ℝ) * (N : ℝ)^(1 / 2 : ℝ)) := by
        refine mul_le_mul ((hCbound L hL).trans (mul_le_mul_of_nonneg_left hLP hC.le))
          hR (by positivity) (by positivity)
      _ = C₀ * (N : ℝ)^(5 / 8 : ℝ) := by
        dsimp [C₀]
        rw [show (5 / 8 : ℝ) = 1 / 8 + 1 / 2 by norm_num, Real.rpow_add hNr]
        ring
  have hsum : ((squarePairs h N).card : ℝ) ≤ (N : ℝ) * (C₀ * (N : ℝ)^(5 / 8 : ℝ)) := by
    rw [hs', Nat.cast_sum]
    simpa [s, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hcount
  rw [secondMomentIdentity h N hN]
  calc
    _ ≤ ((N : ℝ) * (C₀ * (N : ℝ)^(5 / 8 : ℝ))) / (N : ℝ)^2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by
      rw [show -(3 / 8 : ℝ) = 5 / 8 - 1 by norm_num, Real.rpow_sub_one hNr.ne']
      field_simp

theorem summable_fourth_power_moments {k : ℕ} (h : Fin (k + 1) → ℕ)
    (hh : Function.Injective h) :
    Summable (fun j : ℕ => ∫ x, |correlationMean h (j ^ 4) x| ^ 2 ∂unitLaw) := by
  obtain ⟨C, _, hC⟩ := secondMomentBound h hh
  refine Summable.of_nonneg_of_le
    (f := fun j : ℕ => C * (j : ℝ)^(- (3 / 2 : ℝ)))
    (fun j => integral_nonneg (fun x => sq_nonneg _)) ?_
    ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left C)
  intro j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [correlationMean, RandomCorrelationSpec.correlationMean,
      Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
  · have h := hC (j^4) (pow_pos (Nat.pos_of_ne_zero hj) _)
    push_cast at h
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg j)] at h
    convert h using 3
    norm_num

end
end OrdinaryV89.RandomCorrelation
