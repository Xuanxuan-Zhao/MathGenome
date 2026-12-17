import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ModulusLoss
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineRounding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
open scoped BigOperators
open ComplexShiftLimits.ShiftSpec (Positive Phase)
open ComplexShiftLimits.AffineDataSpec
open ComplexShiftLimits.AffineRoundingSpec

namespace ComplexShiftLimits

noncomputable section
open Classical

private theorem unitPhase_mul_norm (z : ℂ) : (unitPhase z : ℂ) * (‖z‖ : ℂ) = z := by
  by_cases h : z = 0
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp [unitPhase, h, div_mul_cancel₀ _ hn]

private def readPositive (f : Positive → ℂ) (m : ℕ) : ℂ :=
  f ⟨max m 1, by omega⟩

private theorem readPositive_eq (f : Positive → ℂ) (m : Positive) :
    readPositive f m = f m := by
  unfold readPositive
  congr 1
  exact Subtype.ext (max_eq_left m.property)

private theorem multiplicative_prod {f : Positive → ℂ}
    (hf : ShiftSpec.IsMultiplicative f) (h1 : f 1 = 1) {m : ℕ} (hm : 0 < m) :
    readPositive f m = ∏ p ∈ m.primeFactors,
      readPositive f (p ^ m.factorization p) := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => readPositive f (p ^ e))]
  apply Nat.multiplicative_factorization _ _ h1 hm.ne'
  intro x y h
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa [Nat.Coprime] using h
    subst y
    simp [readPositive, h1]
  by_cases hy : y = 0
  · subst y
    have hx : x = 1 := by simpa [Nat.Coprime] using h
    subst x
    simp [readPositive, h1]
  let X : Positive := ⟨x, Nat.pos_of_ne_zero hx⟩
  let Y : Positive := ⟨y, Nat.pos_of_ne_zero hy⟩
  change readPositive f (↑(X * Y) : ℕ) = readPositive f X * readPositive f Y
  simpa only [readPositive_eq] using hf X Y h

private theorem phase_prime (v : ℕ → Circle) {p : ℕ} (hp : p.Prime) :
    ShiftSpec.ofPrimeValues v p = v p := by
  change p.factorization.prod (fun q k => v q ^ k) = v p
  simp [hp.factorization, Finsupp.prod_single_index]

/-- Replacing each coordinate by one endpoint of its interval can increase
a real objective that is affine in each coordinate separately. -/
private theorem roundCoordinates {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (score : (ι → ℝ) → ℝ)
    (ha : ∀ x i, ∃ a b : ℝ, ∀ t, score (Function.update x i t) = a * t + b)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ y, score x ≤ score y ∧ (∀ i ∈ s, y i = -1 ∨ y i = 1) ∧
      (∀ i ∉ s, y i = x i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hxy, hy, hsame⟩ := ih x hx
    obtain ⟨a, b, hab⟩ := ha y i
    have horig : score y = a * y i + b := by simpa using hab (y i)
    have hy' : y i ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [hsame i hi]
      exact hx i
    have hex : ∃ t : ℝ, (t = -1 ∨ t = 1) ∧ score y ≤ score (Function.update y i t) := by
      by_cases h : 0 ≤ a
      · exact ⟨1, Or.inr rfl, by rw [horig, hab]; gcongr; exact hy'.2⟩
      · refine ⟨-1, Or.inl rfl, ?_⟩
        rw [horig, hab, add_le_add_iff_right]
        exact mul_le_mul_of_nonpos_left hy'.1 (le_of_not_ge h)
    obtain ⟨t, ht, hyt⟩ := hex
    refine ⟨Function.update y i t, hxy.trans hyt, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using ht
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa [Function.update_of_ne hji] using hy j hj
    · intro j hj
      have hj' := not_or.mp (mt mem_insert.mpr hj)
      rw [Function.update_of_ne hj'.1, hsame j hj'.2]

private theorem prod_update {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (i : ι) :
    ∃ a b : ℝ, ∀ t, (∏ j ∈ s, Function.update x i t j) = a * t + b := by
  by_cases h : i ∈ s
  · refine ⟨∏ j ∈ s.erase i, x j, 0, fun t => ?_⟩
    rw [← prod_erase_mul _ _ h, Function.update_self, add_zero]
    congr 1
    exact prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  · refine ⟨0, ∏ j ∈ s, x j, fun t => ?_⟩
    simp only [zero_mul, zero_add]
    exact prod_congr rfl fun j hj => Function.update_of_ne ((show j ≠ i from fun e => h (e ▸ hj))) _ _

private theorem sum_prod_update {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (indices : α → Finset ι) (coeff : α → ℝ) (x : ι → ℝ) (i : ι) :
    ∃ a b : ℝ, ∀ t,
      (∑ n ∈ s, coeff n * ∏ j ∈ indices n, Function.update x i t j) = a * t + b := by
  choose a b hab using fun n => prod_update (indices n) x i
  refine ⟨∑ n ∈ s, coeff n * a n, ∑ n ∈ s, coeff n * b n, fun t => ?_⟩
  simp only [hab, mul_add, sum_add_distrib, sum_mul, mul_assoc]

private theorem correlation_le_affineNorm_mean {k : ℕ} {q : Positive}
    (forms : AffineForms k) (row : AffineRow k q) (N : Positive) (j : Fin k) :
    ‖affineCorrelation forms row N‖ ≤
      (∑ n ∈ Icc 1 (N : ℕ),
        ModulusLossSpec.affineNorm (forms.slope j) (forms.intercept j) (row.functions j) n) /
        (N : ℕ) := by
  rw [affineCorrelation, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  unfold affineSummand
  split_ifs with h
  · rw [norm_mul, Complex.norm_prod]
    have hj := h j
    simp only [ModulusLossSpec.affineNorm, affineArgument, dite_eq_left
      (show 0 < ((forms.slope j : ℕ) : ℤ) * (n : ℤ) + forms.intercept j from hj)]
    calc
      _ ≤ ∏ i, ‖row.functions i ⟨_, Int.pos_iff_toNat_pos.mp (h i)⟩‖ :=
        mul_le_of_le_one_left (by positivity) (row.weightBounded _)
      _ ≤ _ := by
        change _ ≤ ‖row.functions j ⟨(affineArgument forms j (n : ℤ)).toNat,
          Int.pos_iff_toNat_pos.mp (h j)⟩‖
        simpa only [prod_singleton] using
          (prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr (mem_univ j))
            (fun _ _ => norm_nonneg _) (fun i _ _ => row.bounded i _))
  · simp only [norm_zero, ModulusLossSpec.affineNorm]
    split <;> positivity

/-- The correction at a small prime uses its exact valuation below the cap and
is zero on multiples of the capped power. -/
private def smallCorrection (f : Positive → ℂ) (p J : ℕ) (m : ℤ) : ℂ :=
  ∑ e ∈ range J,
    if (↑(p ^ e) : ℤ) ∣ m ∧ ¬ (↑(p ^ (e + 1)) : ℤ) ∣ m then
      readPositive f (p ^ e) / (unitPhase (readPositive f p) : ℂ) ^ e
    else 0

private theorem smallCorrection_periodic (f : Positive → ℂ) (p J : ℕ) :
    Function.Periodic (smallCorrection f p J) ((p ^ J : ℕ) : ℤ) := by
  intro m
  apply sum_congr rfl
  intro e he
  have dvd_iff (d : ℕ) (hd : d ≤ J) :
      (↑(p ^ d) : ℤ) ∣ m + ↑(p ^ J) ↔ (↑(p ^ d) : ℤ) ∣ m := by
    have hdvd : (↑(p ^ d) : ℤ) ∣ ↑(p ^ J) := by
      exact_mod_cast pow_dvd_pow p hd
    exact ⟨fun h => by simpa using dvd_sub h hdvd, fun h => dvd_add h hdvd⟩
  simp only [dvd_iff e (by simpa using (mem_range.mp he).le),
    dvd_iff (e + 1) (mem_range.mp he)]

private theorem smallCorrection_norm (f : Positive → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1)
    (p J : ℕ) (m : ℤ) : ‖smallCorrection f p J m‖ ≤ 1 := by
  unfold smallCorrection
  by_cases h : ∃ e ∈ range J, (↑(p ^ e) : ℤ) ∣ m ∧ ¬ (↑(p ^ (e + 1)) : ℤ) ∣ m
  · obtain ⟨e, he, he'⟩ := h
    rw [sum_eq_single e]
    · simpa only [ite_eq_left he', norm_div, norm_pow, Circle.norm_coe, one_pow, div_one,
        readPositive] using hf ⟨max (p ^ e) 1, by omega⟩
    · intro b hb hbe
      apply ite_eq_right
      intro h'
      have hcontra {a b : ℕ} (hab : a + 1 ≤ b)
          (h₁ : (↑(p ^ b) : ℤ) ∣ m) (h₂ : ¬ (↑(p ^ (a + 1)) : ℤ) ∣ m) : False :=
        h₂ ((by exact_mod_cast pow_dvd_pow p hab : (↑(p ^ (a + 1)) : ℤ) ∣ ↑(p ^ b)).trans h₁)
      rcases lt_or_gt_of_ne hbe with hlt | hgt
      · exact hcontra hlt he'.1 h'.2
      · exact hcontra hgt h'.1 he'.2
    · exact fun h => (h he).elim
  · have hz : (∑ e ∈ range J,
        if (↑(p ^ e) : ℤ) ∣ m ∧ ¬ (↑(p ^ (e + 1)) : ℤ) ∣ m then
          readPositive f (p ^ e) / (unitPhase (readPositive f p) : ℂ) ^ e else 0) = 0 :=
      sum_eq_zero fun e he => ite_eq_right fun hh => h ⟨e, he, hh⟩
    rw [hz, norm_zero]
    exact zero_le_one

private theorem smallCorrection_eval (f : Positive → ℂ) {p J : ℕ} (hp : p.Prime)
    {m : ℤ} (hm : 0 < m) (hcap : m.toNat.factorization p < J) :
    smallCorrection f p J m =
      readPositive f (p ^ m.toNat.factorization p) /
        (unitPhase (readPositive f p) : ℂ) ^ m.toNat.factorization p := by
  have hm' : m.toNat ≠ 0 := (Int.pos_iff_toNat_pos.mp hm).ne'
  have dvd_iff (e : ℕ) : (↑(p ^ e) : ℤ) ∣ m ↔ e ≤ m.toNat.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hm']
    conv_lhs => rw [← Int.toNat_of_nonneg hm.le]
    exact Int.natCast_dvd_natCast
  unfold smallCorrection
  simp only [dvd_iff]
  rw [sum_eq_single (m.toNat.factorization p)]
  · simp
  · intro b hb hne
    exact ite_eq_right (by omega)
  · simp [hcap]

private def smallPrimes (Y : ℕ) : Finset ℕ := (Icc 1 Y).filter Nat.Prime

private def correctedWeight {k : ℕ} {q : Positive}
    (forms : AffineForms k) (row : AffineRow k q) (Y J : ℕ) (n : ℤ) : ℂ :=
  row.weight n * ∏ j, ∏ p ∈ smallPrimes Y,
    smallCorrection (row.functions j) p J (affineArgument forms j n)

private theorem correctedWeight_bounded {k : ℕ} {q : Positive}
    (forms : AffineForms k) (row : AffineRow k q) (Y J : ℕ) (n : ℤ) :
    ‖correctedWeight forms row Y J n‖ ≤ 1 := by
  simp only [correctedWeight, norm_mul, Complex.norm_prod]
  refine (mul_le_of_le_one_left (by positivity) (row.weightBounded n)).trans ?_
  exact prod_le_one₀ (fun _ _ => by positivity) fun j _ =>
    prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ =>
      smallCorrection_norm _ (row.bounded j) p J _

private theorem correctedWeight_periodic {k : ℕ} {q : Positive}
    (forms : AffineForms k) (row : AffineRow k q) (Y J Q : ℕ) (hq : (q : ℕ) ∣ Q)
    (hp : ∀ p ∈ smallPrimes Y, p ^ J ∣ Q) :
    Function.Periodic (correctedWeight forms row Y J) (Q : ℤ) := by
  intro n
  obtain ⟨d, hd⟩ := hq
  have hw := row.periodic.nat_mul d n
  have hQ : (Q : ℤ) = (d : ℤ) * ((q : ℕ) : ℤ) := by exact_mod_cast hd.trans (mul_comm _ _)
  rw [← hQ] at hw
  simp only [correctedWeight, hw]
  congr 1
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro p hp'
  obtain ⟨d, hd⟩ := hp p hp'
  have hshift : affineArgument forms j (n + (Q : ℤ)) =
      affineArgument forms j n + (((forms.slope j : ℕ) * d : ℕ) : ℤ) * ↑(p ^ J) := by
    simp only [affineArgument, hd, Nat.cast_mul]
    ring
  rw [hshift]
  exact (smallCorrection_periodic _ p J).nat_mul _ _

private def thresholdPower (Y J p : ℕ) : ℕ := p ^ (if p ≤ Y then J else 2)

private theorem choose_thresholds {ε : ℝ} (hε : 0 < ε) :
    ∃ Y J : ℕ, 0 < J ∧ ∀ T : ℕ,
      (∑ p ∈ smallPrimes T, 1 / (thresholdPower Y J p : ℝ)) ≤ ε := by
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hs (Metric.ball 0 (ε / 2))
    (Metric.ball_mem_nhds _ (by positivity))
  let Y := s.sup id
  have hy (T : ℕ) :
      (∑ p ∈ (smallPrimes T).filter (fun p => ¬p ≤ Y), 1 / (p : ℝ)^2) < ε / 2 := by
    have hd : Disjoint ((smallPrimes T).filter (fun p => ¬p ≤ Y)) s := by
      rw [disjoint_left]
      exact fun p hp hps => (mem_filter.mp hp).2 (le_sup (f := id) hps)
    have hh := hs _ hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num)).const_mul (Y : ℝ)
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp (by simpa only [mul_zero] using ht)
    (ε / 2) (by positivity)
  let J := J₀ + 1
  have hJ : (Y : ℝ) * (1 / 2 : ℝ)^J ≤ ε / 2 := by
    have := hJ₀ J (by dsimp [J]; omega)
    simpa [Real.dist_eq, abs_of_nonneg (by positivity :
      0 ≤ (Y : ℝ) * (1 / 2 : ℝ)^J)] using this.le
  refine ⟨Y, J, by dsimp [J]; omega, fun T => ?_⟩
  have hc : (((smallPrimes T).filter (fun p => p ≤ Y)).card : ℝ) ≤ Y := by
    exact_mod_cast (show ((smallPrimes T).filter (fun p => p ≤ Y)).card ≤ Y from by
      calc
        _ ≤ (Icc 1 Y).card := card_le_card fun p hp => by
          simp only [smallPrimes, mem_filter, mem_Icc] at hp ⊢
          omega
        _ = Y := by simp [Nat.card_Icc])
  have hlo :
      (∑ p ∈ (smallPrimes T).filter (fun p => p ≤ Y), 1 / (thresholdPower Y J p : ℝ))
        ≤ ε / 2 := by
    refine (sum_le_card_nsmul _ _ ((1 / 2 : ℝ)^J) fun p hp => ?_).trans ?_
    · have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      rw [thresholdPower, ite_eq_left (mem_filter.mp hp).2, Nat.cast_pow, ← one_div_pow]
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      gcongr
    · rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hJ
  rw [← sum_filter_add_sum_filter_not (smallPrimes T) (fun p => p ≤ Y)]
  have hhi :
      (∑ p ∈ (smallPrimes T).filter (fun p => ¬p ≤ Y), 1 / (thresholdPower Y J p : ℝ))
        ≤ ε / 2 := by
    convert (hy T).le using 1
    apply sum_congr rfl
    intro p hp
    simp only [thresholdPower, ite_eq_right (mem_filter.mp hp).2, Nat.cast_pow]
  linarith

private def exceptional {k : ℕ} (forms : AffineForms k) (Y J N T : ℕ) : Finset ℕ :=
  (univ : Finset (Fin k)).biUnion fun j =>
    (smallPrimes T).biUnion fun p => (Icc 1 N).filter fun n =>
      0 < affineArgument forms j (n : ℤ) ∧
        thresholdPower Y J p ∣ (affineArgument forms j (n : ℤ)).toNat

private theorem affine_height {k : ℕ} (forms : AffineForms k) :
    ∃ B : ℕ, 0 < B ∧ ∀ (N : Positive) (n : ℕ), n ≤ N → ∀ j,
      (affineArgument forms j (n : ℤ)).toNat ≤ B * (N : ℕ) := by
  let B := 1 + ∑ j, ((forms.slope j : ℕ) + (forms.intercept j).natAbs)
  refine ⟨B, by dsimp [B]; omega, fun N n hn j => ?_⟩
  have hB : (forms.slope j : ℕ) + (forms.intercept j).natAbs ≤ B := by
    dsimp [B]
    exact (single_le_sum (f := fun i => (forms.slope i : ℕ) + (forms.intercept i).natAbs)
      (fun i _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _)
  have hN : (1 : ℤ) ≤ (N : ℕ) := by exact_mod_cast N.property
  have h1 : ((forms.intercept j).natAbs : ℤ) ≤
      ((forms.intercept j).natAbs : ℤ) * ((N : ℕ) : ℤ) := by
    exact le_mul_of_one_le_right (by positivity) hN
  have h2 : ((forms.slope j : ℕ) : ℤ) * (n : ℤ) ≤
      ((forms.slope j : ℕ) : ℤ) * ((N : ℕ) : ℤ) := by gcongr
  have h3 : ((forms.slope j : ℕ) : ℤ) + ((forms.intercept j).natAbs : ℤ) ≤ (B : ℤ) := by
    exact_mod_cast hB
  have h4 := mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg (N : ℕ))
  rw [add_mul] at h4
  rw [Int.toNat_le]
  push_cast
  unfold affineArgument
  linarith [Int.le_natAbs (a := forms.intercept j)]

/-- Positive affine readings are distinct for each form, so those divisible by
a given power can be counted among its positive multiples up to the common height. -/
private theorem exceptional_bound {k : ℕ} (forms : AffineForms k)
    (N : Positive) (Y J B : ℕ)
    (hheight : ∀ n ≤ (N : ℕ), ∀ j, (affineArgument forms j (n : ℤ)).toNat ≤ B * (N : ℕ)) :
    ((exceptional forms Y J N (B * (N : ℕ))).card : ℝ) / (N : ℕ) ≤
      (k : ℝ) * B * ∑ p ∈ smallPrimes (B * (N : ℕ)), 1 / (thresholdPower Y J p : ℝ) := by
  let T := B * (N : ℕ)
  have hcount (j : Fin k) (p : ℕ) (hp : p ∈ smallPrimes T) :
      ((Icc 1 (N : ℕ)).filter fun (n : ℕ) => 0 < affineArgument forms j (n : ℤ) ∧
          thresholdPower Y J p ∣ (affineArgument forms j (n : ℤ)).toNat).card
        ≤ T / thresholdPower Y J p := by
    let d := thresholdPower Y J p
    have hd : 0 < d := pow_pos (mem_filter.mp hp).2.pos _
    let m (n : ℕ) := (affineArgument forms j (n : ℤ)).toNat
    let f (n : ℕ) := m n / d
    suffices h : _ ≤ (Icc 1 (T / d)).card by simpa [Nat.card_Icc] using h
    apply card_le_card_of_injOn f
    · intro n hn
      have hn' := mem_filter.mp hn
      rw [coe_Icc, Set.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right (hheight n (mem_Icc.mp hn'.1).2 j)⟩
      have he := Nat.div_mul_cancel hn'.2.2
      have hm := Int.pos_iff_toNat_pos.mp hn'.2.1
      change 0 < m n at hm
      change m n / d * d = m n at he
      change 1 ≤ m n / d
      by_contra! hh
      have hz : m n / d = 0 := by simpa only [Nat.lt_one_iff] using hh
      rw [hz, zero_mul] at he
      exact hm.ne' he.symm
    · intro x hx y hy hxy
      have hx' := (mem_filter.mp (show x ∈ _ from hx)).2
      have hy' := (mem_filter.mp (show y ∈ _ from hy)).2
      have hmxy : m x = m y := by
        change m x / d = m y / d at hxy
        have hd₁ : d ∣ m x := hx'.2
        have hd₂ : d ∣ m y := hy'.2
        exact (Nat.div_mul_cancel hd₁).symm.trans
          ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel hd₂))
      have hZ : affineArgument forms j (x : ℤ) = affineArgument forms j (y : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hmxy
        simpa only [m, Int.toNat_of_nonneg hx'.1.le, Int.toNat_of_nonneg hy'.1.le] using this
      unfold affineArgument at hZ
      have hh := mul_left_cancel₀ (show ((forms.slope j : ℕ) : ℤ) ≠ 0 by positivity)
        (add_right_cancel hZ)
      exact_mod_cast hh
  have hcard : ((exceptional forms Y J N T).card : ℝ) ≤
      ∑ _j : Fin k, ∑ p ∈ smallPrimes T, (T : ℝ) / (thresholdPower Y J p : ℝ) := by
    unfold exceptional
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro j _
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun p hp => (Nat.cast_le.mpr (hcount j p hp)).trans Nat.cast_div_le
  rw [div_le_iff₀ (show (0 : ℝ) < (N : ℕ) by positivity)]
  refine hcard.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, T]
  simp_rw [div_eq_mul_inv, one_mul, ← mul_sum]
  ring

private def localFactor (f : Positive → ℂ) (Y m p : ℕ) : ℂ :=
  if p ≤ Y then readPositive f (p ^ m.factorization p)
  else unitPhase (readPositive f p)

private def largeFactors (Y m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => ¬p ≤ Y

private theorem split_prime_product (f : Positive → ℂ) (Y m : ℕ) (x : ℕ → ℝ) :
    (∏ p ∈ m.primeFactors, localFactor f Y m p * (if p ≤ Y then 1 else (x p : ℂ))) =
      (∏ p ∈ m.primeFactors, localFactor f Y m p) * ↑(∏ p ∈ largeFactors Y m, x p) := by
  rw [prod_mul_distrib, Complex.ofReal_prod, largeFactors, prod_filter]
  congr 1
  apply prod_congr rfl
  intro p _
  split <;> simp_all

private theorem original_factor (f : Positive → ℂ) (hf : ShiftSpec.IsMultiplicative f)
    (h1 : f 1 = 1) (Y m : ℕ) (hm : 0 < m)
    (hg : ∀ p ∈ largeFactors Y m, m.factorization p < 2) :
    readPositive f m = (∏ p ∈ m.primeFactors, localFactor f Y m p) *
      ↑(∏ p ∈ largeFactors Y m, ‖readPositive f p‖) := by
  rw [← split_prime_product, multiplicative_prod hf h1 hm]
  apply prod_congr rfl
  intro p hp
  by_cases h : p ≤ Y
  · simp [localFactor, h]
  · have hv : m.factorization p = 1 := by
      have hh := hg p (mem_filter.mpr ⟨hp, h⟩)
      have hp' := Nat.mem_primeFactors.mp hp
      have hl := hp'.1.dvd_iff_one_le_factorization hm.ne' |>.mp hp'.2.1
      omega
    simp [localFactor, h, hv, unitPhase_mul_norm]

private def signedPrime (f : Positive → ℂ) (Y : ℕ) (x : ℕ → ℝ) (p : ℕ) : Circle :=
  if Y < p ∧ x p = -1 then - unitPhase (readPositive f p)
  else unitPhase (readPositive f p)

private theorem signedPrime_coe (f : Positive → ℂ) {Y p : ℕ} (x : ℕ → ℝ)
    (hx : Y < p → x p = -1 ∨ x p = 1) :
    (signedPrime f Y x p : ℂ) =
      (unitPhase (readPositive f p) : ℂ) * (if p ≤ Y then 1 else (x p : ℂ)) := by
  by_cases h : p ≤ Y
  · simp [signedPrime, h, not_lt.mpr h]
  · rcases hx (lt_of_not_ge h) with hn | h1
    · simp [signedPrime, lt_of_not_ge h, hn, h]
    · norm_num [signedPrime, lt_of_not_ge h, h1, h]

private theorem corrected_factor (f : Positive → ℂ) (h1 : f 1 = 1)
    (Y J : ℕ) (m : ℤ) (hm : 0 < m) (x : ℕ → ℝ)
    (hs : ∀ p ∈ smallPrimes Y, m.toNat.factorization p < J)
    (hg : ∀ p ∈ largeFactors Y m.toNat, m.toNat.factorization p < 2)
    (hx : ∀ p ∈ largeFactors Y m.toNat, x p = -1 ∨ x p = 1) :
    (∏ p ∈ smallPrimes Y, smallCorrection f p J m) *
        (ShiftSpec.ofPrimeValues (signedPrime f Y x) m.toNat : ℂ) =
      (∏ p ∈ m.toNat.primeFactors, localFactor f Y m.toNat p) *
        ↑(∏ p ∈ largeFactors Y m.toNat, x p) := by
  let s := m.toNat.primeFactors
  have hsub : s.filter (fun p => p ≤ Y) ⊆ smallPrimes Y := fun p hp => by
    have hh := mem_filter.mp hp
    have prime := (Nat.mem_primeFactors.mp hh.1).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.pos, hh.2⟩, prime⟩
  have hprod : (∏ p ∈ s, if p ≤ Y then smallCorrection f p J m else 1) =
      ∏ p ∈ smallPrimes Y, smallCorrection f p J m := by
    rw [← prod_filter]
    apply prod_subset hsub
    intro p hp hnot
    have hval : m.toNat.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hnot (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp hp).2, hd, (Int.pos_iff_toNat_pos.mp hm).ne'⟩,
        (mem_Icc.mp (mem_filter.mp hp).1).2⟩)
    rw [smallCorrection_eval f (mem_filter.mp hp).2 hm (hs p hp), hval]
    simp [readPositive, h1]
  have hphase :
      (ShiftSpec.ofPrimeValues (signedPrime f Y x) m.toNat : ℂ) =
        ∏ p ∈ s, (signedPrime f Y x p : ℂ) ^ m.toNat.factorization p := by
    change ((m.toNat.factorization.prod fun p e => signedPrime f Y x p ^ e : Circle) : ℂ) = _
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    change Circle.coeHom (∏ p ∈ s, signedPrime f Y x p ^ m.toNat.factorization p) = _
    rw [map_prod]
    simp only [map_pow]
    rfl
  rw [← hprod, hphase, ← prod_mul_distrib, ← split_prime_product]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  by_cases h : p ≤ Y
  · have hps : p ∈ smallPrimes Y := hsub (mem_filter.mpr ⟨hp, h⟩)
    simp only [ite_eq_left h, localFactor, mul_one]
    rw [smallCorrection_eval f hp'.1 hm (hs p hps),
      signedPrime_coe f x (fun hh => (hh.not_ge h).elim), ite_eq_left h, mul_one]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Circle.coe_ne_zero _))
  · have hpg : p ∈ largeFactors Y m.toNat := mem_filter.mpr ⟨hp, h⟩
    have hval : m.toNat.factorization p = 1 := by
      have hlo := (hp'.1.dvd_iff_one_le_factorization hp'.2.2).mp hp'.2.1
      have hhi := hg p hpg
      omega
    simp only [ite_eq_right h, localFactor, one_mul, hval, pow_one]
    rw [signedPrime_coe f x (fun _ => hx p hpg), ite_eq_right h]

private theorem primeDistance_signed (f : Positive → ℂ) (Y N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ p ∈ (smallPrimes N).filter (fun p => ¬p ≤ Y), x p = -1 ∨ x p = 1) :
    ShiftSpec.delta N (ShiftSpec.ofPrimeValues (signedPrime f Y x)) (canonicalPhase f) =
      ∑ p ∈ (smallPrimes N).filter (fun p => ¬p ≤ Y), (2 / (p : ℝ)) * (1 - x p) := by
  change (∑ p ∈ smallPrimes N, _) = _
  rw [← sum_filter_add_sum_filter_not (smallPrimes N) (fun p => p ≤ Y)]
  have hzero : (∑ p ∈ (smallPrimes N).filter (fun p => p ≤ Y),
        ‖(ShiftSpec.ofPrimeValues (signedPrime f Y x) p : ℂ) - ↑(canonicalPhase f p)‖ ^ 2 /
          (p : ℝ)) = 0 := by
    apply sum_eq_zero
    intro p hp
    have hp' : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    have h := (mem_filter.mp hp).2
    rw [canonicalPhase, phase_prime _ hp', phase_prime _ hp']
    simp [signedPrime, not_lt.mpr h, readPositive]
  rw [hzero, zero_add]
  apply sum_congr rfl
  intro p hp
  have hp' : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have h := lt_of_not_ge (mem_filter.mp hp).2
  rw [canonicalPhase, phase_prime _ hp', phase_prime _ hp']
  change ‖(signedPrime f Y x p : ℂ) - ↑(unitPhase (readPositive f p))‖ ^ 2 /
    (p : ℝ) = _
  rcases hx p hp with hn | hone
  · simp only [signedPrime, h, hn, and_self, ↓reduceIte, Circle.coe_neg]
    have he : -(unitPhase (readPositive f p) : ℂ) - ↑(unitPhase (readPositive f p)) =
        (-2 : ℂ) * ↑(unitPhase (readPositive f p)) := by ring
    rw [he, norm_mul, Circle.norm_coe]
    simp only [mul_one, norm_neg, Complex.norm_ofNat]
    ring
  · norm_num [signedPrime, hone]

private def prefixSum (s : Finset ℕ) (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ s, f n) / (N : ℂ)

private theorem prefixSum_norm (s : Finset ℕ) (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ 1) :
    ‖prefixSum s N f‖ ≤ (s.card : ℝ) / N := by
  rw [prefixSum, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hf)

private theorem prefixSum_sdiff (s bad : Finset ℕ) (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ 1) :
    ‖prefixSum s N f - prefixSum (s \ bad) N f‖ ≤ (bad.card : ℝ) / N := by
  have hh := sum_sdiff (s₁ := s ∩ bad) (s₂ := s) (f := f) inter_subset_left
  rw [sdiff_inter_self_left] at hh
  have he : prefixSum s N f - prefixSum (s \ bad) N f = prefixSum (s ∩ bad) N f := by
    unfold prefixSum
    rw [← sub_div, ← hh, add_sub_cancel_left]
  rw [he]
  exact (prefixSum_norm _ _ _ fun n hn => hf n (mem_inter.mp hn).1).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity))

private theorem projected_sub_le (rot z w : ℂ) (hrot : ‖rot‖ = 1) :
    (rot * z).re - (rot * w).re ≤ ‖z - w‖ := by
  rw [← Complex.sub_re, ← mul_sub]
  simpa only [norm_mul, hrot, one_mul] using Complex.re_le_norm (rot * (z - w))

private theorem roundScore {ι : Type*} [DecidableEq ι] (S D : Finset ι)
    (g : Finset ℕ) (A : ℕ → Finset ι) (a : ℕ → ℝ) (d : ι → ℝ) (penaltyWeight : ℝ)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ y : ι → ℝ, (∀ i ∈ S, y i = -1 ∨ y i = 1) ∧
      (∑ n ∈ g, a n * ∏ i ∈ A n, x i) - penaltyWeight * (∑ i ∈ D, d i * (1 - x i)) ≤
      (∑ n ∈ g, a n * ∏ i ∈ A n, y i) - penaltyWeight * (∑ i ∈ D, d i * (1 - y i)) := by
  let score (z : ι → ℝ) := (∑ n ∈ g, a n * ∏ i ∈ A n, z i) -
    penaltyWeight * (∑ i ∈ D, d i * (1 - z i))
  have ha (z : ι → ℝ) (i : ι) : ∃ a b : ℝ, ∀ t, score (Function.update z i t) = a * t + b := by
    obtain ⟨a₁, b₁, h₁⟩ := sum_prod_update g A a z i
    obtain ⟨a₂, b₂, h₂⟩ := sum_prod_update D (fun j => {j}) d z i
    simp only [prod_singleton] at h₂
    refine ⟨a₁ + penaltyWeight * a₂,
      b₁ - penaltyWeight * (∑ j ∈ D, d j) + penaltyWeight * b₂, fun t => ?_⟩
    simp only [score, mul_sub, sum_sub_distrib, mul_one, h₁, h₂]
    ring
  obtain ⟨y, hy, hs, _⟩ := roundCoordinates S score ha x hx
  exact ⟨y, hs, hy⟩

set_option maxHeartbeats 800000 in
/-- Fix all signs by increasing the rotated correlation on the retained rows
minus a penalty for the sum of the squared prime distances. -/
theorem affineRounding : AffineRoundingSpec.affineRoundingStatement := by
  intro k forms q δ hδ
  obtain ⟨B, hB, hheight⟩ := affine_height forms
  have hε : 0 < δ / (8 * (k : ℝ) * B) := by
    have := forms.positiveArity
    positivity
  obtain ⟨Y, J, hJ, hthreshold⟩ := choose_thresholds hε
  let P := ∏ p ∈ smallPrimes Y, p ^ J
  have hP : 0 < P := prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  let Q : Positive := ⟨(q : ℕ) * P, mul_pos q.property hP⟩
  have hq : (q : ℕ) ∣ (Q : ℕ) := dvd_mul_right _ _
  have hperiod (p : ℕ) (hp : p ∈ smallPrimes Y) : p ^ J ∣ (Q : ℕ) :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
  have hmod (j : Fin k) := modulusLoss δ hδ (forms.slope j)
  choose C hC hmod using hmod
  let K : ℝ := 2 * ∑ j, C j
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (sum_nonneg fun j _ => hC j)
  let penaltyWeight : ℝ := δ / (8 * (K + 1))
  have hpenaltyWeight : 0 < penaltyWeight := by dsimp [penaltyWeight]; positivity
  have hpenaltyBudget : penaltyWeight * K ≤ δ / 8 := by
    have he : penaltyWeight * (K + 1) = δ / 8 := by
      dsimp [penaltyWeight]
      field_simp
    linarith
  refine ⟨Q, 1 / penaltyWeight, hq, by positivity, ?_⟩
  intro N row hc
  let T := B * (N : ℕ)
  let I := Icc 1 (N : ℕ)
  let bad := exceptional forms Y J N T
  let good := I \ bad
  have hbad : (bad.card : ℝ) / (N : ℕ) ≤ δ / 8 := by
    have hkB : 0 < (k : ℝ) * B := by
      have := forms.positiveArity
      positivity
    calc
      _ ≤ (k : ℝ) * B * ∑ p ∈ smallPrimes T, 1 / (thresholdPower Y J p : ℝ) :=
        exceptional_bound forms N Y J B (hheight N)
      _ ≤ (k : ℝ) * B * (δ / (8 * (k : ℝ) * B)) :=
        mul_le_mul_of_nonneg_left (hthreshold T) hkB.le
      _ = _ := by
        have hk : (k : ℝ) ≠ 0 := by
          have := forms.positiveArity
          positivity
        field_simp
  let m (j : Fin k) (n : ℕ) := affineArgument forms j (n : ℤ)
  have hheight' (n : ℕ) (hn : n ∈ I) (j : Fin k) : (m j n).toNat ≤ T :=
    hheight N n (mem_Icc.mp hn).2 j
  have hcap (n : ℕ) (hn : n ∈ good) (j : Fin k) (hm : 0 < m j n) {p : ℕ}
      (hp : p.Prime) :
      (m j n).toNat.factorization p < (if p ≤ Y then J else 2) := by
    by_cases h : p ≤ T
    · by_contra! hge
      have hd := (hp.pow_dvd_iff_le_factorization (Int.pos_iff_toNat_pos.mp hm).ne').mpr hge
      exact (mem_sdiff.mp hn).2 (mem_biUnion.mpr ⟨j, mem_univ j,
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, h⟩, hp⟩,
          mem_filter.mpr ⟨(mem_sdiff.mp hn).1, hm, hd⟩⟩⟩)
    · have hz : (m j n).toNat.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        fun hd => h ((Nat.le_of_dvd (Int.pos_iff_toNat_pos.mp hm) hd).trans
          (hheight' n (mem_sdiff.mp hn).1 j))
      rw [hz]
      split <;> omega
  let indices (n : ℕ) : Finset (Σ _ : Fin k, ℕ) :=
    univ.sigma (fun j => largeFactors Y (m j n).toNat)
  let primes := (smallPrimes N).filter (fun p => ¬p ≤ Y)
  let D : Finset (Σ _ : Fin k, ℕ) := univ.sigma (fun _ => primes)
  let S : Finset (Σ _ : Fin k, ℕ) := D ∪ good.biUnion indices
  let coeff (n : ℕ) : ℂ :=
    if ∀ j, 0 < m j n then row.weight (n : ℤ) *
      ∏ j, ∏ p ∈ (m j n).toNat.primeFactors,
        localFactor (row.functions j) Y (m j n).toNat p
    else 0
  let original := affineSummand forms row
  let x (i : Σ _ : Fin k, ℕ) := ‖readPositive (row.functions i.1) i.2‖
  let c := affineCorrelation forms row N
  let rot : ℂ := star (unitPhase c : ℂ)
  have hrot : ‖rot‖ = 1 := by simp [rot]
  have hrotc : (rot * c).re = ‖c‖ := by
    have he : rot * (unitPhase c : ℂ) = 1 := by
      change star (unitPhase c : ℂ) * (unitPhase c : ℂ) = 1
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp
    conv_lhs => rw [← unitPhase_mul_norm c]
    rw [← mul_assoc, he, one_mul, Complex.ofReal_re]
  let a (n : ℕ) := (rot * coeff n).re / (N : ℕ)
  let d (i : Σ _ : Fin k, ℕ) := 2 / (i.2 : ℝ)
  let value (z : (Σ _ : Fin k, ℕ) → ℝ) :=
    ∑ n ∈ good, a n * ∏ i ∈ indices n, z i
  let penalty (z : (Σ _ : Fin k, ℕ) → ℝ) :=
    ∑ i ∈ D, d i * (1 - z i)
  have hproj (f : ℕ → ℂ) (z : (Σ _ : Fin k, ℕ) → ℝ)
      (hf : ∀ n ∈ good, f n = coeff n * ↑(∏ i ∈ indices n, z i)) :
      (rot * prefixSum good N f).re = value z := by
    rw [prefixSum, ← mul_div_assoc, ← Complex.ofReal_natCast, Complex.div_ofReal_re, mul_sum]
    simp only [Complex.re_sum, sum_div, value, a]
    apply sum_congr rfl
    intro n hn
    rw [hf n hn, ← mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have horg (n : ℕ) (hn : n ∈ good) :
      original n = coeff n * ↑(∏ i ∈ indices n, x i) := by
    by_cases hv : ∀ j, 0 < m j n
    · have hpos : ∀ j, 0 < affineArgument forms j (n : ℤ) := hv
      simp only [original, affineSummand, dite_eq_left hpos, coeff, ite_eq_left hv, indices,
        prod_sigma, x, Complex.ofReal_prod, mul_assoc, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro j _
      have hm := hv j
      have hh := original_factor (row.functions j) (row.multiplicative j) (row.atOne j)
        Y (m j n).toNat (Int.pos_iff_toNat_pos.mp hm) (fun p hp => by
          have hp' := mem_filter.mp hp
          simpa only [ite_eq_right hp'.2] using
            hcap n hn j hm (Nat.prime_of_mem_primeFactors hp'.1))
      let M : Positive := ⟨(m j n).toNat, Int.pos_iff_toNat_pos.mp hm⟩
      change readPositive (row.functions j) M = _ at hh
      simpa only [readPositive_eq, Complex.ofReal_prod] using hh
    · have hv' : ¬∀ j, 0 < affineArgument forms j (n : ℤ) := hv
      simp only [original, affineSummand, dite_eq_right hv', coeff, ite_eq_right hv, zero_mul]
  have horigNorm (n : ℕ) : ‖original n‖ ≤ 1 := by
    simp only [original, affineSummand]
    split
    · rw [norm_mul, Complex.norm_prod]
      refine (mul_le_of_le_one_left (by positivity) (row.weightBounded _)).trans ?_
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => row.bounded j _
    · simp
  have hval : δ - δ / 8 ≤ value x := by
    have he := projected_sub_le rot c (prefixSum good N original) hrot
    rw [hrotc, hproj original x horg] at he
    have hh : ‖c - prefixSum good N original‖ ≤ δ / 8 :=
      (prefixSum_sdiff I bad N original (fun n _ => horigNorm n)).trans hbad
    linarith
  have hpen : penalty x ≤ K := by
    simp only [penalty, D, sum_sigma, d, x, K, mul_sum]
    apply sum_le_sum
    intro j _
    have hh := hmod j (forms.intercept j) N (row.functions j) (row.multiplicative j)
      (row.atOne j) (row.bounded j) (hc.trans (correlation_le_affineNorm_mean forms row N j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [mul_sum]
    calc
      _ = ∑ p ∈ primes, 2 * ((1 - ‖readPositive (row.functions j) p‖) / (p : ℝ)) := by
        apply sum_congr rfl
        intro p _
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (row.bounded j _)) (by positivity))
  obtain ⟨y, hy, hscore⟩ := roundScore S D good indices a d penaltyWeight x (fun i =>
    ⟨(neg_nonpos.mpr zero_le_one).trans (norm_nonneg _), row.bounded _ _⟩)
  have hscore' : 3 * δ / 4 ≤ value y - penaltyWeight * penalty y := by
    change value x - penaltyWeight * penalty x ≤ value y - penaltyWeight * penalty y at hscore
    have hb := (mul_le_mul_of_nonneg_left hpen hpenaltyWeight.le).trans hpenaltyBudget
    linarith
  let F (j : Fin k) := ShiftSpec.ofPrimeValues (signedPrime (row.functions j) Y
    (fun p => y ⟨j, p⟩))
  let w := correctedWeight forms row Y J
  let final (n : ℕ) : ℂ := if ∀ j, 0 < m j n then
      w (n : ℤ) * ∏ j, (F j (m j n).toNat : ℂ) else 0
  have hfinalNorm (n : ℕ) : ‖final n‖ ≤ 1 := by
    simp only [final]
    split
    · simpa only [norm_mul, Complex.norm_prod, Circle.norm_coe, prod_const_one, mul_one] using
        correctedWeight_bounded forms row Y J n
    · simp
  have hfinal (n : ℕ) (hn : n ∈ good) : final n = coeff n * ↑(∏ i ∈ indices n, y i) := by
    by_cases hv : ∀ j, 0 < m j n
    · simp only [final, coeff, ite_eq_left hv, w, correctedWeight, mul_assoc, indices,
        prod_sigma, Complex.ofReal_prod, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro j _
      have hm := hv j
      have hs (p : ℕ) (hp : p ∈ smallPrimes Y) :
          (m j n).toNat.factorization p < J := by
        have hp' := mem_filter.mp hp
        simpa only [ite_eq_left (mem_Icc.mp hp'.1).2] using hcap n hn j hm hp'.2
      have hg (p : ℕ) (hp : p ∈ largeFactors Y (m j n).toNat) :
          (m j n).toNat.factorization p < 2 := by
        have hp' := mem_filter.mp hp
        simpa only [ite_eq_right hp'.2] using hcap n hn j hm (Nat.prime_of_mem_primeFactors hp'.1)
      have hsign (p : ℕ) (hp : p ∈ largeFactors Y (m j n).toNat) :
          y ⟨j, p⟩ = -1 ∨ y ⟨j, p⟩ = 1 :=
        hy _ (mem_union_right _ (mem_biUnion.mpr
          ⟨n, hn, mem_sigma.mpr ⟨mem_univ j, hp⟩⟩))
      simpa only [F, m, Complex.ofReal_prod] using
        corrected_factor (row.functions j) (row.atOne j) Y J (m j n) hm _ hs hg hsign
    · simp only [final, coeff, ite_eq_right hv, zero_mul]
  have hdist (j : Fin k) :
      ShiftSpec.delta (N : ℕ) (F j) (canonicalPhase (row.functions j)) =
        ∑ p ∈ primes, d ⟨j, p⟩ * (1 - y ⟨j, p⟩) :=
    primeDistance_signed _ _ _ _ fun p hp =>
      hy _ (mem_union_left _ (mem_sigma.mpr ⟨mem_univ j, hp⟩))
  have hpen' : penalty y = ∑ j, ShiftSpec.delta (N : ℕ) (F j)
      (canonicalPhase (row.functions j)) := by
    simp only [penalty, D, sum_sigma, hdist]
  have hnonneg (j : Fin k) : 0 ≤ ShiftSpec.delta (N : ℕ) (F j)
      (canonicalPhase (row.functions j)) := sum_nonneg fun p _ => by positivity
  have hpy : 0 ≤ penalty y := by rw [hpen']; exact sum_nonneg fun j _ => hnonneg j
  have hyv : 3 * δ / 4 ≤ value y := by
    linarith [mul_nonneg hpenaltyWeight.le hpy]
  have hv' : value y ≤ 1 := by
    rw [← hproj final y hfinal]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hrot, one_mul]
    refine (prefixSum_norm good N final fun n _ => hfinalNorm n).trans ?_
    apply (div_le_one (show (0 : ℝ) < (N : ℕ) by positivity)).mpr
    have hh := card_le_card (sdiff_subset (s := I) (t := bad))
    simpa [I, Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hh
  have hcost : penalty y ≤ 1 / penaltyWeight := by
    apply (le_div_iff₀ hpenaltyWeight).mpr
    nlinarith
  refine ⟨F, w, correctedWeight_periodic forms row Y J Q hq hperiod,
    correctedWeight_bounded forms row Y J, fun j => ?_, ?_⟩
  · refine le_trans ?_ hcost
    rw [hpen']
    exact single_le_sum (fun i _ => hnonneg i) (mem_univ j)
  · have he := projected_sub_le rot (prefixSum good N final) (prefixSum I N final) hrot
    rw [hproj final y hfinal, ← norm_neg, neg_sub] at he
    have hh := (prefixSum_sdiff I bad N final (fun n _ => hfinalNorm n)).trans hbad
    have hz := Complex.re_le_norm (rot * prefixSum I N final)
    rw [norm_mul, hrot, one_mul] at hz
    change δ / 2 ≤ ‖prefixSum I N final‖
    linarith

end
end ComplexShiftLimits
