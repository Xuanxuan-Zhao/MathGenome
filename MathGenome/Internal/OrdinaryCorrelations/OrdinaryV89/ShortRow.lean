import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortRow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction

namespace OrdinaryV89.ShortRow

open private OrdinaryV89.ApSieve.sum_moebius_cast from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSieve

noncomputable section

private def squarefreeUpTo (N : ℕ) : Finset ℕ := (Icc 1 N).filter Squarefree

private def selbergMass (N : ℕ) : ℝ :=
  ∑ l ∈ squarefreeUpTo N, ((l.totient : ℝ)⁻¹)

private theorem selbergMass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < selbergMass N := by
  refine sum_pos' (fun l _ => by positivity) ⟨1, ?_, by norm_num⟩
  simp [squarefreeUpTo, hN]

private theorem moebius_abs_le (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hn : Squarefree n
  · exact_mod_cast (abs_moebius_eq_one_of_squarefree hn).le
  · simp [moebius_eq_zero_of_not_squarefree hn]

/-- The Selberg sieve coefficients and their diagonalized quadratic form. -/
private theorem selbergWeights {N : ℕ} (hN : 1 ≤ N) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, |w d| ≤ (d : ℝ)) ∧
      (∑ d ∈ squarefreeUpTo N, ∑ e ∈ squarefreeUpTo N,
        w d * w e / (d.lcm e : ℝ)) = (selbergMass N)⁻¹ := by
  let D := squarefreeUpTo N
  let J := selbergMass N
  have hJ : 0 < J := selbergMass_pos hN
  let Y (l : ℕ) : ℝ := (ArithmeticFunction.moebius l : ℝ) * (l.totient : ℝ)⁻¹ / J
  let X (d : ℕ) : ℝ := ∑ l ∈ D.filter (d ∣ ·), (ArithmeticFunction.moebius (l / d) : ℝ) * Y l
  let w (d : ℕ) : ℝ := (d : ℝ) * X d
  have hpos {d : ℕ} (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hsq {d : ℕ} (hd : d ∈ D) : (ArithmeticFunction.moebius d : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (mem_filter.mp hd).2
  have hinv {l : ℕ} (hl : l ∈ D) :
      (∑ d ∈ D.filter (l ∣ ·), X d) = Y l := by
    unfold X
    simp only [sum_filter]
    calc
      _ = ∑ d ∈ D, ∑ c ∈ D,
          if l ∣ d ∧ d ∣ c then (ArithmeticFunction.moebius (c / d) : ℝ) * Y c else 0 := by
        apply sum_congr rfl
        intro d _
        by_cases h : l ∣ d <;> simp [h]
      _ = ∑ c ∈ D, (if c = l then (1 : ℝ) else 0) * Y c := by
        rw [sum_comm]
        apply sum_congr rfl
        intro c hc
        rw [← sum_filter, ← sum_mul]
        congr 1
        have hf : D.filter (fun d => l ∣ d ∧ d ∣ c) =
            (ApSieveSpec.multiplesUpTo N l).filter (· ∣ c) := by
          ext d
          simp only [D, squarefreeUpTo, ApSieveSpec.multiplesUpTo, mem_filter]
          exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, fun h =>
            ⟨⟨h.1.1, (mem_filter.mp hc).2.squarefree_of_dvd h.2⟩, h.1.2, h.2⟩⟩
        rw [hf]
        by_cases hlc : l ∣ c
        · have hquot := Nat.mul_div_cancel' hlc
          have hqpos : 0 < c / l := Nat.div_pos (Nat.le_of_dvd (hpos hc) hlc) (hpos hl)
          have hc_eq : c / l = 1 ↔ c = l := by
            constructor
            · intro h
              simpa [h] using hquot.symm
            · rintro rfl
              exact Nat.div_self (hpos hl)
          rw [← if_congr hc_eq rfl rfl, ← OrdinaryV89.ApSieve.sum_moebius_cast (R := ℝ),
            ← Nat.sum_div_divisors]
          symm
          refine sum_bij (fun k _ => l * k) ?_ ?_ ?_ ?_
          · intro k hk
            have hmul : l * k ∣ c := hquot ▸ Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
              ⟨Nat.mul_pos (hpos hl) (Nat.pos_of_mem_divisors hk),
                (Nat.le_of_dvd (hpos hc) hmul).trans (mem_Icc.mp (mem_filter.mp hc).1).2⟩,
              dvd_mul_right _ _⟩, hmul⟩
          · intro i _ j _ hij
            exact Nat.eq_of_mul_eq_mul_left (hpos hl) hij
          · intro d hd
            obtain ⟨hd', hdc⟩ := mem_filter.mp hd
            have hld := (mem_filter.mp hd').2
            have hdq := Nat.mul_div_cancel' hld
            refine ⟨d / l, Nat.mem_divisors.mpr ⟨?_, hqpos.ne'⟩, hdq⟩
            exact Nat.dvd_of_mul_dvd_mul_left (hpos hl) (by rwa [hdq, hquot])
          · intro k _
            rw [Nat.div_div_eq_div_mul]
        · rw [ite_eq_right (fun h => hlc (by simp [h]))]
          apply sum_eq_zero
          intro d hd
          exact (hlc ((mem_filter.mp (mem_filter.mp hd).1).2.trans (mem_filter.mp hd).2)).elim
      _ = _ := by simp [ite_mul, hl]
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [w, Nat.cast_one, one_mul]
    simp only [X, one_dvd, filter_true, Nat.div_one, Y]
    calc
      _ = ∑ l ∈ D, (l.totient : ℝ)⁻¹ / J := by
        apply sum_congr rfl
        intro l hl
        rw [← mul_div_assoc, ← mul_assoc, ← sq, hsq hl, one_mul]
      _ = 1 := by rw [← sum_div, show (∑ l ∈ D, (l.totient : ℝ)⁻¹) = J from rfl,
                       div_self hJ.ne']
  · intro d
    rw [show |w d| = (d : ℝ) * |X d| by simp [w, abs_mul]]
    apply mul_le_of_le_one_right (by positivity)
    calc
      _ ≤ ∑ l ∈ D.filter (d ∣ ·), |(ArithmeticFunction.moebius (l / d) : ℝ) * Y l| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ D, (l.totient : ℝ)⁻¹ / J := by
        calc
          _ ≤ ∑ l ∈ D.filter (d ∣ ·), (l.totient : ℝ)⁻¹ / J := by
            apply sum_le_sum
            intro l _
            simp only [Y, abs_mul, abs_div, abs_of_pos hJ, abs_of_nonneg
              (show 0 ≤ (l.totient : ℝ)⁻¹ by positivity)]
            rw [← mul_div_assoc, ← mul_assoc]
            have hm := mul_le_mul (moebius_abs_le (l / d)) (moebius_abs_le l)
              (abs_nonneg (ArithmeticFunction.moebius l : ℝ)) zero_le_one
            rw [one_mul] at hm
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hm) hJ.le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = 1 := by rw [← sum_div, show (∑ l ∈ D, (l.totient : ℝ)⁻¹) = J from rfl,
                       div_self hJ.ne']
  · have hfactor {d e : ℕ} (hd : d ∈ D) (he : e ∈ D) :
        w d * w e / (d.lcm e : ℝ) = X d * X e * (d.gcd e : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.gcd_mul_lcm d e)
      push_cast at h
      have hlcm : (d.lcm e : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero (hpos hd).ne' (hpos he).ne'
      dsimp [w]
      apply (div_eq_iff hlcm).2
      linear_combination -(X d * X e) * h
    have hgcd {d e : ℕ} (hd : d ∈ D) (he : e ∈ D) :
        (d.gcd e : ℝ) = ∑ l ∈ D, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) else 0 := by
      rw [← sum_filter]
      have hgpos : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ (hpos hd)
      have hf : D.filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
        ext l
        simp only [D, squarefreeUpTo, mem_filter, mem_Icc, Nat.mem_divisors,
          Nat.dvd_gcd_iff, ne_eq, hgpos.ne', not_false_eq_true, and_true]
        refine ⟨fun h => h.2, fun h => ⟨⟨⟨?_, ?_⟩, ?_⟩, h⟩⟩
        · exact Nat.pos_of_dvd_of_pos h.1 (hpos hd)
        · exact (Nat.le_of_dvd (hpos hd) h.1).trans (mem_Icc.mp (mem_filter.mp hd).1).2
        · exact (mem_filter.mp hd).2.squarefree_of_dvd h.1
      rw [hf, ← Nat.cast_sum, Nat.sum_totient]
    change (∑ d ∈ D, ∑ e ∈ D, _) = J⁻¹
    calc
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D,
          if l ∣ d ∧ l ∣ e then X d * X e * (l.totient : ℝ) else 0 := by
        apply sum_congr rfl
        intro d hd
        apply sum_congr rfl
        intro e he
        rw [hfactor hd he, hgcd hd he, mul_sum]
        apply sum_congr rfl
        intro l _
        split <;> simp_all
      _ = ∑ l ∈ D, (l.totient : ℝ) * (∑ d ∈ D.filter (l ∣ ·), X d)^2 := by
        rw [sum_comm]
        conv_lhs => enter [2, e]; rw [sum_comm]
        calc
          _ = ∑ l ∈ D, ∑ e ∈ D, ∑ d ∈ D,
              if l ∣ d ∧ l ∣ e then X d * X e * (l.totient : ℝ) else 0 := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro l _
            simp only [sum_filter, sq, mul_sum, sum_mul]
            apply sum_congr rfl
            intro d _
            apply sum_congr rfl
            intro e _
            by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he]
            ring
      _ = ∑ l ∈ D, (l.totient : ℝ)⁻¹ / J^2 := by
        apply sum_congr rfl
        intro l hl
        rw [hinv hl]
        dsimp only [Y]
        rw [div_pow, mul_pow, hsq hl, one_mul]
        have hphi : (l.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (hpos hl)).ne'
        field_simp
      _ = J⁻¹ := by
        rw [← sum_div, show (∑ l ∈ D, (l.totient : ℝ)⁻¹) = J from rfl]
        field_simp

private theorem log_le_selbergMass (z : ℝ) (hz : 0 ≤ z) :
    Real.log z ≤ (∑' a : ℕ, 1 / (a : ℝ)^2) * selbergMass ⌊z⌋₊ := by
  let N := ⌊z⌋₊
  let F (p : ℕ × ℕ) := p.1^2 * p.2
  let s := Icc 1 N ×ˢ squarefreeUpTo N
  have hsub : Icc 1 N ⊆ s.image F := by
    intro n hn
    have hn₀ := (mem_Icc.mp hn).1
    obtain ⟨a, b, h, hb⟩ := exists_sq_mul_squarefree n
    have ha : 0 < a := by
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at h
      omega
    have haD : a ∣ n := ⟨a * b, by rw [← h]; ring⟩
    have hbD : b ∣ n := ⟨a^2, by rw [← h, mul_comm]⟩
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn₀ haD).trans (mem_Icc.mp hn).2⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hbD hn₀,
        (Nat.le_of_dvd hn₀ hbD).trans (mem_Icc.mp hn).2⟩, hb⟩⟩, h⟩
  have hh : (harmonic N : ℝ) = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_bij (fun i _ => i + 1)
    · intro i hi
      simp only [mem_range] at hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro i hi
      have h := mem_Icc.mp hi
      exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  have hsummable : Summable (fun a : ℕ => 1 / (a : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ ≤ (harmonic N : ℝ) := log_le_harmonic_floor z hz
    _ = _ := hh
    _ ≤ ∑ n ∈ s.image F, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ p ∈ s, (F p : ℝ)⁻¹ := sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ a ∈ Icc 1 N, 1 / (a : ℝ)^2) * ∑ l ∈ squarefreeUpTo N, (l : ℝ)⁻¹ := by
      rw [sum_product, sum_mul]
      simp [F, mul_sum, one_div, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul
      · exact hsummable.sum_le_tsum _ (by intros; positivity)
      · exact sum_le_sum fun l _ => inv_anti₀
          (by exact_mod_cast Nat.totient_pos.mpr ((mem_Icc.mp (mem_filter.mp ‹l ∈ _›).1).1))
          (by exact_mod_cast Nat.totient_le l)
      · positivity
      · exact tsum_nonneg (by intro; positivity)

private theorem intervalMultiples {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {m : ℕ} (hm : 0 < m) :
    |(((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (m ∣ ·)).card : ℝ) - (b-a) / m| ≤ 1 := by
  let e : ℕ ↪ ℕ := ⟨(· * m), fun _ _ h => Nat.eq_of_mul_eq_mul_right hm h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 ≤ b := ha.trans hab
  have hset : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (m ∣ ·) =
      (Ioc ⌊a / (m : ℝ)⌋₊ ⌊b / (m : ℝ)⌋₊).map e := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_map, Nat.floor_lt ha, Nat.le_floor_iff hb,
      e, Nat.floor_lt (div_nonneg ha hmR.le),
      Nat.le_floor_iff (div_nonneg hb hmR.le), div_lt_iff₀ hmR, le_div_iff₀ hmR,
      ← Nat.cast_mul]
    constructor
    · rintro ⟨hn, k, rfl⟩
      exact ⟨k, by simpa [mul_comm] using hn, mul_comm _ _⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, dvd_mul_left _ _⟩
  rw [hset, card_map, Nat.card_Ioc, Nat.cast_sub
    (Nat.floor_mono (div_le_div_of_nonneg_right hab hmR.le))]
  have hfa := Nat.floor_le (div_nonneg ha hmR.le)
  have hfb := Nat.floor_le (div_nonneg hb hmR.le)
  have hfa' := Nat.lt_floor_add_one (a / (m : ℝ))
  have hfb' := Nat.lt_floor_add_one (b / (m : ℝ))
  rw [sub_div, abs_le]
  constructor <;> linarith

private theorem primeCardBound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {N : ℕ} (hN : 1 ≤ N) (hNa : (N : ℝ) ≤ a) :
    (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤
      (b - a) / selbergMass N + (N : ℝ)^4 := by
  obtain ⟨w, hwone, hwabs, hwmain⟩ := selbergWeights hN
  let D := squarefreeUpTo N
  let S := Ioc ⌊a⌋₊ ⌊b⌋₊
  let M (m : ℕ) : ℝ := ((S.filter (m ∣ ·)).card : ℝ)
  have hmajor (n : ℕ) (hn : n ∈ S) :
      (if n.Prime then (1 : ℝ) else 0) ≤ (∑ d ∈ D, if d ∣ n then w d else 0)^2 := by
    by_cases hp : n.Prime
    · have hn' : a < (n : ℝ) := (Nat.floor_lt ha).mp (mem_Ioc.mp hn).1
      have hone : 1 ∈ D := by simp [D, squarefreeUpTo, hN]
      have hfilter : D.filter (· ∣ n) = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hd, hdn⟩ => ?_, fun h => h ▸ ⟨hone, one_dvd n⟩⟩
        rcases (Nat.dvd_prime hp).mp hdn with h | rfl
        · exact h
        · have hh : (d : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2
          linarith
      rw [← sum_filter, hfilter, sum_singleton, hwone]
      simp [hp]
    · simp [hp, sq_nonneg]
  have hcard : (D.card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset Squarefree (Icc 1 N))).trans
      (by simp [Nat.card_Icc])
  have herror {d e : ℕ} (hd : d ∈ D) (he : e ∈ D) :
      w d * w e * M (d.lcm e) ≤
        (b-a) * (w d * w e / (d.lcm e : ℝ)) + (N : ℝ)^2 := by
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    have he' := mem_Icc.mp (mem_filter.mp he).1
    have herr := intervalMultiples ha hab (Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (Nat.ne_of_gt hd'.1) (Nat.ne_of_gt he'.1)))
    have hval : w d * w e * (M (d.lcm e) - (b-a) / (d.lcm e : ℝ)) ≤ (N : ℝ)^2 := by
      calc
        _ ≤ |w d * w e * (M (d.lcm e) - (b-a) / (d.lcm e : ℝ))| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, sq]
          have hD : |w d| ≤ (N : ℝ) := (hwabs d).trans (by exact_mod_cast hd'.2)
          have hE : |w e| ≤ (N : ℝ) := (hwabs e).trans (by exact_mod_cast he'.2)
          exact (mul_le_of_le_one_right (by positivity) herr).trans
            (mul_le_mul hD hE (abs_nonneg _) (by positivity))
    linarith only [show w d * w e * M (d.lcm e) -
      (b-a) * (w d * w e / (d.lcm e : ℝ)) =
      w d * w e * (M (d.lcm e) - (b-a) / (d.lcm e : ℝ)) by ring, hval]
  calc
    _ = ∑ n ∈ S, if n.Prime then (1 : ℝ) else 0 := by rw [← sum_filter]; simp [S]
    _ ≤ ∑ n ∈ S, (∑ d ∈ D, if d ∣ n then w d else 0)^2 := sum_le_sum hmajor
    _ = ∑ d ∈ D, ∑ e ∈ D, w d * w e * M (d.lcm e) := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      calc
        _ = ∑ n ∈ S, if d.lcm e ∣ n then w d * w e else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he, mul_comm]
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((b-a) * (w d * w e / (d.lcm e : ℝ)) + (N : ℝ)^2) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => herror hd he
    _ = (b-a) / selbergMass N + (D.card : ℝ)^2 * (N : ℝ)^2 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, D, hwmain]
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (D.card : ℝ)) hcard 2
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (N : ℝ))]

private theorem powerBudget {T y : ℝ} (hT : 8 ≤ T) (hy : T ^ (2 / rho0) ≤ y) :
    64 ≤ y ∧ T ≤ y ^ (1 / 8 : ℝ) ∧ y ^ (7 / 8 : ℝ) ≤ y / T := by
  have hT1 : 1 ≤ T := by linarith
  have ht8 : T ^ (8 : ℝ) ≤ y := (Real.rpow_le_rpow_of_exponent_le hT1
    (by norm_num [rho0])).trans hy
  have ht2 : T ^ (2 : ℝ) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (2 : ℝ) ≤ 8)).trans ht8
  rw [Real.rpow_two] at ht2
  have hy64 : 64 ≤ y := by nlinarith
  have ht : T ≤ y ^ (1 / 8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) ht8 (by norm_num : 0 ≤ (1 / 8 : ℝ))
    rwa [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one] at h
  refine ⟨hy64, ht, (le_div_iff₀ (by positivity)).2 ?_⟩
  calc
    _ ≤ y ^ (7 / 8 : ℝ) * y ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = y := by rw [← Real.rpow_add (by positivity), show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num,
                     Real.rpow_one]

/-- The von Mangoldt weight of the closed row in (rr-shortrow) is bounded by its scale. -/
theorem shortRow : ShortRowSpec.shortRowStatement := by
  let K : ℝ := ∑' a : ℕ, 1 / (a : ℝ)^2
  have hK : 0 ≤ K := tsum_nonneg (by intro; positivity)
  obtain ⟨C, hC, hPowers⟩ := PrimeCounts.higherPrimePowers
  refine ⟨360 * K + 32 + 2048 * C, by linarith, ?_⟩
  intro T y hT hy
  obtain ⟨hy64, hTy, hbudget⟩ := powerBudget hT hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hT0 : 0 < T := by linarith
  have hlen : 0 < y/T := by positivity
  have hlarge : 1 ≤ y/T := (le_div_iff₀ hT0).2 (by
    simpa using hTy.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1/8:ℝ) ≤ 1)))
  have hwidth : 4*y/T ≤ y/2 := by
    apply (div_le_iff₀ hT0).2
    nlinarith
  let z := y ^ (1/20 : ℝ)
  let N := ⌊z⌋₊
  -- Enlarge on the left so the half-open counting interval contains the closed row.
  let a := y - 4*y/T - 1
  let b := y + 4*y/T
  let E := (Ioc 0 ⌊b⌋₊).filter (fun n : ℕ => |(n:ℝ)-y| ≤ 4*y/T)
  have hz1 : 1 ≤ z := Real.one_le_rpow hy1 (by norm_num)
  have hzN : (N : ℝ) ≤ z := Nat.floor_le (by positivity)
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hz1)
  have hNa : (N : ℝ) ≤ a := by
    have hzsqrt : z ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    have hsq := Real.sq_sqrt hy0.le
    have hroot : 8 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 8) hy0.le).2
      (by norm_num; exact hy64)
    have hroot' : Real.sqrt y ≤ y/8 := by nlinarith [sq_nonneg (Real.sqrt y - 8)]
    exact hzN.trans (hzsqrt.trans (hroot'.trans (by dsimp [a]; linarith)))
  have ha : 0 ≤ a := (by positivity : 0 ≤ (N : ℝ)).trans hNa
  have hab : a ≤ b := by dsimp [a,b]; rw [mul_div_assoc]; linarith
  have hb2 : b ≤ 2*y := by dsimp [b]; linarith
  have hsub : E ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro n hn
    obtain ⟨hn, hw⟩ := mem_filter.mp hn
    refine mem_Ioc.mpr ⟨(Nat.floor_lt ha).2 ?_, (mem_Ioc.mp hn).2⟩
    dsimp [a]
    linarith [(abs_le.mp hw).1]
  have hlog : Real.log (2*y) ≤ 40 * Real.log z := by
    dsimp [z]
    rw [Real.log_rpow hy0]
    have hl := Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) hy0.ne'
    have hl' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ y)
    linarith
  have hlog4 : Real.log (4*y) ≤ 32 * y ^ (1/16 : ℝ) := by
    have hlog4y := Real.log_le_log (by positivity : 0 < 4*y) (by nlinarith : 4*y ≤ y^2)
    rw [Real.log_pow] at hlog4y
    have h := Real.log_le_rpow_div hy0.le (by norm_num : 0 < (1/16:ℝ))
    norm_num at h hlog4y
    linarith
  have hlog2pos : 0 ≤ Real.log (2*y) := Real.log_nonneg (by linarith)
  have hlog4pos : 0 ≤ Real.log (4*y) := Real.log_nonneg (by linarith)
  have hlog2r : Real.log (2*y) ≤ 32 * y ^ (1/16 : ℝ) :=
    (Real.log_le_log (by positivity) (by linarith : 2*y ≤ 4*y)).trans hlog4
  have hJlog : Real.log (2*y) / selbergMass N ≤ 40 * K := by
    rw [div_le_iff₀ (selbergMass_pos hN)]
    have h := log_le_selbergMass z (by positivity)
    dsimp [K, N]
    linarith
  have hmain : (b-a) * (Real.log (2*y) / selbergMass N) ≤ 360 * K * (y/T) := by
    have hba : b-a ≤ 9*(y/T) := by dsimp [a,b]; rw [mul_div_assoc]; linarith
    nlinarith only [mul_le_mul hba hJlog (div_nonneg hlog2pos (selbergMass_pos hN).le)
      (by positivity : 0 ≤ 9*(y/T))]
  have herror : (N : ℝ)^4 * Real.log (2*y) ≤ 32 * (y/T) := by
    have hN4 : (N : ℝ)^4 ≤ y ^ (1/5 : ℝ) := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ)) hzN 4
      dsimp [z] at h
      rw [← Real.rpow_mul_natCast hy0.le (1/20 : ℝ) 4] at h
      rw [show (1/20 : ℝ) * (4 : ℕ) = 1/5 by norm_num] at h
      exact h
    calc
      _ ≤ y ^ (1/5 : ℝ) * (32 * y ^ (1/16 : ℝ)) :=
        mul_le_mul hN4 hlog2r hlog2pos (by positivity)
      _ = 32 * y ^ (21/80 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hy0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)).trans hbudget) (by norm_num)
  have hhigh : C * Real.sqrt (2*y) * (Real.log (2*(2*y)))^2 ≤ 2048*C*(y/T) := by
    have hsqrt : Real.sqrt (2*y) ≤ 2 * y ^ (1/2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow]
      have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2^2 by norm_num)
      rw [Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))] at h
      exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    rw [show 2*(2*y) = 4*y by ring]
    calc
      _ ≤ C * (2 * y ^ (1/2 : ℝ)) * (32 * y ^ (1/16 : ℝ))^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
          (pow_le_pow_left₀ hlog4pos hlog4 2) (sq_nonneg _) (by positivity)
      _ = 2048*C*y ^ (5/8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hy0.le (1/16 : ℝ) 2]
        norm_num
        calc
          _ = (2048*C) * (y ^ (1/2 : ℝ) * y ^ (1/8 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hy0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)).trans hbudget) (by positivity)
  have hprime : (∑ p ∈ E.filter Nat.Prime, ArithmeticFunction.vonMangoldt p) ≤
      360*K*(y/T) + 32*(y/T) := by
    have hcard : ((E.filter Nat.Prime).card : ℝ) ≤ (b-a)/selbergMass N + (N : ℝ)^4 := by
      apply le_trans _ (primeCardBound ha hab hN hNa)
      exact_mod_cast card_le_card (filter_subset_filter Nat.Prime hsub)
    calc
      _ ≤ ((E.filter Nat.Prime).card : ℝ) * Real.log (2*y) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro p hp
        have hp' := (mem_filter.mp hp).2
        rw [vonMangoldt_apply_prime hp']
        exact Real.log_le_log (by exact_mod_cast hp'.pos)
          (((Nat.le_floor_iff (ha.trans hab)).1
            (mem_Ioc.mp (hsub (mem_filter.mp hp).1)).2).trans hb2)
      _ ≤ ((b-a)/selbergMass N + (N : ℝ)^4) * Real.log (2*y) :=
        mul_le_mul_of_nonneg_right hcard hlog2pos
      _ = (b-a) * (Real.log (2*y) / selbergMass N) + (N : ℝ)^4 * Real.log (2*y) := by ring
      _ ≤ _ := add_le_add hmain herror
  have hnonprime : (∑ n ∈ E.filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      2048*C*(y/T) := by
    apply le_trans _ ((hPowers (2*y) (by linarith)).trans hhigh)
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hn, hnp⟩ := mem_filter.mp hn
    have hnb := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnb.1, hnb.2.trans (Nat.floor_mono hb2)⟩, hnp⟩
  change (∑ n ∈ E, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [← sum_filter_add_sum_filter_not E Nat.Prime]
  linarith

end
end OrdinaryV89.ShortRow
