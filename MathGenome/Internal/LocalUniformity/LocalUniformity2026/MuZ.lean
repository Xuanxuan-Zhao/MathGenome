import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MuZ
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBinomial
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Analysis.Normed.Ring.Finite
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZMuRows
open scoped BigOperators

namespace LocalUniformity.Eisenstein.MuZ

open Classical RowsSpec FixedSpec ZMuRowsSpec MuZSpec

noncomputable section

open private idealFinset_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private idealFinset mem_idealFinset from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private elementsInDisk_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private val_pos_prime val_pos_iff not_unit_residue from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private lemma sixth_symbol {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) (n : NonzeroIdeal) (hn : IsGood S n.val) (a : Integer) :
    sexticSymbol n (a ^ 6) =
      if IsUnit (Ideal.Quotient.mk n.val a) then 1 else 0 := by
  classical
  have h6 (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : n.val ≤ P.val) :
      ((6 : ℕ) : Integer) ∉ P.val := by
    intro h
    have hm : (2 : Integer) * 3 ∈ P.val := by
      convert h using 1; norm_num
    exact hn P.val (hs.2.2.2 P.val P.property hp
      ((hp.mem_or_mem hm).imp_right Or.inl)) hle
  by_cases hu : IsUnit (Ideal.Quotient.mk n.val a)
  · rw [ite_eq_left hu]
    unfold sexticSymbol residueSymbolPower
    apply finprod_eq_one_of_forall_eq_one
    intro P
    by_cases hv : idealValuation P.val n = 0
    · simp [hv]
    have hp := val_pos_prime P n (Nat.pos_of_ne_zero hv)
    have hle := (val_pos_iff P n hp).mp (Nat.pos_of_ne_zero hv)
    have hm : a ^ 6 ∉ P.val := by
      intro hm
      have he := (hu.pow 6).map (Ideal.Quotient.factor hle)
      rw [← map_pow (Ideal.Quotient.mk n.val), Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hm] at he
      let := hp
      exact not_isUnit_zero he
    obtain ⟨A, hA, hord⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hp (h6 P hp hle)
    have ha : IsUnit (Ideal.Quotient.mk P.val a) := by
      simpa using hu.map (Ideal.Quotient.factor hle)
    simp only [localSymbolPower, ite_eq_right hm, zpow_one, ← hA, map_pow]
    have hpow : A ^ 6 = 1 := hord ▸ pow_orderOf_eq_one A
    have h := congrArg (fun C : MulChar (Integer ⧸ P.val) ℂ => C ha.unit) hpow
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, IsUnit.unit_spec] at h
    rw [h, one_pow]
  · rw [ite_eq_right hu]
    apply (Symbols.symbol_nonunit 6 n 1 (a ^ 6) (Or.inr (Or.inr rfl)) h6).2
    rw [map_pow]
    exact fun h => hu ((isUnit_pow_succ_iff.mp h))

private lemma prime_dvd_norm_of_nonunit (n : NonzeroIdeal) {p : ℕ} (hp : p.Prime)
    (h : ¬ IsUnit (Ideal.Quotient.mk n.val (p : Integer))) :
    p ∣ idealNorm n := by
  obtain ⟨P, hP, hle, hmem⟩ := (not_unit_residue n _).mp h
  let := hP
  have hzero : (p : Integer ⧸ P.val) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hchar := CharP.ringChar_of_prime_eq_zero hp hzero
  have hz : ((ringChar (Integer ⧸ n.val) : ℕ) : Integer ⧸ P.val) = 0 := by
    rw [← map_natCast (Ideal.Quotient.factor hle), CharP.cast_eq_zero, map_zero]
  have hdiv := ringChar.dvd hz
  rw [hchar] at hdiv
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (Integer ⧸ n.val) := (Nat.card_pos_iff.mp (ZCount.ideal_norm_pos n)).2
  let := Fintype.ofFinite (Integer ⧸ n.val)
  rw [idealNorm, Nat.card_eq_fintype_card]
  exact (prime_dvd_char_iff_dvd_card p).mp hdiv

private def summand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (W : ℝ → ℂ) (D : ℝ) (n : NonzeroIdeal) : ℂ :=
  (idealMobius n : ℂ) * fixedValue ξ n * W ((idealNorm n : ℝ) / D)

private lemma norm_summand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (W : ℝ → ℂ) {j : ℕ} {D B : ℝ}
    (hB : HasCjBound j Set.univ W B) (n : NonzeroIdeal) :
    ‖summand ξ W D n‖ ≤ B := by
  let : Finite (Integer ⧸ M.val) := (Nat.card_pos_iff.mp (ZCount.ideal_norm_pos M)).2
  have hu : ∀ x : PrimaryResidues M hm, ‖ξ (Additive.ofMul x)‖ = 1 := by
    intro x
    exact AddChar.norm_apply ξ _
  have hW := (hB ((idealNorm n : ℝ) / D) (Set.mem_univ _)).2 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero] at hW
  have hμ : ‖(idealMobius n : ℂ)‖ ≤ 1 := by
    classical
    unfold idealMobius
    split <;> simp [norm_pow]
  unfold summand fixedValue
  rw [norm_mul, norm_mul, hu, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans hW

private lemma finite_columns (S : Set (Ideal Integer)) (Y : ℝ) :
    (columnIndices S Y (fun _ => True)).Finite :=
  (ZCount.ideals_up_to_finite Y).subset fun _ h => h.2.1

private lemma column_card_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : ℝ), 0 < v →
      ∀ (S : Set (Ideal Integer)) (D : ℝ), 1 ≤ D →
        (Nat.card (columnIndices S (v * D) (fun _ => True)) : ℝ) ≤ K * max 1 v * D := by
  obtain ⟨K, hK, hc⟩ := idealFinset_linear_bound
  refine ⟨K, hK, ?_⟩
  intro v hv S D hD
  let T := max 1 v * D
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hD
  let f : columnIndices S (v * D) (fun _ => True) → idealFinset T :=
    fun n => ⟨n.val, mem_idealFinset.mpr (n.property.2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : idealFinset T => x.val) h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥(idealFinset T)), Fintype.card_coe] at h
  exact (Nat.cast_le.mpr h).trans ((hc T hT).trans_eq (by dsimp [T]; ring))

private lemma prime_divisor_count (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : 0 < n) :
    ((P.filter fun p => p ∣ n).card : ℝ) ≤ Real.log n / Real.log 2 := by
  classical
  let s := P.filter fun p => p ∣ n
  have hsub : s ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hP p (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2, hn.ne'⟩
  have hprod : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ s.card ≤ n := by
    calc
      _ = ∏ _ ∈ s, 2 := by simp
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod fun p hp => (hP p (Finset.mem_filter.mp hp).1).two_le
      _ ≤ n := Nat.le_of_dvd hn hprod
  have hreal : (2 : ℝ) ^ s.card ≤ (n : ℝ) := by exact_mod_cast hpow
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ s.card) hreal
  rwa [Real.log_pow] at hlog


private lemma finite_rows (H : ℝ) :
    (rowIndices H).Finite := by
  apply (elementsInDisk_finite (Real.sqrt H)).subset
  intro z hz
  exact Real.le_sqrt_of_sq_le hz.2

private lemma sixth_norm (p : ℕ) :
    normSquared (embedding ((p : Integer) ^ 6)) = (p : ℝ) ^ 12 := by
  rw [normSquared, map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← pow_mul]

private lemma sixth_rows_energy {H : ℝ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ^ 12 ≤ H) (f : Integer → ℝ) :
    (∑ p ∈ P, f ((p : Integer) ^ 6) ^ 2) ≤ ∑ᶠ z : rowIndices H, f z.val ^ 2 := by
  classical
  let r := (finite_rows H).toFinset
  let g (p : ℕ) : Integer := (p : Integer) ^ 6
  have hg : Function.Injective g := by
    intro p q h
    have he := congrArg (fun x : Integer => normSquared (embedding x)) h
    change normSquared (embedding ((p : Integer) ^ 6)) =
      normSquared (embedding ((q : Integer) ^ 6)) at he
    rw [sixth_norm, sixth_norm] at he
    exact Nat.cast_injective (R := ℝ)
      ((pow_left_inj₀ (by positivity) (by positivity) (by decide : (12 : ℕ) ≠ 0)).mp he)
  have hsub : P.image g ⊆ r := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    apply (Set.Finite.mem_toFinset _).mpr
    show 0 < normSquared (embedding (g p)) ∧ normSquared (embedding (g p)) ≤ H
    dsimp [g]
    rw [sixth_norm]
    exact ⟨pow_pos (by exact_mod_cast (hP p hp).1.pos) _, (hP p hp).2⟩
  let _ := (finite_rows H).fintype
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype r
    (fun _ => Set.Finite.mem_toFinset _) (fun z => f z ^ 2)]
  calc
    _ = ∑ z ∈ P.image g, f z ^ 2 :=
      (Finset.sum_image (fun x _ y _ he => hg he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private lemma sum_row_errors {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) (ξ : Character M hm) (W : ℝ → ℂ)
    {j : ℕ} {B v D L : ℝ} (hB : 0 ≤ B) (hb : HasCjBound j Set.univ W B)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hL : ∀ n : columnIndices S (v * D) (fun _ => True),
      Real.log (idealNorm n.val : ℝ) / Real.log 2 ≤ L) :
    (∑ _p ∈ P, ‖mobiusSum S ξ W v D‖) ≤
      (∑ p ∈ P, ‖mobiusRowSum S ξ W v D ((p : Integer) ^ 6)‖) +
        Nat.card (columnIndices S (v * D) (fun _ => True)) * (L * B) := by
  classical
  let N := columnIndices S (v * D) (fun _ => True)
  let _ := (finite_columns S (v * D)).fintype
  let bad (p : ℕ) (n : N) := p ∣ idealNorm n.val
  have hd (p : ℕ) (hp : p ∈ P) :
      ‖mobiusSum S ξ W v D - mobiusRowSum S ξ W v D ((p : Integer) ^ 6)‖ ≤
        ∑ n : N, if bad p n then B else 0 := by
    unfold mobiusSum mobiusRowSum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [sixth_symbol hs n.val n.property.1.1]
    by_cases hu : IsUnit (Ideal.Quotient.mk n.val (p : Integer))
    · rw [ite_eq_left hu, star_one, mul_one, sub_self, norm_zero]
      split <;> first | assumption | exact le_rfl
    · have hd : bad p n := prime_dvd_norm_of_nonunit n.val (hP p hp) hu
      rw [ite_eq_right hu, star_zero, mul_zero, zero_mul, sub_zero, ite_eq_left hd]
      exact norm_summand ξ W hb n.val
  calc
    _ ≤ ∑ p ∈ P, (‖mobiusRowSum S ξ W v D ((p : Integer) ^ 6)‖ +
        ∑ n : N, if bad p n then B else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have h := norm_add_le (mobiusRowSum S ξ W v D ((p : Integer) ^ 6))
        (mobiusSum S ξ W v D - mobiusRowSum S ξ W v D ((p : Integer) ^ 6))
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add_right (hd p hp) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      apply add_le_add_right
      rw [show (Nat.card N : ℝ) * (L * B) = ∑ _ : N, L * B by
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul]]
      apply Finset.sum_le_sum
      intro n _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((prime_divisor_count P hP
        (ZCount.ideal_norm_pos n.val)).trans (hL n)) hB


private lemma prime_rows {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c T : ℝ), 0 < c ∧ 2 ≤ T ∧ ∀ D : ℝ, T ≤ D →
      ∃ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ^ 12 ≤ D ^ ((33 : ℝ) / 32)) ∧
        c * D ^ ((11 : ℝ) / 128 - δ) ≤ (P.card : ℝ) := by
  obtain ⟨c₁, c, Y₀, _, _, hc, hY₀, hP⟩ := ZBinomial.primes_in_proportional_interval
  let T := max 2 (Y₀ ^ ((128 : ℝ) / 11))
  refine ⟨c * δ, T, by positivity, le_max_left _ _, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hD)
  have hd : 0 < D := by linarith
  let Y := D ^ ((11 : ℝ) / 128)
  have hY : Y₀ ≤ Y := by
    have h := Real.rpow_le_rpow (show 0 ≤ Y₀ ^ ((128 : ℝ) / 11) by positivity)
      ((le_max_right _ _).trans hD) (show 0 ≤ (11 : ℝ) / 128 by norm_num)
    rw [← Real.rpow_mul (by linarith : 0 ≤ Y₀),
      show (128 : ℝ) / 11 * (11 / 128) = 1 by norm_num, Real.rpow_one] at h
    exact h
  let P := (primesUpTo Y).filter fun (p : ℕ) => c₁ * Y ≤ (p : ℝ)
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    have hm := (Finset.mem_filter.mp hp).1
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
    have hpy : (p : ℝ) ≤ Y := (Nat.le_floor_iff (by positivity)).mp hm.1.2
    refine ⟨hm.2, (pow_le_pow_left₀ (by positivity) hpy _).trans_eq ?_⟩
    dsimp [Y]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  · have hl : 0 < Real.log Y := Real.log_pos (hY₀.trans_le hY)
    have hlog : Real.log Y ≤ D ^ δ / δ := by
      refine (Real.log_le_log (by positivity : 0 < Y) ?_).trans
        (Real.log_le_rpow_div hd.le hδ)
      dsimp [Y]
      nth_rw 2 [← Real.rpow_one D]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    refine ((le_div_iff₀ hl).mpr ?_).trans (hP Y hY)
    calc
      _ ≤ (c * δ * D ^ ((11 : ℝ) / 128 - δ)) *
          (D ^ δ / δ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = c * Y := by
        dsimp [Y]
        calc
          _ = c * (D ^ ((11 : ℝ) / 128 - δ) * D ^ δ) := by field_simp
          _ = _ := by rw [← Real.rpow_add hd, sub_add_cancel]

private lemma sum_le_card_mul_of_energy {ι : Type*} (P : Finset ι) (f : ι → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (h : (∑ p ∈ P, f p ^ 2) ≤ P.card * A ^ 2) :
    (∑ p ∈ P, f p) ≤ P.card * A := by
  have hcs : (∑ p ∈ P, f p) ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, f p ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) f
  have hh := hcs.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [← mul_assoc, ← pow_two (P.card : ℝ), ← mul_pow] at hh
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by simpa only [sq_abs] using hh))

/-- The derivative order is shared by every exponent strictly above the row threshold. -/
private theorem saving_above_threshold (hrows : mobiusRowsStatement) :
    ∃ j : ℕ, ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
      (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      ValidExclusions moduli S → AdmissibleModulus moduli S M →
      ∀ α : ℝ, 249 / 256 < α →
        ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
          ∀ (B D : ℝ), 0 ≤ B → HasCjBound j Set.univ W B → 1 ≤ D →
            ‖mobiusSum S ξ W I.upper D‖ ≤ C * D ^ α * B := by
  classical
  obtain ⟨j, hr⟩ := hrows
  refine ⟨j, ?_⟩
  intro I moduli S M hm hs hM α hα
  let δ := min (1 / 256 : ℝ) ((α - 249 / 256) / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδmax : δ ≤ 1 / 256 := min_le_left _ _
  have hδα : δ ≤ (α - 249 / 256) / 2 := min_le_right _ _
  obtain ⟨c, T, hc, hT, hprimes⟩ := prime_rows hδ
  obtain ⟨K, hK, hcount⟩ := column_card_bound
  obtain ⟨C, hC, henergy⟩ := hr I moduli S M hm hs hM δ hδ
  let V := max 1 I.upper
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let E := V ^ δ / δ / Real.log 2
  have hE : 0 < E := by dsimp [E]; positivity
  let A := Real.sqrt (C / c)
  have hA : 0 < A := Real.sqrt_pos_of_pos (div_pos hC hc)
  let G := K * V * E / c
  have hG : 0 < G := by dsimp [G]; positivity
  have hTpos : 0 < T := by linarith
  refine ⟨max (A + G) (K * V * T), by positivity, ?_⟩
  intro ξ W hW B D hB hb hD
  have hd : 0 < D := by linarith
  let U := D ^ α * B
  have hU : 0 ≤ U := by positivity
  have hv : 0 < I.upper := I.lower_pos.trans_le I.lower_le_upper
  let N := columnIndices S (I.upper * D) (fun _ => True)
  have hn : (Nat.card N : ℝ) ≤ K * V * D := hcount I.upper hv S D hD
  change ‖mobiusSum S ξ W I.upper D‖ ≤ _
  rw [mul_assoc]
  change _ ≤ max (A + G) (K * V * T) * U
  by_cases hlarge : T ≤ D
  · obtain ⟨P, hP, hcard⟩ := hprimes D hlarge
    let f (z : Integer) := mobiusRowSum S ξ W I.upper D z
    let R := D ^ ((11 : ℝ) / 128 - δ)
    have hR : 0 < R := by positivity
    have hPpos : 0 < (P.card : ℝ) := (mul_pos hc hR).trans_le hcard
    have hL (n : N) : Real.log (idealNorm n.val : ℝ) / Real.log 2 ≤
        E * D ^ δ := by
      calc
        _ ≤ (V * D) ^ δ / δ / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          have hyn : (idealNorm n.val : ℝ) ≤ V * D :=
            n.property.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
          exact (Real.log_le_rpow_div (by positivity : 0 ≤ (idealNorm n.val : ℝ))
            hδ).trans
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hyn hδ.le)
              hδ.le)
        _ = _ := by
          dsimp [E]
          rw [Real.mul_rpow hV.le hd.le]
          ring
    have hsum := sum_row_errors hs ξ W hB hb P (fun p hp => (hP p hp).1) hL
    have hsq := (sixth_rows_energy P hP (fun z => ‖f z‖)).trans
      (henergy ξ W hW B D hB hb (hT.trans hlarge))
    have ha2 : A ^ 2 = C / c := Real.sq_sqrt (by positivity)
    have hpowers : D ^ δ * D ^ ((33 : ℝ) / 32) * D ≤
        R * (D ^ α) ^ 2 := by
      dsimp [R]
      conv_lhs => arg 2; rw [← Real.rpow_one D]
      rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd,
        ← Real.rpow_add hd, ← Real.rpow_add hd]
      exact Real.rpow_le_rpow_of_exponent_le hD (by push_cast; linarith)
    have hrow : (∑ p ∈ P, ‖f ((p : Integer) ^ 6)‖) ≤ P.card * (A * U) := by
      apply sum_le_card_mul_of_energy _ _ (by positivity)
      refine hsq.trans ?_
      calc
        _ = C * B ^ 2 * (D ^ δ * D ^ ((33 : ℝ) / 32) * D) := by ring
        _ ≤ C * B ^ 2 * (R * (D ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left hpowers (by positivity)
        _ = (c * R) * (A * U) ^ 2 := by
          dsimp [U]
          rw [mul_pow, ha2, mul_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have herr : (Nat.card N : ℝ) * (E * D ^ δ * B) ≤ P.card * (G * U) := by
      calc
        _ ≤ K * V * D * (E * D ^ δ * B) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (K * V * E * B) * (D * D ^ δ) := by ring
        _ ≤ (K * V * E * B) * (R * D ^ α) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [R]
          conv_lhs => arg 1; rw [← Real.rpow_one D]
          rw [← Real.rpow_add hd, ← Real.rpow_add hd]
          exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)
        _ = (c * R) * (G * U) := by dsimp [G, U]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    have ht : (P.card : ℝ) * ‖mobiusSum S ξ W I.upper D‖ ≤ P.card * ((A + G) * U) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, add_mul, mul_add] using
        hsum.trans (add_le_add hrow herr)
    exact ((mul_le_mul_iff_right₀ hPpos).mp ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hU)
  · let _ := (finite_columns S (I.upper * D)).fintype
    have htriv : ‖mobiusSum S ξ W I.upper D‖ ≤ (Nat.card N : ℝ) * B := by
      unfold mobiusSum
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
      refine (norm_sum_le _ _).trans ?_
      rw [show (Fintype.card N : ℝ) * B = ∑ _ : N, B by simp [nsmul_eq_mul]]
      exact Finset.sum_le_sum fun n _ => norm_summand ξ W hb n.val
    calc
      _ ≤ K * V * D * B := htriv.trans (mul_le_mul_of_nonneg_right hn hB)
      _ ≤ K * V * T * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (by positivity)) hB
      _ ≤ K * V * T * U := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_mul_of_one_le_left hB (Real.one_le_rpow hD (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hU

/-- The sixth-power prime rows give the smoothed Möbius saving from (z-muavg). -/
theorem mobiusSaving_conditional (hrows : mobiusRowsStatement) : mobiusSavingStatement := by
  obtain ⟨j, hj⟩ := saving_above_threshold hrows
  exact ⟨j, fun I moduli S M hm hs hM => hj I moduli S M hm hs hM (47 / 48) (by norm_num)⟩

/-- Retain the arbitrarily small power loss in the prime-row comparison. -/
theorem mobiusSavingWithLoss_conditional
    (hrows : mobiusRowsStatement) : mobiusSavingWithLossStatement := by
  obtain ⟨j, hj⟩ := saving_above_threshold hrows
  refine ⟨j, ?_⟩
  intro I moduli S M hm hs hM ε hε
  obtain ⟨C, hC, h⟩ := hj I moduli S M hm hs hM (249 / 256 + ε) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro ξ W hW B D hB hb hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have he : D ^ (249 / 256 + ε) =
      D ^ ε * (D ^ ((1 : ℝ) / 2) * (D ^ ((33 : ℝ) / 32)) ^ ((11 : ℝ) / 24)) := by
    rw [← Real.rpow_mul hD0.le, ← Real.rpow_add hD0, ← Real.rpow_add hD0]
    congr 1
    ring
  refine (h ξ W hW B D hB hb hD1).trans ?_
  rw [he, ← mul_assoc C]
  apply mul_le_mul_of_nonneg_right _ hB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

end

end LocalUniformity.Eisenstein.MuZ

theorem _root_.«LocalUniformity».«Eisenstein».«MuZ».«mobiusSaving» : _root_.«LocalUniformity».«Eisenstein».«MuZSpec».«mobiusSavingStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«MuZ».«mobiusSaving_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZMuRows».«mobiusRows»)
theorem _root_.«LocalUniformity».«Eisenstein».«MuZ».«mobiusSavingWithLoss» : _root_.«LocalUniformity».«Eisenstein».«MuZSpec».«mobiusSavingWithLossStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«MuZ».«mobiusSavingWithLoss_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZMuRows».«mobiusRows»)
