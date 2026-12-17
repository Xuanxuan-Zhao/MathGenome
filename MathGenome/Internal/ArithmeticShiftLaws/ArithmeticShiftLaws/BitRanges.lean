import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BitData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitRanges
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Analysis.Normed.Algebra.Exponential
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Topology BigOperators Classical

namespace ArithmeticShiftLaws

noncomputable section

private theorem bitBase_ge (N : ℕ) : 3 ≤ bitBase N :=
  le_max_left _ _

private theorem bitBase_tendsto : Tendsto bitBase atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) <|
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem bitBase_pow_ge (N k : ℕ) (hk : 0 < k) :
    bitBase N ≤ bitBase N ^ k := by
  have h : 1 ≤ bitBase N := by linarith [bitBase_ge N]
  simpa using pow_le_pow_right₀ h hk

private theorem band_bounds (N : ℕ) (j : ℕ+) :
    3 ≤ bitBase N ^ (2 ^ ((j : ℕ) - 1) : ℕ) ∧
    bitBase N ^ (2 ^ ((j : ℕ) - 1) : ℕ) ≤ bitBase N ^ (2 ^ (j : ℕ) : ℕ) := by
  refine ⟨(bitBase_ge N).trans (bitBase_pow_ge N _ (by positivity)), ?_⟩
  apply pow_le_pow_right₀ (by linarith [bitBase_ge N])
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

private theorem primeBand_eq_sdiff (x y : ℝ) :
    primeBand x y = LocalUniformity.primesUpTo y \ LocalUniformity.primesUpTo x := by
  ext p
  rw [mem_primeBand, Finset.mem_sdiff, LocalUniformity.mem_primesUpTo,
    LocalUniformity.mem_primesUpTo]
  constructor
  · rintro ⟨hp, hx, hy⟩
    exact ⟨⟨hp, hy⟩, fun h => (not_le.mpr hx) h.2⟩
  · rintro ⟨⟨hp, hy⟩, hx⟩
    exact ⟨hp, lt_of_not_ge (fun h => hx ⟨hp, h⟩), hy⟩

private theorem band_reciprocal_tendsto (j : ℕ+) :
    Tendsto (fun N : ℕ => ∑ p ∈ bitPrimeBand N j, (1 : ℝ) / p)
      atTop (𝓝 (Real.log 2)) := by
  obtain ⟨C, hC, hinterval⟩ := PrimeEstimates.reciprocalInterval
  let k : ℕ := 2 ^ ((j : ℕ) - 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hj : (2 ^ (j : ℕ) : ℕ) = k * 2 := by
    dsimp [k]
    conv_lhs => rw [show (j : ℕ) = ((j : ℕ) - 1) + 1 by have := j.pos; omega]
    rw [pow_succ]
  have hlog : ∀ N, 0 < Real.log (bitBase N ^ k) := fun N =>
    Real.log_pos (by linarith [(band_bounds N j).1])
  have hlim : Tendsto (fun N => Real.log (bitBase N ^ k)) atTop atTop := by
    apply tendsto_atTop_mono _ (Real.tendsto_log_atTop.comp bitBase_tendsto)
    exact fun N => Real.log_le_log (by linarith [bitBase_ge N]) (bitBase_pow_ge N k hk)
  have hb := (tendsto_const_nhds (x := C)).mul hlim.inv_tendsto_atTop
  rw [mul_zero] at hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hb
  rw [Real.dist_eq]
  have he : Real.log (Real.log (bitBase N ^ (2 ^ (j : ℕ) : ℕ)) /
      Real.log (bitBase N ^ k)) = Real.log 2 := by
    rw [hj, pow_mul, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (hlog N).ne']
  have ht := hinterval (bitBase N ^ k) (bitBase N ^ (2 ^ (j : ℕ) : ℕ))
    (band_bounds N j).1 (band_bounds N j).2
  rw [he] at ht
  simpa only [bitPrimeBand, BitDataSpec.bitPrimeBand, primeBand_eq_sdiff, div_eq_mul_inv, k]
    using! ht

private abbrev BitPosition := ℕ+ × ℤ

private def bandPrimes (N : ℕ) (S : Finset BitPosition) : Finset ℕ :=
  S.biUnion (fun a => bitPrimeBand N a.1)

private def primePositions (N : ℕ) (S : Finset BitPosition) (p : ℕ) : Finset BitPosition :=
  S.filter (fun a => p ∈ bitPrimeBand N a.1)

private def hitResidues (N : ℕ) (S : Finset BitPosition) (p : ℕ) : Finset (ZMod p) :=
  (primePositions N S p).image (fun a => (-a.2 : ℤ))

private def hitDensity (N : ℕ) (S : Finset BitPosition) (p : ℕ) : ℝ :=
  (hitResidues N S p).card / (p : ℝ)

private theorem band_prime {N p : ℕ} {j : ℕ+} (hp : p ∈ bitPrimeBand N j) :
    p.Prime ∧ bitBase N < (p : ℝ) ∧ (p : ℝ) ≤ bitBase N ^ (2 ^ (j : ℕ) : ℕ) := by
  obtain ⟨hprime, hlo, hhi⟩ := (mem_primeBand _ _ _).mp hp
  exact ⟨hprime, (bitBase_pow_ge N _ (by positivity)).trans_lt hlo, hhi⟩

private theorem band_index_unique {N p : ℕ} {j k : ℕ+}
    (hj : p ∈ bitPrimeBand N j) (hk : p ∈ bitPrimeBand N k) : j = k := by
  have h (a b : ℕ+) (hab : (a : ℕ) < (b : ℕ))
      (ha : p ∈ bitPrimeBand N a) (hb : p ∈ bitPrimeBand N b) : False := by
    have hpow : bitBase N ^ (2 ^ (a : ℕ) : ℕ) ≤
        bitBase N ^ (2 ^ ((b : ℕ) - 1) : ℕ) := by
      apply pow_le_pow_right₀ (by linarith [bitBase_ge N])
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge ((band_prime ha).2.2.trans hpow)) ((mem_primeBand _ _ _).mp hb).2.1
  rcases lt_trichotomy (j : ℕ) (k : ℕ) with hl | he | hg
  · exact (h j k hl hj hk).elim
  · exact Subtype.ext he
  · exact (h k j hg hk hj).elim

/-- Large band primes distinguish all the shifts requested in their band. -/
private theorem hitResidues_card_eventually (S : Finset BitPosition) :
    ∀ᶠ N in atTop, ∀ p, (hitResidues N S p).card = (primePositions N S p).card := by
  let M := (S ×ˢ S).sup (fun ab : BitPosition × BitPosition => (ab.1.2 - ab.2.2).natAbs)
  filter_upwards [bitBase_tendsto.eventually_gt_atTop (M : ℝ)] with N hN
  intro p
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  obtain ⟨haS, hap⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hbp⟩ := Finset.mem_filter.mp hb
  have hd : (p : ℤ) ∣ a.2 - b.2 := by
    have hm := (ZMod.intCast_eq_intCast_iff (-a.2) (-b.2) p).mp he
    rw [Int.modEq_iff_dvd] at hm
    simpa [sub_eq_add_neg, add_comm] using hm
  have hpm : M < p := by exact_mod_cast hN.trans (band_prime hap).2.1
  have hab : (a.2 - b.2).natAbs ≤ M :=
    Finset.le_sup (b := (a, b)) (f := fun ab : BitPosition × BitPosition => (ab.1.2 - ab.2.2).natAbs)
      (Finset.mem_product.mpr ⟨haS, hbS⟩)
  have hzero : a.2 - b.2 = 0 := by
    by_contra hn
    have hdiv : p ∣ (a.2 - b.2).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le_of_gt (hab.trans_lt hpm)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv)
  exact Prod.ext (band_index_unique hap hbp) (sub_eq_zero.mp hzero)

private theorem hitDensity_nonneg (N : ℕ) (S : Finset BitPosition) (p : ℕ) :
    0 ≤ hitDensity N S p := by
  unfold hitDensity
  positivity

private theorem hitDensity_le_inv_base {N p : ℕ} {S : Finset BitPosition}
    (hp : p ∈ bandPrimes N S) : hitDensity N S p ≤ (S.card : ℝ) / bitBase N := by
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hp
  have hcard : (hitResidues N S p).card ≤ S.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  apply (div_le_div_of_nonneg_right (show ((hitResidues N S p).card : ℝ) ≤ S.card by exact_mod_cast hcard) (Nat.cast_nonneg p)).trans
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [bitBase_ge N])
    (band_prime ha).2.1.le

private theorem density_sum_tendsto (S : Finset BitPosition) :
    Tendsto (fun N => ∑ p ∈ bandPrimes N S, hitDensity N S p)
      atTop (𝓝 (S.card * Real.log 2)) := by
  have hsum :
      Tendsto (fun N : ℕ => ∑ a ∈ S, ∑ p ∈ bitPrimeBand N a.1, (1 : ℝ) / p)
        atTop (𝓝 (S.card * Real.log 2)) := by
    simpa using tendsto_finsetSum S (fun a _ => band_reciprocal_tendsto a.1)
  refine hsum.congr' ?_
  filter_upwards [hitResidues_card_eventually S] with N hN
  symm
  calc
    _ = ∑ p ∈ bandPrimes N S, ∑ a ∈ S, if p ∈ bitPrimeBand N a.1 then (1 : ℝ) / p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hitDensity, hN, ← Finset.sum_filter]
      simp [primePositions, div_eq_mul_inv]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hp => ⟨Finset.mem_biUnion.mpr ⟨a, ha, hp⟩, hp⟩⟩

private theorem bandPrimes_upper {N p : ℕ} {S : Finset BitPosition}
    (hp : p ∈ bandPrimes N S) : (p : ℝ) ≤ bitBase N ^ (S.sup fun a => 2 ^ (a.1 : ℕ)) := by
  obtain ⟨a, haS, ha⟩ := Finset.mem_biUnion.mp hp
  exact (band_prime ha).2.2.trans <| pow_le_pow_right₀ (by linarith [bitBase_ge N])
    (Finset.le_sup (f := fun a => 2 ^ (a.1 : ℕ)) haS)

private def hit (N : ℕ) (S : Finset BitPosition) (p : ℕ) (n : ℤ) : Prop :=
  (n : ZMod p) ∈ hitResidues N S p

private theorem hit_iff (N : ℕ) (S : Finset BitPosition) (p : ℕ) (n : ℤ) :
    hit N S p n ↔ ∃ a ∈ S, p ∈ bitPrimeBand N a.1 ∧ (p : ℤ) ∣ n + a.2 := by
  unfold hit hitResidues
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, ?_⟩
    have hm := (ZMod.intCast_eq_intCast_iff (-a.2) n p).mp he
    rw [Int.modEq_iff_dvd] at hm
    simpa using hm
  · rintro ⟨a, ha, hap, hd⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, hap⟩,
      (ZMod.intCast_eq_intCast_iff (-a.2) n p).mpr ?_⟩
    rw [Int.modEq_iff_dvd]
    simpa using hd


open LocalUniformity.WeightMomSpec (residueAt residueMean)
open private residueMean_event from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private lemma prefix_sum_int (N : ℕ) (f : ℤ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, f (n : ℤ)) =
      ∑ n ∈ (⟨0, (N : ℝ)⟩ : LocalUniformity.ShortInterval).integers, f n := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  change (∑ n ∈ Finset.Icc 1 N, f (e n)) = _
  rw [← Finset.sum_map (e := e) (f := f)]
  congr 1
  ext n
  simp only [Finset.mem_map, Finset.mem_Icc, LocalUniformity.ShortInterval.integers,
    zero_add, Int.floor_zero, Int.floor_natCast, Finset.mem_Ioc]
  change (∃ a : ℕ, (1 ≤ a ∧ a ≤ N) ∧ (a : ℤ) = n) ↔ 0 < n ∧ n ≤ (N : ℤ)
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  · rintro ⟨hn, hN⟩
    have he := Int.toNat_of_nonneg hn.le
    exact ⟨n.toNat, ⟨by omega, by omega⟩, he⟩

/-- CRT compares one fixed intersection to its density under independent residues. -/
private theorem intersection_error (N : ℕ) (hN : 0 < N) (S : Finset BitPosition)
    (T : Finset ℕ) (hT : T ⊆ bandPrimes N S) :
    |CoreSpec.prefixAverage N
        (fun n => if ∀ p ∈ T, hit N S p (n : ℤ) then 1 else 0) -
      (∏ p ∈ T, hitDensity N S p)| ≤ (∏ p ∈ T, (p : ℝ)) / (N : ℝ) := by
  classical
  let d : T → ℕ := Subtype.val
  have hp (i : T) : (d i).Prime := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (hT i.property)
    exact (band_prime ha).1
  let (i : T) : NeZero (d i) := ⟨(hp i).ne_zero⟩
  have hcop : Pairwise (fun i j => Nat.Coprime (d i) (d j)) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hij (Subtype.ext he))
  let A (i : T) : Finset (ZMod (d i)) := hitResidues N S (d i)
  let F (x : ∀ i : T, ZMod (d i)) : ℝ :=
    if ∀ i ∈ (Finset.univ : Finset T), x i ∈ A i then 1 else 0
  have hmean : residueMean d F = ∏ p ∈ T, hitDensity N S p := by
    calc
      residueMean d F = ∏ i : T, ((A i).card : ℝ) / (d i : ℝ) := by
        convert residueMean_event d A (Finset.univ : Finset T) using 2
        funext x
        unfold F
        split_ifs <;> rfl
      _ = _ := Finset.prod_coe_sort T (fun p => hitDensity N S p)
  have hF (n : ℤ) : F (residueAt d n) = if ∀ p ∈ T, hit N S p n then 1 else 0 := by
    simp only [F, residueAt, Finset.mem_univ, true_implies]
    congr 1
    exact propext Subtype.forall
  have h := LocalUniformity.WeightMom.crtEstimate d hcop ⟨0, (N : ℝ)⟩ F 1
    (show (0 : ℝ) < N by exact_mod_cast hN) (fun x => by unfold F; split_ifs <;> norm_num)
  simp only [one_mul, hmean, hF] at h
  rw [← prefix_sum_int] at h
  unfold CoreSpec.prefixAverage
  have hNR : (N : ℝ) ≠ 0 := by positivity
  rw [show (∑ n ∈ Finset.Icc 1 N, if ∀ p ∈ T, hit N S p (n : ℤ) then (1 : ℝ) else 0) /
      (N : ℝ) - (∏ p ∈ T, hitDensity N S p) =
      ((∑ n ∈ Finset.Icc 1 N, if ∀ p ∈ T, hit N S p (n : ℤ) then (1 : ℝ) else 0) -
        (N : ℝ) * (∏ p ∈ T, hitDensity N S p)) / (N : ℝ) by field_simp]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  exact div_le_div_of_nonneg_right (h.trans_eq (Finset.prod_coe_sort T (fun p => (p : ℝ))))
    (Nat.cast_nonneg N)


private def elementarySum (s : Finset ℕ) (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard m, ∏ p ∈ T, q p

private theorem elementarySum_newton (s : Finset ℕ) (q : ℕ → ℝ) (m : ℕ) :
    (m : ℝ) * elementarySum s q m = (-1 : ℝ) ^ (m + 1) *
      ∑ a ∈ (Finset.antidiagonal m).filter (fun a => a.1 < m),
        (-1 : ℝ) ^ a.1 * elementarySum s q a.1 * (∑ p ∈ s, q p ^ a.2) := by
  classical
  let e : s ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let ev : MvPolynomial s ℝ →+* ℝ := MvPolynomial.eval fun i : s => q (e i)
  have hu : (Finset.univ : Finset s).map e = s := by ext; simp [e]
  have hes (k : ℕ) : ev (MvPolynomial.esymm s ℝ k) = elementarySum s q k := by
    unfold MvPolynomial.esymm elementarySum
    simp only [map_sum, map_prod, ev, MvPolynomial.eval_X]
    conv_rhs => rw [← hu, Finset.powersetCard_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro T _
    change _ = ∏ p ∈ T.map e, q p
    rw [Finset.prod_map]
  have hps (k : ℕ) : ev (MvPolynomial.psum s ℝ k) = ∑ p ∈ s, q p ^ k := by
    unfold MvPolynomial.psum
    simp only [map_sum, map_pow, ev, MvPolynomial.eval_X]
    exact Finset.sum_coe_sort s (fun p => q p ^ k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hes, hps]
    using congrArg ev (MvPolynomial.mul_esymm_eq_sum s ℝ m)

private theorem density_power_sum_tendsto (S : Finset BitPosition) (k : ℕ) (hk : 1 < k) :
    Tendsto (fun N => ∑ p ∈ bandPrimes N S, hitDensity N S p ^ k) atTop (𝓝 0) := by
  let b (N : ℕ) := (S.card : ℝ) / bitBase N
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (S.card : ℝ))).mul bitBase_tendsto.inv_tendsto_atTop
  have hz : Tendsto (fun N => b N ^ (k - 1) *
      (∑ p ∈ bandPrimes N S, hitDensity N S p)) atTop (𝓝 0) := by
    simpa [zero_pow (show k - 1 ≠ 0 by omega)] using
      (hb.pow (k - 1)).mul (density_sum_tendsto S)
  refine squeeze_zero (fun N => Finset.sum_nonneg fun p _ => pow_nonneg (hitDensity_nonneg N S p) _) ?_ hz
  intro N
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hq := hitDensity_nonneg N S p
  have h := pow_le_pow_left₀ hq (hitDensity_le_inv_base hp) (k - 1)
  rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
  simpa only [Nat.add_sub_cancel] using mul_le_mul_of_nonneg_right h hq


/-- In Newton’s identity only the first power sum contributes in the limit. -/
private theorem elementarySum_tendsto (S : Finset BitPosition) (m : ℕ) :
    Tendsto (fun N => elementarySum (bandPrimes N S) (hitDensity N S) m)
      atTop (𝓝 ((S.card * Real.log 2) ^ m / (m.factorial : ℝ))) := by
  let L : ℝ := S.card * Real.log 2
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      have h : ∀ N, elementarySum (bandPrimes N S) (hitDensity N S) 0 = 1 := by
        simp [elementarySum]
      simpa only [h, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using tendsto_const_nhds
    | succ m =>
      let I := (Finset.antidiagonal (m + 1)).filter (fun a => a.1 < m + 1)
      let g (a : ℕ × ℕ) : ℝ :=
        if a = (m, 1) then (-1 : ℝ) ^ m * (L ^ m / (m.factorial : ℝ)) * L else 0
      have hterm (a) (ha : a ∈ I) :
          Tendsto (fun N => (-1 : ℝ) ^ a.1 *
            elementarySum (bandPrimes N S) (hitDensity N S) a.1 *
              (∑ p ∈ bandPrimes N S, hitDensity N S p ^ a.2)) atTop (𝓝 (g a)) := by
        obtain ⟨hadd, hlt⟩ := Finset.mem_filter.mp ha
        have he := Finset.mem_antidiagonal.mp hadd
        by_cases h : a = (m, 1)
        · subst a
          simpa [g, L] using
            ((ih m (Nat.lt_succ_self m)).const_mul ((-1 : ℝ) ^ m)).mul (density_sum_tendsto S)
        · have hgt : 1 < a.2 := by
            by_contra! hn
            have h₁ : a.1 = m := by omega
            have h₂ : a.2 = 1 := by omega
            exact h (Prod.ext h₁ h₂)
          simpa [g, h] using ((ih a.1 hlt).const_mul ((-1 : ℝ) ^ a.1)).mul
            (density_power_sum_tendsto S a.2 hgt)
      have hsum := (tendsto_finsetSum I hterm).const_mul ((-1 : ℝ) ^ (m + 1 + 1))
      have hsingle : ∑ a ∈ I, g a = (-1 : ℝ) ^ m * (L ^ m / (m.factorial : ℝ)) * L := by
        rw [Finset.sum_eq_single (m, 1)]
        · simp [g]
        · intro a _ ha
          simp [g, ha]
        · simp [I]
      rw [hsingle] at hsum
      have hs : ((-1 : ℝ) ^ (m + 1 + 1)) *
          ((-1 : ℝ) ^ m * (L ^ m / (m.factorial : ℝ)) * L) =
          L ^ (m + 1) / (m.factorial : ℝ) := by
        rw [pow_succ, pow_succ]
        calc
          _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (L ^ m * L / (m.factorial : ℝ)) := by ring
          _ = _ := by rw [← pow_add, Even.neg_one_pow ⟨m, by omega⟩, one_mul, pow_succ]
      rw [hs] at hsum
      have hN (N : ℕ) : ((m + 1 : ℕ) : ℝ) *
          elementarySum (bandPrimes N S) (hitDensity N S) (m + 1) =
          (-1 : ℝ) ^ (m + 1 + 1) *
          ∑ a ∈ I, (-1 : ℝ) ^ a.1 * elementarySum (bandPrimes N S) (hitDensity N S) a.1 *
            (∑ p ∈ bandPrimes N S, hitDensity N S p ^ a.2) :=
        elementarySum_newton _ _ _
      have hc : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hdiv := (hsum.congr fun N => (hN N).symm).div_const ((m + 1 : ℕ) : ℝ)
      simpa only [mul_div_cancel_left₀ _ hc, div_div, Nat.factorial_succ, Nat.cast_mul,
        mul_comm (m.factorial : ℝ), L] using hdiv

private def intersectionSum (N : ℕ) (S : Finset BitPosition) (m : ℕ) : ℝ :=
  ∑ T ∈ (bandPrimes N S).powersetCard m,
    CoreSpec.prefixAverage N (fun n => if ∀ p ∈ T, hit N S p (n : ℤ) then 1 else 0)

private theorem intersectionSum_tendsto (S : Finset BitPosition) (m : ℕ) :
    Tendsto (fun N => intersectionSum N S m)
      atTop (𝓝 ((S.card * Real.log 2) ^ m / (m.factorial : ℝ))) := by
  let K : ℕ := S.sup fun a => 2 ^ (a.1 : ℕ)
  let b (N : ℕ) : ℝ := bitBase N ^ K
  have hb (N : ℕ) : 1 ≤ b N := one_le_pow₀ (by linarith [bitBase_ge N])
  have hcard (N : ℕ) : ((bandPrimes N S).card : ℝ) ≤ 2 * b N := by
    have hsub : bandPrimes N S ⊆ Finset.range (⌊b N⌋₊ + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (bandPrimes_upper hp)))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hc' : ((bandPrimes N S).card : ℝ) ≤ (⌊b N⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le (show 0 ≤ b N from (zero_le_one.trans (hb N))), hb N]
  -- Both the number of subsets and the modulus of each intersection are polylogarithmic.
  have hbound :
      ∀ᶠ N in atTop, |intersectionSum N S m - elementarySum (bandPrimes N S) (hitDensity N S) m| ≤
        (2 : ℝ) ^ m * (Real.log (N : ℝ) ^ (K * (m + m)) / (N : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3] with N hN hlog
    let P := bandPrimes N S
    have hmax : bitBase N = Real.log (N : ℝ) := max_eq_right hlog
    unfold intersectionSum elementarySum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ T ∈ P.powersetCard m, (∏ p ∈ T, (p : ℝ)) / (N : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT =>
          intersection_error N hN S T (Finset.mem_powersetCard.mp hT).1)
      _ ≤ ∑ _T ∈ P.powersetCard m, b N ^ m / (N : ℝ) := by
        apply Finset.sum_le_sum
        intro T hT
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        calc
          _ ≤ ∏ _p ∈ T, b N := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp =>
            bandPrimes_upper ((Finset.mem_powersetCard.mp hT).1 hp))
          _ = _ := by simp [(Finset.mem_powersetCard.mp hT).2]
      _ ≤ (2 * b N) ^ m * (b N ^ m / (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (pow_nonneg (zero_le_one.trans (hb N)) _) (Nat.cast_nonneg N))
        have hc : (P.card.choose m : ℝ) ≤ (P.card : ℝ) ^ m := by
          exact_mod_cast Nat.choose_le_pow P.card m
        exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard N) m)
      _ = _ := by rw [mul_pow, mul_assoc, ← mul_div_assoc, ← pow_add]; simp [b, hmax, pow_mul]
  have hlim : Tendsto (fun N : ℕ =>
      (2 : ℝ) ^ m * (Real.log (N : ℝ) ^ (K * (m + m)) / (N : ℝ))) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (K * (m + m)) one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ m))
  have herr : Tendsto (fun N => intersectionSum N S m -
      elementarySum (bandPrimes N S) (hitDensity N S) m) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim
  simpa only [sub_add_cancel, zero_add] using herr.add (elementarySum_tendsto S m)


private def chanceIndicator (P : Prop) : ℝ := if P then 1 else 0

private def noHits (N : ℕ) (S : Finset BitPosition) : ℝ :=
  CoreSpec.prefixAverage N (fun n => chanceIndicator (∀ p ∈ bandPrimes N S, ¬ hit N S p n))

private def hitCount (N : ℕ) (S : Finset BitPosition) (n : ℕ) : ℕ :=
  ((bandPrimes N S).filter (fun p => hit N S p n)).card

private theorem hitCount_choose (N : ℕ) (S : Finset BitPosition) (n m : ℕ) :
    ((hitCount N S n).choose m : ℝ) =
      ∑ T ∈ (bandPrimes N S).powersetCard m, (if ∀ p ∈ T, hit N S p n then 1 else 0) := by
  rw [hitCount, ← Finset.card_powersetCard, ← Finset.sum_filter]
  have he : ((bandPrimes N S).filter (fun p => hit N S p n)).powersetCard m =
      ((bandPrimes N S).powersetCard m).filter (fun T => ∀ p ∈ T, hit N S p n) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    grind
  rw [← he]
  simp

private theorem prefix_mono (N : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    CoreSpec.prefixAverage N f ≤ CoreSpec.prefixAverage N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n) (Nat.cast_nonneg N)

private def alternatingIntersections (N : ℕ) (S : Finset BitPosition) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * intersectionSum N S k

private theorem prefix_sum {ι : Type*} (N : ℕ) (T : Finset ι) (F : ι → ℕ → ℝ) :
    CoreSpec.prefixAverage N (fun n => ∑ i ∈ T, F i n) =
      ∑ i ∈ T, CoreSpec.prefixAverage N (F i) := by
  unfold CoreSpec.prefixAverage
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem prefix_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    CoreSpec.prefixAverage N (fun n => c * f n) = c * CoreSpec.prefixAverage N f := by
  simp only [CoreSpec.prefixAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem alternatingIntersections_average (N : ℕ) (S : Finset BitPosition) (m : ℕ) :
    alternatingIntersections N S m = CoreSpec.prefixAverage N (fun n =>
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((hitCount N S n).choose k : ℝ)) := by
  unfold alternatingIntersections intersectionSum
  simp_rw [hitCount_choose, prefix_sum, prefix_mul, prefix_sum]

private theorem alternating_choose (r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (r.choose k : ℝ)) =
      if r = 0 then 1 else (-1 : ℝ) ^ m * ((r - 1).choose m : ℝ) := by
  cases r with
  | zero => simp [Finset.sum_range_succ']
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := r) (m := m))

private theorem noHits_even (N : ℕ) (S : Finset BitPosition) (m : ℕ) (hm : Even m) :
    noHits N S ≤ alternatingIntersections N S m := by
  rw [noHits, alternatingIntersections_average]
  apply prefix_mono
  intro n
  rw [alternating_choose, hm.neg_one_pow, one_mul]
  have he : hitCount N S n = 0 ↔ ∀ p ∈ bandPrimes N S, ¬ hit N S p n := by
    simp [hitCount, Finset.filter_eq_empty_iff]
  rw [← he]
  unfold chanceIndicator
  split_ifs <;> first | exact le_rfl | exact Nat.cast_nonneg _

private theorem noHits_odd (N : ℕ) (S : Finset BitPosition) (m : ℕ) (hm : Odd m) :
    alternatingIntersections N S m ≤ noHits N S := by
  rw [noHits, alternatingIntersections_average]
  apply prefix_mono
  intro n
  rw [alternating_choose, hm.neg_one_pow, neg_one_mul]
  have he : hitCount N S n = 0 ↔ ∀ p ∈ bandPrimes N S, ¬ hit N S p n := by
    simp [hitCount, Finset.filter_eq_empty_iff]
  rw [← he]
  unfold chanceIndicator
  split_ifs <;> first | exact le_rfl | exact neg_nonpos.mpr (Nat.cast_nonneg _)

private theorem noHits_tendsto (S : Finset BitPosition) :
    Tendsto (fun N => noHits N S) atTop (𝓝 ((1 / 2 : ℝ) ^ S.card)) := by
  let L : ℝ := S.card * Real.log 2
  let z := (1 / 2 : ℝ) ^ S.card
  let A (m : ℕ) := ∑ k ∈ Finset.range (m + 1), (-L) ^ k / (k.factorial : ℝ)
  have he : Real.exp (-L) = z := by
    rw [show -L = (S.card : ℝ) * (-Real.log 2) by simp [L]]
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [z, one_div]
  have hseries := (NormedSpace.expSeries_div_hasSum_exp (-L)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ, he] at hseries
  have hA : Tendsto A atTop (𝓝 z) := hseries.comp (tendsto_add_atTop_nat 1)
  have htrunc (m : ℕ) : Tendsto (fun N => alternatingIntersections N S m) atTop (𝓝 (A m)) := by
    unfold alternatingIntersections A
    refine tendsto_finsetSum _ (fun k _ => ?_)
    convert (intersectionSum_tendsto S k).const_mul ((-1 : ℝ) ^ k) using 1
    rw [show -L = (-1 : ℝ) * L by ring, mul_pow, mul_div_assoc]
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hA).1 y hy)
    have hpar : Odd (2 * K + 1) := ⟨K, by omega⟩
    filter_upwards [(tendsto_order.1 (htrunc (2 * K + 1))).1 y (hK _ (by omega))] with N hN
    exact hN.trans_le (noHits_odd N S _ hpar)
  · obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hA).2 y hy)
    have hpar : Even (2 * K) := ⟨K, by omega⟩
    filter_upwards [(tendsto_order.1 (htrunc (2 * K))).2 y (hK _ (by omega))] with N hN
    exact (noHits_even N S _ hpar).trans_lt hN


private def avoidsAt (N : ℕ) (n : ℤ) (a : BitPosition) : Prop :=
  ∀ p ∈ bitPrimeBand N a.1, ¬ (p : ℤ) ∣ n + a.2

private theorem noHits_iff (N : ℕ) (S : Finset BitPosition) (n : ℤ) :
    (∀ p ∈ bandPrimes N S, ¬ hit N S p n) ↔ ∀ a ∈ S, avoidsAt N n a := by
  constructor
  · intro h a ha p hp hd
    exact h p (Finset.mem_biUnion.mpr ⟨a, ha, hp⟩) ((hit_iff N S p n).mpr ⟨a, ha, hp, hd⟩)
  · intro h p _ hp
    obtain ⟨a, ha, hap, hd⟩ := (hit_iff N S p n).mp hp
    exact h a ha p hap hd

private def patternMass (N : ℕ) (onePositions zeroPositions : Finset BitPosition) : ℝ :=
  CoreSpec.prefixAverage N (fun n =>
    chanceIndicator ((∀ a ∈ onePositions, avoidsAt N n a) ∧
      (∀ a ∈ zeroPositions, ¬ avoidsAt N n a)))

private theorem patternMass_tendsto (A B : Finset BitPosition) (hAB : Disjoint A B) :
    Tendsto (fun N => patternMass N A B) atTop (𝓝 ((1 / 2 : ℝ) ^ (A.card + B.card))) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    simpa only [patternMass, Finset.card_empty, add_zero, Finset.notMem_empty, false_implies,
      implies_true, and_true, ← noHits_iff, noHits] using noHits_tendsto A
  | @insert a B ha ih =>
    have hna : a ∉ A := fun h => Finset.disjoint_left.mp hAB h (Finset.mem_insert_self _ _)
    have hAB' : Disjoint A B := hAB.mono_right (Finset.subset_insert _ _)
    have haB : Disjoint (insert a A) B := by
      rw [Finset.disjoint_insert_left]
      exact ⟨ha, hAB'⟩
    have hsplit (N : ℕ) : patternMass N A (insert a B) =
        patternMass N A B - patternMass N (insert a A) B := by
      unfold patternMass CoreSpec.prefixAverage
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      simp only [Finset.forall_mem_insert, chanceIndicator]
      by_cases hp : avoidsAt N n a <;> simp [hp]
    have ht := ((ih A hAB').sub (ih (insert a A) haB)).congr (fun N => (hsplit N).symm)
    rw [Finset.card_insert_of_notMem hna, Nat.add_right_comm A.card 1 B.card, pow_succ] at ht
    rw [Finset.card_insert_of_notMem ha, ← Nat.add_assoc, pow_succ]
    have he (x : ℝ) : x * (1 / 2) = x - x * (1 / 2) := by ring
    rw [he]
    exact ht

private theorem signedBit_eq_pattern {N n : ℕ} (default : ℕ+ → ℝ) (a : BitPosition)
    (b : Bool) (h : 0 < (n : ℤ) + a.2) :
    (CoreSpec.signedExtension (default a.1) (BitDataSpec.divisibilityBit N a.1)
      ((n : ℤ) + a.2) = (if b then (1 : ℝ) else 0)) ↔
      (if b then avoidsAt N n a else ¬ avoidsAt N n a) := by
  have hcast := Int.toNat_of_nonneg h.le
  have he : CoreSpec.Avoids ((n : ℤ) + a.2).toNat (bitPrimeBand N a.1) ↔ avoidsAt N n a := by
    unfold CoreSpec.Avoids avoidsAt
    have hd (p : ℕ) : p ∣ ((n : ℤ) + a.2).toNat ↔ (p : ℤ) ∣ (n : ℤ) + a.2 := by
      rw [← Int.natCast_dvd_natCast, hcast]
    simp only [hd]
  simp only [CoreSpec.signedExtension, ite_eq_left h, BitDataSpec.divisibilityBit, he]
  cases b <;> by_cases hp : avoidsAt N n a <;> simp [hp]

theorem fairBitPatterns : BitRangesSpec.fairBitPatternsStatement := by
  classical
  intro default S pattern
  let A := S.filter (fun a => pattern a = true)
  let B := S.filter (fun a => pattern a = false)
  let M := S.sup (fun a => a.2.natAbs)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    simp [h₁] at h₂
  have hcards : A.card + B.card = S.card := by
    have he : B = S.filter (fun a => ¬ pattern a = true) := by
      ext a
      cases h : pattern a <;> simp [B, h]
    rw [he, Finset.card_filter_add_card_filter_not]
  let f (N n : ℕ) := chanceIndicator
    (∀ a ∈ S, CoreSpec.signedExtension (default a.1) (BitDataSpec.divisibilityBit N a.1)
      ((n : ℤ) + a.2) = (if pattern a then (1 : ℝ) else 0))
  let g (N n : ℕ) := chanceIndicator ((∀ a ∈ A, avoidsAt N n a) ∧
      (∀ a ∈ B, ¬ avoidsAt N n a))
  have hfg (N n : ℕ) (hn : M < n) : f N n = g N n := by
    unfold f g
    congr 1
    apply propext
    have hpos (a : BitPosition) (ha : a ∈ S) : 0 < (n : ℤ) + a.2 := by
      have hm : a.2.natAbs ≤ M := Finset.le_sup (f := fun a => a.2.natAbs) ha
      omega
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨haS, hp⟩ := Finset.mem_filter.mp ha
        simpa [hp] using (signedBit_eq_pattern default a (pattern a) (hpos a haS)).mp (h a haS)
      · intro a ha
        obtain ⟨haS, hp⟩ := Finset.mem_filter.mp ha
        simpa [hp] using (signedBit_eq_pattern default a (pattern a) (hpos a haS)).mp (h a haS)
    · intro ⟨hA, hB⟩ a ha
      apply (signedBit_eq_pattern default a (pattern a) (hpos a ha)).mpr
      cases hp : pattern a
      · simpa [hp] using hB a (Finset.mem_filter.mpr ⟨ha, hp⟩)
      · simpa [hp] using hA a (Finset.mem_filter.mpr ⟨ha, hp⟩)
  -- Only the first M centres can read a default at a nonpositive argument.
  have herror (N : ℕ) :
      |CoreSpec.prefixAverage N (f N) - CoreSpec.prefixAverage N (g N)| ≤ (M : ℝ) / N := by
    unfold CoreSpec.prefixAverage
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |f N n - g N n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (if n ≤ M then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n ≤ M
        · rw [ite_eq_left hn]
          simp only [f, g, chanceIndicator]
          split_ifs <;> norm_num
        · rw [ite_eq_right hn, hfg N n (lt_of_not_ge hn), sub_self, abs_zero]
      _ ≤ (M : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show ((Finset.Icc 1 N).filter (fun n => n ≤ M)).card ≤ M from
          (Finset.card_le_card (t := Finset.Icc 1 M) (fun n hn =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
              (Finset.mem_filter.mp hn).2⟩)).trans (by simp))
  have hz : Tendsto (fun N : ℕ => (M : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (M : ℝ)
  have herr : Tendsto (fun N => CoreSpec.prefixAverage N (f N) - CoreSpec.prefixAverage N (g N))
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using squeeze_zero (fun _ => abs_nonneg _) herror hz
  have hp := patternMass_tendsto A B hAB
  rw [hcards] at hp
  have hp' : Tendsto (fun N => CoreSpec.prefixAverage N (g N)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ S.card)) := hp
  have hf : Tendsto (fun N => CoreSpec.prefixAverage N (f N)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ S.card)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add hp'
  apply hf.congr
  intro N
  unfold CoreSpec.prefixAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [f, chanceIndicator]
  split_ifs <;> rfl


end

end ArithmeticShiftLaws
