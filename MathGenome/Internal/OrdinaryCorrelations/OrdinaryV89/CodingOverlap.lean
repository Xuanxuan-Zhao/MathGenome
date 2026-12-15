import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingOverlap
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingHits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingOverlap

open CodingDrawsSpec CodingHitsSpec CodingOverlapSpec
open private logHeight_atTop pool_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

noncomputable section

abbrev candidatePrimes := CodingOverlapSpec.candidatePrimes
abbrev sharedPrimes := CodingOverlapSpec.sharedPrimes

private theorem auxiliary_product {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    ∃ s : Finset Nat.Primes, s ⊆ auxiliaryPrimes H ∧ s.card = auxiliaryCount H ∧
      ∏ p ∈ s, p.val = d := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  exact ⟨s, (Finset.mem_powersetCard.mp hs).1, (Finset.mem_powersetCard.mp hs).2, rfl⟩

private theorem prime_dvd_product {p : Nat.Primes} {s : Finset Nat.Primes} :
    p.val ∣ ∏ q ∈ s, q.val ↔ p ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.property.not_dvd_one]
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, p.property.dvd_mul, ih, Finset.mem_insert]
    exact or_congr ((q.property.dvd_iff_eq p.property.ne_one).trans (eq_comm.trans Subtype.ext_iff.symm)) Iff.rfl

private theorem prime_cast_ne_zero (p : Nat.Primes) {n : ℕ} (hn : ¬ p.val ∣ n) :
    (n : ZMod p.val) ≠ 0 :=
  fun h => hn ((ZMod.natCast_eq_zero_iff n p.val).mp h)

private theorem residue_sub_eq {H : ℕ} {C : ℝ} {b d e : ℕ} {z : ProfiniteInt}
    {p : PoolPrime H C} {h k : ℤ}
    (hp : p ∈ hitPrimes H C b d z h) (hq : p ∈ hitPrimes H C b e z k) :
    (p.val.val : ℤ) ∣ h * (d : ℤ) - k * (e : ℤ) := by
  have ⟨hb, hp⟩ := (CodingHits.memHitPrimes H C b d z h p).mp hp
  have hq := ((CodingHits.memHitPrimes H C b e z k p).mp hq).2
  change ProfiniteInt.residue p.val.val
    (z + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt)) = 0 at hp
  change ProfiniteInt.residue p.val.val
    (z + ((k * (b : ℤ) * (e : ℤ) : ℤ) : ProfiniteInt)) = 0 at hq
  have cast_residue (j : ℤ) : ProfiniteInt.residue p.val.val (j : ProfiniteInt) =
      (j : ZMod p.val.val) := map_intCast (ProfiniteInt.residue p.val.val) j
  rw [map_add, cast_residue (h * (b : ℤ) * (d : ℤ))] at hp
  rw [map_add, cast_residue (k * (b : ℤ) * (e : ℤ))] at hq
  simp only [Int.cast_mul, Int.cast_natCast] at hp hq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he :
      ((b : ZMod p.val.val) * ((h : ZMod p.val.val) * d - (k : ZMod p.val.val) * e)) = 0 := by
    linear_combination hp - hq
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
    (mul_eq_zero.mp he).resolve_left (prime_cast_ne_zero p.val hb)

theorem sharedSubset : sharedSubsetStatement := by
  classical
  intro H C b d e F z p hp
  obtain ⟨hd, he⟩ := Finset.mem_inter.mp hp
  obtain ⟨h, hh, hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨k, hk, he⟩ := Finset.mem_biUnion.mp he
  refine Finset.mem_filter.mpr ⟨?_, h, hh, k, hk, residue_sub_eq hd he⟩
  simp [eligiblePrimes, ((CodingHits.memHitPrimes H C b d z h p).mp hd).1]

theorem disjointHits : disjointHitsStatement := by
  classical
  intro F C D hD hCD
  let A := (F ×ˢ F).sup fun hk => (hk.1 - hk.2).natAbs
  have hC : 0 < C := by linarith
  filter_upwards [CodingBins.separatedPrimes C D hD hCD ∅,
    ((tendsto_rpow_atTop hC).comp logHeight_atTop).eventually_gt_atTop (A : ℝ)] with H hsep hsize
  intro b d _ hd z h hh k hk hne
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨s, hs, _, rfl⟩ := auxiliary_product hd
  have hnd : ¬ p.val.val ∣ ∏ q ∈ s, q.val := by
    intro hdiv
    exact Finset.disjoint_left.mp hsep.1 p.property (hs (prime_dvd_product.mp hdiv))
  have hdif := residue_sub_eq hp hq
  rw [← sub_mul] at hdif
  have hdif := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdif
  rw [Int.cast_mul, Int.cast_natCast] at hdif
  have hz := (mul_eq_zero.mp hdif).resolve_right (prime_cast_ne_zero p.val hnd)
  have hle : (h - k).natAbs ≤ A :=
    Finset.le_sup (f := fun hk : ℤ × ℤ => (hk.1 - hk.2).natAbs)
      (show (h, k) ∈ F ×ˢ F from Finset.mem_product.mpr ⟨hh, hk⟩)
  have hlt : A < p.val.val := by exact_mod_cast hsize.trans (pool_bounds p.property).1
  have hh' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) (by simpa using hle.trans_lt hlt)
  exact hne (sub_eq_zero.mp hh')

theorem distinctOffsets : distinctOffsetsStatement := by
  classical
  intro F
  let A := F.sup Int.natAbs
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp logHeight_atTop)
  filter_upwards [ht.eventually_gt_atTop (A : ℝ)] with H hH
  intro d hd e he hde h hh k hk heq
  obtain ⟨s, hs, hsc, rfl⟩ := auxiliary_product hd
  obtain ⟨t, ht, htc, rfl⟩ := auxiliary_product he
  have hst : ¬ s ⊆ t := fun hsub =>
    hde (congrArg (fun u : Finset Nat.Primes => ∏ p ∈ u, p.val)
      (Finset.eq_of_subset_of_card_le hsub (htc.trans hsc.symm).le))
  obtain ⟨p, hp, hpt⟩ := Finset.not_subset.mp hst
  have hf := prime_cast_ne_zero p (fun hdvd => hpt (prime_dvd_product.mp hdvd))
  have heq' := congrArg (fun x : ℤ => (x : ZMod p.val)) heq
  simp only [Int.cast_mul, Int.cast_natCast] at heq'
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (prime_dvd_product.mpr hp), mul_zero, eq_comm] at heq'
  have hkz := (mul_eq_zero.mp heq').resolve_right hf
  have hsmall : k.natAbs ≤ A := Finset.le_sup (Finset.mem_of_mem_erase hk)
  have hpA : A < p.val := by
    have hlog := (CodingDraws.memAuxiliaryPrimes H p).mp (hs hp)
    change (A : ℝ) < Real.exp (logHeight H ^ (1 / 5 : ℝ)) at hH
    have hlt := hH.trans (Real.exp_lt_exp.mpr hlog.1)
    rw [Real.exp_log (by exact_mod_cast p.property.pos)] at hlt
    exact_mod_cast hlt
  exact Finset.ne_of_mem_erase hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hkz) (by simpa using hsmall.trans_lt hpA))


private theorem prime_divisor_count {H : ℕ} {C : ℝ} (s : Finset (PoolPrime H C))
    {n : ℕ} (hn : 0 < n) (hs : ∀ p ∈ s, p.val.val ∣ n) :
    (s.card : ℝ) * Real.log 2 ≤ Real.log n := by
  let f : PoolPrime H C ↪ ℕ := ⟨fun p => p.val.val,
    fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  have hsub : s.map f ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact Nat.mem_primeFactors.mpr ⟨p.val.property, hs p hp, hn.ne'⟩
  have hp := dvd_trans (Finset.prod_dvd_prod_of_subset (s.map f) n.primeFactors id hsub)
    (Nat.prod_primeFactors_dvd n)
  have hlow : 2 ^ s.card ≤ ∏ q ∈ s.map f, q := by
    rw [Finset.prod_map, ← Finset.prod_const]
    apply Finset.prod_le_prod
    exact fun p _ => p.val.property.two_le
  have hle := hlow.trans (Nat.le_of_dvd hn hp)
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ s.card by positivity)
    (show (2 : ℝ) ^ s.card ≤ (n : ℝ) by exact_mod_cast hle)
  rwa [Real.log_pow] at hlog

theorem candidateCount : candidateCountStatement := by
  classical
  intro F
  let A : ℝ := 2 * (((F.sup Int.natAbs : ℕ) : ℝ) + 1)
  have hA : 1 ≤ A := by dsimp [A]; linarith [show 0 ≤ ((F.sup Int.natAbs : ℕ) : ℝ) by positivity]
  let K₀ := (Real.log A + 1) / Real.log 2
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hK₀ : 0 < K₀ := div_pos (by linarith [Real.log_nonneg hA]) hlog2
  refine ⟨(K₀ * ((F.erase 0).card : ℝ) ^ 2 + 1), by positivity, ?_⟩
  intro C D hD hCD
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1, distinctOffsets F,
    CodingBins.multiplierSizes C D hD hCD] with H hL hne hsize
  intro b d e _ hd he hde
  have small (n : ℕ) (hn : n ∈ auxiliaryFactors H) : (n : ℝ) ≤ H := by
    have hpos : 0 < n := by
      obtain ⟨s, _, _, rfl⟩ := auxiliary_product hn
      exact Finset.prod_pos fun p _ => p.property.pos
    have hlog := (hsize.1 n hn).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        hL.le (show (7 / 12 : ℝ) ≤ 1 by norm_num))
    have hH : 0 < (H : ℝ) := by
      by_contra! hz
      have : (H : ℝ) = 0 := le_antisymm hz (by positivity)
      have hzero : logHeight H = 0 := by simp [logHeight, this]
      linarith
    have hl := Real.exp_le_exp.mpr hlog
    simpa only [logHeight, Real.exp_log (show 0 < (n : ℝ) by exact_mod_cast hpos),
      Real.exp_log hH] using hl
  let S := F.erase 0 ×ˢ F.erase 0
  let P (hk : ℤ × ℤ) := (eligiblePrimes H C b).filter fun p =>
    (p.val.val : ℤ) ∣ hk.1 * (d : ℤ) - hk.2 * (e : ℤ)
  have hsub : candidatePrimes H C b d e F ⊆ S.biUnion P := by
    intro p hp
    obtain ⟨hp, h, hh, k, hk, hdiv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨(h,k), Finset.mem_product.mpr ⟨hh,hk⟩,
      Finset.mem_filter.mpr ⟨hp,hdiv⟩⟩
  have hcard (hk : ℤ × ℤ) (hhk : hk ∈ S) : ((P hk).card : ℝ) ≤ K₀ * logHeight H := by
    obtain ⟨hh,hk'⟩ := Finset.mem_product.mp hhk
    let n := (hk.1 * (d : ℤ) - hk.2 * (e : ℤ)).natAbs
    have hn : 0 < n := Int.natAbs_pos.mpr (sub_ne_zero.mpr (hne d hd e he hde _ hh _ hk'))
    have hdiv := prime_divisor_count (P hk) hn fun p hp => Int.natCast_dvd.mp
      (Finset.mem_filter.mp hp).2
    have habs : (n : ℝ) ≤ A * (H : ℝ) := by
      have hadd := Int.natAbs_sub_le (hk.1 * (d : ℤ)) (hk.2 * (e : ℤ))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hadd
      have hadd' : (n : ℝ) ≤ (hk.1.natAbs : ℝ) * d + (hk.2.natAbs : ℝ) * e := by
        exact_mod_cast hadd
      have bound (j : ℤ) (hj : j ∈ F.erase 0) :
          (j.natAbs : ℝ) ≤ ((F.sup Int.natAbs : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := Int.natAbs) (Finset.mem_of_mem_erase hj)
      refine hadd'.trans ?_
      have h₁ := mul_le_mul (bound _ hh) (small d hd) (by positivity) (by positivity)
      have h₂ := mul_le_mul (bound _ hk') (small e he) (by positivity) (by positivity)
      dsimp [A]
      linarith only [h₁,h₂, (show 0 ≤ (H : ℝ) by positivity)]
    have hH : (H : ℝ) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at habs
      exact (show 0 < (n : ℝ) by exact_mod_cast hn).not_ge habs
    have hlog := Real.log_le_log (show 0 < (n : ℝ) by exact_mod_cast hn) habs
    rw [Real.log_mul (by linarith) hH] at hlog
    have hprod := mul_nonneg (Real.log_nonneg hA) (sub_nonneg.mpr hL.le)
    change _ ≤ (Real.log A + 1) / Real.log 2 * logHeight H
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    change Real.log A + logHeight H ≥ Real.log n at hlog
    nlinarith only [hdiv,hlog,hprod]
  have hc : ((candidatePrimes H C b d e F).card : ℝ) ≤ ∑ hk ∈ S, ((P hk).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hc.trans ((Finset.sum_le_sum hcard).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, S, Finset.card_product, Nat.cast_mul]
  nlinarith only [hL]


private theorem markProbability_bounds {H : ℕ} {D : ℝ}
    (hL : 1 < logHeight H) (hD : 0 ≤ D) :
    0 < markProbability H D ∧ markProbability H D ≤ 1 := by
  unfold markProbability
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL.le (neg_nonpos.mpr hD)⟩

private theorem integrable_finprod_of_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {B : ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) (hb : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ B) :
    Integrable (fun x => ∏ i ∈ s, f i x) μ := by
  apply Integrable.of_bound (Finset.measurable_fun_prod s hf).aestronglyMeasurable (B ^ s.card)
  filter_upwards [] with x
  simp only [Real.norm_eq_abs] at hb ⊢
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hb i hi x)

open scoped Classical in
/-- The two moment bounds for a finite family of independent coordinate events. -/
private theorem bernoulli_moments {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (S i))
    (hi : iIndepSet S μ) (t : ℝ) (ht : 1 ≤ t) :
    let N (x : Ω) := (Finset.univ.filter fun i => x ∈ S i).card
    let A := ∑ i, t * μ.real (S i)
    (∫ x, t ^ N x ∂μ) ≤ Real.exp A ∧
    (∫ x, (N x : ℝ) * t ^ N x ∂μ) ≤ A * Real.exp A := by
  classical
  let X (i : ι) : Ω → ℝ := (S i).indicator (fun _ => 1)
  let a i := t * μ.real (S i)
  let A := ∑ i, a i
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (by linarith) measureReal_nonneg
  let G (i : ι) (x : Ω) := if x ∈ S i then t else 1
  have hG (i : ι) : G i = fun x => 1 + (t-1) * X i x := by
    funext x
    by_cases hx : x ∈ S i <;> simp [G, X, hx]
  have hX i : Measurable (X i) := measurable_const.indicator (hm i)
  have hGm i : Measurable (G i) := measurable_const.ite (hm i) measurable_const
  have hXi : iIndepFun X μ := hi.iIndepFun_indicator
  have hXint i : Integrable (X i) μ := (integrable_const 1).indicator (hm i)
  have hfac i : (∫ x, G i x ∂μ) = 1 + (t-1) * μ.real (S i) := by
    rw [hG, integral_add (integrable_const _) ((hXint i).const_mul _), integral_const,
      integral_const_mul]
    rw [show (∫ x, X i x ∂μ) = μ.real (S i) from integral_indicator_one (hm i)]
    simp
  have hfac0 i : 0 ≤ ∫ x, G i x ∂μ := by
    rw [hfac]
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ht) measureReal_nonneg)
  have hfacle i : (∫ x, G i x ∂μ) ≤ Real.exp (a i) := by
    rw [hfac]
    exact (by
      dsimp [a]
      nlinarith only [show 0 ≤ μ.real (S i) from measureReal_nonneg] :
        1 + (t-1) * μ.real (S i) ≤ a i + 1).trans (Real.add_one_le_exp _)
  have hpow x : t ^ (Finset.univ.filter fun i => x ∈ S i).card = ∏ i, G i x := by
    simp [G, Finset.prod_ite, Finset.prod_const]
  have hprod :
      (∫ x, ∏ i, G i x ∂μ) = ∏ i, ∫ x, G i x ∂μ := by
    have he : iIndepFun G μ := by
      rw [show G = fun i x => 1 + (t-1) * X i x from funext hG]
      simpa only [Function.comp_def] using
        hXi.comp (fun _ y => 1 + (t-1)*y) (fun _ => by fun_prop)
    exact he.integral_fun_prod_eq_prod_integral (fun i => (hGm i).aestronglyMeasurable)
  dsimp only
  constructor
  · simp_rw [hpow]
    rw [hprod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hfac0 i) (fun i _ => hfacle i)
  · let J (i j : ι) (x : Ω) := if j = i then t * X j x else G j x
    have hJ (i j : ι) : Measurable (J i j) := by
      by_cases h : j = i
      · simpa only [J, ite_eq_left h] using (hX j).const_mul t
      · simpa [J,h] using hGm j
    have hJint (i : ι) : Integrable (fun x => ∏ j, J i j x) μ := by
      refine integrable_finprod_of_bound (B := t) (fun j _ => hJ i j) ?_
      intro j _ x
      have ht' : 0 ≤ t := by linarith
      by_cases h : j = i
      · rw [show J i j x = t * X j x from ite_eq_left h]
        by_cases hx : x ∈ S j <;> simp [X,hx,abs_of_nonneg ht',ht']
      · rw [show J i j x = G j x from ite_eq_right h]
        by_cases hx : x ∈ S j <;> simp [G,hx,abs_of_nonneg ht',ht]
    have hterm (x : Ω) : (((Finset.univ.filter fun i => x ∈ S i).card : ℕ) : ℝ) *
        t ^ (Finset.univ.filter fun i => x ∈ S i).card = ∑ i, ∏ j, J i j x := by
      rw [hpow, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => J i j x) (Finset.mem_univ i)]
      rw [show (∏ j ∈ Finset.univ.erase i, J i j x) =
          ∏ j ∈ Finset.univ.erase i, G j x from Finset.prod_congr rfl fun j hj => by
            simp [J, (Finset.mem_erase.mp hj).1]]
      by_cases hx : x ∈ S i <;> simp [J,X,G,hx]
    simp_rw [hterm]
    rw [integral_finsetSum _ (fun i _ => hJint i)]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have he : iIndepFun (J i) μ := by
      let f (j : ι) (y : ℝ) := if j = i then t*y else 1+(t-1)*y
      have hf (j : ι) : Measurable (f j) := by
        by_cases h : j = i <;> simp only [f,h,ite_true,ite_false] <;> fun_prop
      have hj : J i = fun j x => f j (X j x) := by
        funext j x
        simp only [J,f]
        rw [congrFun (hG j) x]
      rw [hj]
      exact hXi.comp f hf
    rw [he.integral_fun_prod_eq_prod_integral (fun j => (hJ i j).aestronglyMeasurable),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hhead : (∫ x, J i i x ∂μ) = a i := by
      simp only [J,ite_eq_left rfl,a,integral_const_mul]
      rw [show (∫ x, X i x ∂μ) = μ.real (S i) from integral_indicator_one (hm i)]
    rw [hhead]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    refine le_trans (b := Real.exp (∑ j ∈ Finset.univ.erase i, a j)) ?_
      (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun j _ _ => ha j)))
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro j hj
      simp [J,(Finset.mem_erase.mp hj).1,hfac0]
    · intro j hj
      simpa only [J,(Finset.mem_erase.mp hj).1,ite_false] using hfacle j


private theorem normalized_hit {H : ℕ} {C : ℝ} {b d : ℕ} {p : PoolPrime H C}
    (hb : ¬ p.val.val ∣ b) (x : ProfiniteInt) (h : ℤ) :
    p ∈ hitPrimes H C b d ((b : ProfiniteInt) * x) h ↔
      ProfiniteInt.residue p.val.val x = -((h * (d : ℤ) : ℤ) : ZMod p.val.val) := by
  rw [CodingHits.memHitPrimes H C b d ((b : ProfiniteInt) * x) h p, and_iff_right hb]
  change ProfiniteInt.residue p.val.val
    ((b : ProfiniteInt) * x + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt)) = 0 ↔ _
  rw [map_add, map_mul, map_natCast,
    show ProfiniteInt.residue p.val.val ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt) =
      ((h * (b : ℤ) * (d : ℤ) : ℤ) : ZMod p.val.val) from
      map_intCast (ProfiniteInt.residue p.val.val) _]
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [show (b : ZMod p.val.val) * ProfiniteInt.residue p.val.val x + ↑h * ↑b * ↑d =
    (b : ZMod p.val.val) * (ProfiniteInt.residue p.val.val x + ↑h * ↑d) by ring,
    mul_eq_zero, or_iff_right (prime_cast_ne_zero p.val hb), add_eq_zero_iff_eq_neg]

theorem residueMoments : residueMomentsStatement := by
  classical
  intro F
  obtain ⟨K, hK, hcount⟩ := candidateCount F
  let B := K * (F.card : ℝ)
  refine ⟨2 * B + 1, by dsimp [B]; positivity, ?_⟩
  intro C D hD hCD
  have hr : 0 < C - D - 1 := by linarith
  have hlim : Tendsto (fun H : ℕ => B * logHeight H ^ (1 - C + D)) atTop (𝓝 0) := by
    rw [show 1 - C + D = -(C-D-1) by ring]
    simpa using (tendsto_const_nhds (x := B)).mul ((tendsto_rpow_neg_atTop hr).comp logHeight_atTop)
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1, hcount C D hD hCD,
    hlim.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with H hL hcnt hsmall
  intro b d e hb hd he hne
  dsimp only
  let E := candidatePrimes H C b d e F
  let m (p : E) := p.val.val.val
  let θ := markProbability H D
  have hθ := markProbability_bounds hL (show 0 ≤ D by linarith)
  have ht : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ.1).2 hθ.2
  have (p : E) : NeZero (m p) := ⟨p.val.val.property.ne_zero⟩
  have (p : E) : Fact ((m p).Prime) := ⟨p.val.val.property⟩
  have : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  let R (p : E) (n : ℕ) (h : ℤ) : ZMod (m p) := -((h * (n : ℤ) : ℤ) : ZMod (m p))
  let U (p : E) (n : ℕ) : Set (ZMod (m p)) := ⋃ h ∈ F.erase 0, {R p n h}
  let S (p : E) := ProfiniteInt.residue (m p) ⁻¹' (U p d ∩ U p e)
  have hm : Pairwise (fun (p q : E) => (m p).Coprime (m q)) := by
    intro p q hp
    exact (Nat.coprime_primes p.val.val.property q.val.val.property).2
      (fun h => hp (Subtype.ext (Subtype.ext (Subtype.ext h))))
  have hU (p : E) : MeasurableSet (U p d ∩ U p e) := (isOpen_discrete _).measurableSet
  have hS (p : E) : MeasurableSet (S p) :=
    (ProfiniteInt.continuous_residue (m p)).measurable (hU p)
  have hi : iIndepSet S ProfiniteInt.haar := by
    apply (iIndepSet_iff_meas_biInter hS).2
    intro s
    exact (ApResidueLaws.coprimeResidues m hm).1.measure_inter_preimage_eq_mul s
      (sets := fun p => U p d ∩ U p e) (fun p _ => hU p)
  have hmem (p : E) (x : ProfiniteInt) :
      x ∈ S p ↔ p.val ∈ sharedPrimes H C b d e F ((b : ProfiniteInt) * x) := by
    have hpb : ¬ p.val.val.val ∣ b := by
      have hpc : p.val ∈ candidatePrimes H C b d e F := p.property
      simpa [eligiblePrimes] using (Finset.mem_filter.mp hpc).1
    simp only [S, Set.mem_preimage, Set.mem_inter_iff, U, Set.mem_iUnion,
      Set.mem_singleton_iff, CodingOverlapSpec.sharedPrimes, Finset.mem_inter,
      Finset.mem_biUnion, normalized_hit hpb, R, m, exists_prop]
  have hcard (x : ProfiniteInt) :
      (Finset.univ.filter fun p : E => x ∈ S p).card =
        (sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp
      exact (hmem p x).mp (Finset.mem_filter.mp hp).2
    · intro p _ q _ heq
      exact Subtype.ext heq
    · intro p hp
      let q : E := ⟨p, sharedSubset H C b d e F _ hp⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem q x).mpr hp⟩, rfl⟩
  have hmass (p : E) : ProfiniteInt.haar.real (S p) ≤ (F.card : ℝ) / m p := by
    have hsub : S p ⊆ ⋃ h ∈ F.erase 0, {x | ProfiniteInt.residue (m p) x = R p d h} := by
      intro x hx
      exact (by simpa [S,U] using (show ProfiniteInt.residue (m p) x ∈ U p d from hx.1))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp_rw [measureReal_def, ProfiniteInt.haar_residue_mass, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    gcongr
    exact Finset.erase_subset _ _
  have hlocal (p : E) : θ⁻¹ * ProfiniteInt.haar.real (S p) ≤
      (F.card : ℝ) * logHeight H ^ (-C + D) := by
    have hlo : logHeight H ^ C ≤ (m p : ℝ) := (pool_bounds p.val.property).1.le
    have hpos : 0 < logHeight H := by linarith
    calc
      _ ≤ θ⁻¹ * ((F.card : ℝ) / m p) := mul_le_mul_of_nonneg_left (hmass p) (by linarith)
      _ ≤ θ⁻¹ * ((F.card : ℝ) / logHeight H ^ C) := by gcongr
      _ = _ := by
        dsimp [θ,markProbability]
        rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, ← Real.rpow_neg hpos.le, neg_neg, Real.rpow_add hpos]
        ring
  let A := ∑ p : E, θ⁻¹ * ProfiniteInt.haar.real (S p)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by linarith) measureReal_nonneg
  have hAB : A ≤ B * logHeight H ^ (1 - C + D) := by
    calc
      _ ≤ ∑ _ : E, (F.card : ℝ) * logHeight H ^ (-C + D) :=
        Finset.sum_le_sum fun p _ => hlocal p
      _ ≤ (K * logHeight H) * ((F.card : ℝ) * logHeight H ^ (-C + D)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        gcongr
        exact hcnt b d e hb hd he hne
      _ = _ := by
        rw [show 1 - C + D = 1 + (-C+D) by ring,
          Real.rpow_add (show 0 < logHeight H by linarith) (1 : ℝ) (-C+D), Real.rpow_one]
        dsimp [B]
        ring
  have hexp : Real.exp A ≤ 1 + 2 * A := by
    have ha : A < 1 / 2 := hAB.trans_lt hsmall
    refine (Real.exp_bound_div_one_sub_of_interval hA (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg hA (show 0 ≤ 1-2*A by linarith)]
  have hmom := bernoulli_moments S hS hi θ⁻¹ ht
  dsimp only at hmom
  simp_rw [hcard] at hmom
  have hscale : 0 ≤ logHeight H ^ (1 - C + D) := by positivity
  constructor
  · exact hmom.1.trans (hexp.trans (by nlinarith only [hAB,hscale]))
  · refine hmom.2.trans ?_
    have hle : Real.exp A ≤ 2 := by linarith [hAB.trans_lt hsmall]
    calc
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left hle hA
      _ ≤ _ := by nlinarith only [hAB,hscale]


private def normalizedMark {H : ℕ} {C : ℝ} (D : ℝ) (p : PoolPrime H C)
    (w : Marks H C) : ℝ := (if 0 < w p then 1 else 0) / markProbability H D

private theorem normalizedMark_facts {H : ℕ} {C D : ℝ}
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1) :
    iIndepFun (normalizedMark (H := H) (C := C) D) (marksLaw H C D) ∧
      (∀ p : PoolPrime H C, Measurable (normalizedMark D p)) ∧
      (∀ p : PoolPrime H C, (∫ w, normalizedMark D p w ∂marksLaw H C D) = 1) := by
  let θ := markProbability H D
  have : IsProbabilityMeasure (singleMarkLaw H D) :=
    CodingDraws.singleMarkLawProbability H D ⟨hθ.le,hθ₁⟩
  let f (x : ℝ) := (if 0 < x then 1 else 0) / θ
  have hf : Measurable f := (measurable_const.ite measurableSet_Ioi measurable_const).div_const _
  have heval (p : PoolPrime H C) : MeasurePreserving (fun w : Marks H C => w p)
      (marksLaw H C D) (singleMarkLaw H D) := measurePreserving_eval _ p
  have hmass : singleMarkLaw H D (Set.Ioi 0) = ENNReal.ofReal θ := by
    rw [singleMarkLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi]
    simp [θ, uniformUnit,
      Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_right.mpr
        (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ h => h.1),
      Real.volume_Ioo]
  refine ⟨iIndepFun_pi (fun _ => hf.aemeasurable), fun p => hf.comp (heval p).measurable, ?_⟩
  intro p
  change (∫ w, f (w p) ∂marksLaw H C D) = 1
  rw [← integral_map (heval p).measurable.aemeasurable, (heval p).map_eq]
  swap
  · exact hf.aestronglyMeasurable
  have hf' : f = (Set.Ioi (0 : ℝ)).indicator (fun _ => θ⁻¹) := by
    funext x
    by_cases hx : 0 < x <;> simp [f, Set.indicator, hx, one_div]
  rw [hf', integral_indicator_const _ measurableSet_Ioi, measureReal_def, hmass,
    ENNReal.toReal_ofReal hθ.le, smul_eq_mul]
  exact mul_inv_cancel₀ hθ.ne'

open scoped Classical in
private def choices {ι : Type*} (S : Finset ι) : Finset (Option ι) :=
  if S = ∅ then {none} else S.map ⟨some, Option.some_injective _⟩

private def chosenValue {ι Ω : Type*} (X : ι → Ω → ℝ) (c : Option ι) (ω : Ω) :=
  c.elim 1 (fun p => X p ω)

private theorem choices_nonempty {ι : Type*} (S : Finset ι) : (choices S).Nonempty := by
  classical
  by_cases h : S = ∅
  · simp [choices,h]
  · simp [choices,h,Finset.nonempty_iff_ne_empty.mpr h]

private theorem some_choice {ι : Type*} {p : ι} {S : Finset ι}
    (h : some p ∈ choices S) : p ∈ S := by
  classical
  by_cases he : S = ∅
  · simp [choices,he] at h
  · simpa [choices,he] using h

private theorem product_of_choices {ι α Ω : Type*} [DecidableEq ι] {s : Finset α} {P : α → Finset ι}
    (hP : (s : Set α).Pairwise fun a b => Disjoint (P a) (P b))
    (c : α → Option ι) (hc : ∀ i ∈ s, c i ∈ choices (P i)) (X : ι → Ω → ℝ) :
    let T := (s.image c).filter (fun p => p.isSome = true)
    (∀ p, some p ∈ T → p ∈ s.biUnion P) ∧
    ∀ ω, (∏ i ∈ s, chosenValue X (c i) ω) = ∏ p ∈ T, chosenValue X p ω := by
  classical
  dsimp only
  constructor
  · intro p hp
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_biUnion.mpr ⟨i, hi, some_choice (he ▸ hc i hi)⟩
  · intro ω
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => (c i).isSome = true)]
    have hun : (∏ i ∈ s.filter (fun i => ¬ (c i).isSome = true), chosenValue X (c i) ω) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      cases he : c i <;> simp [he,chosenValue] at hn ⊢
    rw [hun,mul_one]
    have himage : (s.filter fun i => (c i).isSome = true).image c =
        (s.image c).filter (fun p => p.isSome = true) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨hi, hs⟩, rfl⟩
        exact ⟨⟨i,hi,rfl⟩,hs⟩
      · rintro ⟨⟨i,hi,rfl⟩,hs⟩
        exact ⟨i,⟨hi,hs⟩,rfl⟩
    rw [← himage, Finset.prod_image]
    rintro a ha b hb hab
    obtain ⟨ha, hsa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
    cases hca : c a with
    | none => simp [hca] at hsa
    | some p =>
      by_contra hne
      have hcb : c b = some p := hab.symm.trans hca
      exact Finset.disjoint_left.mp (hP ha hb hne)
        (some_choice (hca ▸ hc a ha)) (some_choice (hcb ▸ hc b hb))

private theorem selected_marks_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 1)
    (t : ℝ) (hsq : ∀ i ω, X i ω * X i ω = t * X i ω)
    (A B : Finset (Option ι)) :
    (∫ ω, (∏ i ∈ A, chosenValue X i ω) * (∏ i ∈ B, chosenValue X i ω) ∂μ) =
      t ^ ((A ∩ B).filter (fun p => p.isSome = true)).card := by
  classical
  let lift (S : Finset (Option ι)) := Finset.univ.filter fun i : ι => some i ∈ S
  have hprod (S : Finset (Option ι)) (ω : Ω) :
      (∏ i ∈ S, chosenValue X i ω) = ∏ i ∈ lift S, X i ω := by
    have hfilter : (lift S).map ⟨some, Option.some_injective _⟩ = S.filter (fun p => p.isSome = true) := by
      ext i
      cases i <;> simp [lift]
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i.isSome = true)]
    have hz : (∏ i ∈ S.filter (fun i => ¬ i.isSome = true), chosenValue X i ω) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      cases i <;> simp_all [chosenValue]
    rw [hz,mul_one, ← hfilter, Finset.prod_map]
    rfl
  have hcard : (lift A ∩ lift B).card = ((A ∩ B).filter (fun p => p.isSome = true)).card := by
    apply Finset.card_bij (fun i _ => some i)
    · intro i hi
      simpa [lift] using hi
    · intro i _ j _ he
      exact Option.some.inj he
    · intro i hi
      cases i with
      | none => simp at hi
      | some i => exact ⟨i, by simpa [lift] using hi, rfl⟩
  let U := lift A ∪ lift B
  let I := lift A ∩ lift B
  have hI : I ⊆ U := fun p hp => Finset.mem_union_left _ (Finset.mem_inter.mp hp).1
  have hpoint (ω : Ω) : (∏ i ∈ A, chosenValue X i ω) * (∏ i ∈ B, chosenValue X i ω) =
      t ^ I.card * ∏ i ∈ U, X i ω := by
    rw [hprod, hprod, ← Finset.prod_union_inter]
    rw [← Finset.prod_sdiff hI]
    change (∏ i ∈ U \ I, X i ω) * (∏ i ∈ I, X i ω) * (∏ i ∈ I, X i ω) =
      t ^ I.card * ((∏ i ∈ U \ I, X i ω) * (∏ i ∈ I, X i ω))
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [hsq]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hu : (∫ ω, ∏ i ∈ U, X i ω ∂μ) = 1 := by
    simp_rw [← Finset.prod_attach U, Finset.attach_eq_univ]
    have h := (hX.restrict U).integral_fun_prod_eq_prod_integral
      (fun i => (hm i.val).aestronglyMeasurable)
    simpa [hmean, Finset.restrict] using h
  rw [hu, mul_one, hcard]


private theorem average_expansion {H : ℕ} {C D : ℝ} (w : Marks H C)
    (S : Finset (PoolPrime H C)) :
    markAverage D w S =
      (∑ p ∈ choices S, chosenValue (normalizedMark D) p w) / (choices S).card := by
  classical
  by_cases h : S = ∅
  · simp [choices,h,markAverage,chosenValue]
  · simp [choices,h,markAverage,chosenValue,normalizedMark]

open scoped Classical in
/-- Expanding each average as a uniform choice reduces the mixed moment to the
number of choices common to the two rows. Empty hit sets contribute one. -/
private theorem two_row_marks {H : ℕ} {C D : ℝ}
    (hθ : 0 < markProbability H D) (hθ₁ : markProbability H D ≤ 1)
    (s u : Finset ℤ) (P Q : ℤ → Finset (PoolPrime H C)) (E : Finset (PoolPrime H C))
    (hs : (s : Set ℤ).Pairwise fun a b => Disjoint (P a) (P b))
    (hu : (u : Set ℤ).Pairwise fun a b => Disjoint (Q a) (Q b))
    (hE : s.biUnion P ∩ u.biUnion Q ⊆ E) :
    let mean := ∫ w, (∏ i ∈ s, markAverage D w (P i)) *
      (∏ i ∈ u, markAverage D w (Q i)) ∂marksLaw H C D
    1 ≤ mean ∧ mean ≤ (markProbability H D)⁻¹ ^ E.card := by
  classical
  let X := normalizedMark (H := H) (C := C) D
  let t := (markProbability H D)⁻¹
  have ht : 1 ≤ t := (one_le_inv₀ hθ).mpr hθ₁
  obtain ⟨hi, hm, hmean⟩ := normalizedMark_facts (C := C) hθ hθ₁
  have : IsProbabilityMeasure (marksLaw H C D) := hi.isProbabilityMeasure
  let L := Fintype.piFinset (fun i : s => choices (P i))
  let R := Fintype.piFinset (fun i : u => choices (Q i))
  let A (a : s → Option (PoolPrime H C)) (w : Marks H C) :=
    ∏ i : s, chosenValue X (a i) w
  let B (a : u → Option (PoolPrime H C)) (w : Marks H C) :=
    ∏ i : u, chosenValue X (a i) w
  have hL : 0 < (L.card : ℝ) := by
    dsimp [L]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (choices_nonempty (P i)).card_pos
  have hR : 0 < (R.card : ℝ) := by
    dsimp [R]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (choices_nonempty (Q i)).card_pos
  have hexpand (w : Marks H C) (v : Finset ℤ) (Z : ℤ → Finset (PoolPrime H C)) :
      (∏ i ∈ v, markAverage D w (Z i)) =
        (∑ a ∈ Fintype.piFinset (fun i : v => choices (Z i)),
          ∏ i : v, chosenValue X (a i) w) /
        (Fintype.piFinset (fun i : v => choices (Z i))).card := by
    rw [← Finset.prod_attach v]
    simp_rw [average_expansion]
    rw [Finset.prod_div_distrib, Finset.attach_eq_univ, Finset.prod_univ_sum,
      Fintype.card_piFinset, Nat.cast_prod]
  have hnorm (p : Option (PoolPrime H C)) (w : Marks H C) : ‖chosenValue X p w‖ ≤ t := by
    have ht0 : 0 ≤ t := by linarith
    cases p with
    | none => simpa [chosenValue] using ht
    | some p => by_cases h : 0 < w p <;> simp [X,t,chosenValue,normalizedMark,h,one_div,
        abs_of_pos hθ,inv_nonneg.mpr hθ.le]
  have hmeas (p : Option (PoolPrime H C)) : Measurable (chosenValue X p) := by
    cases p
    · exact measurable_const
    · exact hm _
  have hint (a : (s → Option (PoolPrime H C)) × (u → Option (PoolPrime H C))) :
      Integrable (fun w => A a.1 w * B a.2 w) (marksLaw H C D) := by
    have h := integrable_finprod_of_bound (μ := marksLaw H C D) (s := Finset.univ)
      (f := fun i => chosenValue X (Sum.elim a.1 a.2 i))
      (fun i _ => hmeas (Sum.elim a.1 a.2 i)) (fun i _ => hnorm (Sum.elim a.1 a.2 i))
    simpa [Fintype.prod_sum_type, A, B] using h
  have hsel (a : ↥(L ×ˢ R)) :
      1 ≤ (∫ w, A a.val.1 w * B a.val.2 w ∂marksLaw H C D) ∧
      (∫ w, A a.val.1 w * B a.val.2 w ∂marksLaw H C D) ≤ t ^ E.card := by
    let l (i : ℤ) := if h : i ∈ s then a.val.1 ⟨i,h⟩ else none
    let r (i : ℤ) := if h : i ∈ u then a.val.2 ⟨i,h⟩ else none
    have hl (i : ℤ) (h : i ∈ s) : l i = a.val.1 ⟨i,h⟩ := dite_eq_left h
    have hr (i : ℤ) (h : i ∈ u) : r i = a.val.2 ⟨i,h⟩ := dite_eq_left h
    have hac := Finset.mem_product.mp a.property
    obtain ⟨hlsub, hlprod⟩ := product_of_choices hs l
      (fun i h => by rw [hl i h]; exact Fintype.mem_piFinset.mp hac.1 ⟨i,h⟩) X
    obtain ⟨hrsub, hrprod⟩ := product_of_choices hu r
      (fun i h => by rw [hr i h]; exact Fintype.mem_piFinset.mp hac.2 ⟨i,h⟩) X
    let U := (s.image l).filter (fun p => p.isSome = true)
    let V := (u.image r).filter (fun p => p.isSome = true)
    have hl' (w : Marks H C) : A a.val.1 w = ∏ p ∈ U, chosenValue X p w := by
      dsimp [U]
      rw [← hlprod w, ← Finset.prod_attach s]
      exact Finset.prod_congr rfl fun i _ => by rw [hl i i.property]
    have hr' (w : Marks H C) : B a.val.2 w = ∏ p ∈ V, chosenValue X p w := by
      dsimp [V]
      rw [← hrprod w, ← Finset.prod_attach u]
      exact Finset.prod_congr rfl fun i _ => by rw [hr i i.property]
    have hsq (i : PoolPrime H C) (w : Marks H C) : X i w * X i w = t * X i w := by
      by_cases h : 0 < w i <;> simp [X,t,normalizedMark,h,one_div]
    simp_rw [hl', hr', selected_marks_moment X hi hm hmean t hsq]
    refine ⟨one_le_pow₀ ht, pow_le_pow_right₀ ht ?_⟩
    rw [← Finset.card_map (f := (⟨some, Option.some_injective _⟩ :
      PoolPrime H C ↪ Option (PoolPrime H C))) (s := E)]
    apply Finset.card_le_card
    intro p hp
    have ⟨hpUV,hpSome⟩ := Finset.mem_filter.mp hp
    cases p with
    | none => simp at hpSome
    | some p =>
      obtain ⟨hpU,hpV⟩ := Finset.mem_inter.mp hpUV
      exact Finset.mem_map.mpr ⟨p,hE (Finset.mem_inter.mpr ⟨hlsub p hpU,hrsub p hpV⟩),rfl⟩
  let Y (a : (s → Option (PoolPrime H C)) × (u → Option (PoolPrime H C))) (w : Marks H C) :=
    A a.1 w * B a.2 w
  have hcalc (w : Marks H C) :
      (∏ i ∈ s, markAverage D w (P i)) * (∏ i ∈ u, markAverage D w (Q i)) =
        (∑ a ∈ L ×ˢ R, Y a w) / ((L.card : ℝ) * R.card) := by
    rw [hexpand w s P, hexpand w u Q, div_mul_div_comm]
    congr 1
    simp only [L,R,Y,A,B,Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  dsimp only
  simp_rw [hcalc, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum _ (fun a _ => hint a)]
  rw [← div_eq_mul_inv]
  have hden : 0 < (L.card : ℝ) * R.card := mul_pos hL hR
  constructor
  · rw [le_div_iff₀ hden, one_mul, ← Nat.cast_mul, ← Finset.card_product]
    simpa using Finset.sum_le_sum
      (s := L ×ˢ R) (f := fun _ => (1 : ℝ)) (fun a ha => (hsel ⟨a,ha⟩).1)
  · rw [div_le_iff₀ hden, ← Nat.cast_mul, ← Finset.card_product, mul_comm]
    simpa [t,Y] using Finset.sum_le_sum (s := L ×ˢ R) (f := fun a => ∫ w, Y a w ∂marksLaw H C D)
      (g := fun _ => t ^ E.card)
      (fun a ha => (hsel ⟨a,ha⟩).2)

theorem unbiasedWeights : unbiasedWeightsStatement := by
  classical
  intro F _ C D hD hCD
  filter_upwards [disjointHits F C D hD hCD, logHeight_atTop.eventually_gt_atTop 1]
    with H hdis hL
  intro b d hb hd z
  have hθ := markProbability_bounds hL (show 0 ≤ D by linarith)
  have result (s : Finset ℤ) (hs : (s : Set ℤ).Pairwise fun h k =>
      Disjoint (hitPrimes H C b d z h) (hitPrimes H C b d z k)) :
      (∫ w, rowWeight H C D b d z s w ∂marksLaw H C D) = 1 := by
    have h := two_row_marks hθ.1 hθ.2 s ∅ (hitPrimes H C b d z) (fun _ => ∅) ∅
      hs (by simp [Set.Pairwise]) (by simp)
    simpa [rowWeight,hitWeight] using le_antisymm h.2 h.1
  refine ⟨?_, result F (hdis b d hb hd z)⟩
  simpa [rowWeight, CodingHits.hitWeightZero H C D b d z] using
    result {0} (by simp [Set.Pairwise])

theorem markOverlap : markOverlapStatement := by
  classical
  intro F hF C D hD hCD
  filter_upwards [disjointHits F C D hD hCD, logHeight_atTop.eventually_gt_atTop 1]
    with H hdis hL
  intro b d e hb hd he _ z
  have hθ := markProbability_bounds hL (show 0 ≤ D by linarith)
  have hE : F.biUnion (hitPrimes H C b d z) ∩ (F.erase 0).biUnion (hitPrimes H C b e z) ⊆
      sharedPrimes H C b d e F z := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
    obtain ⟨h,hh,hhit⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨k,hk,khit⟩ := Finset.mem_biUnion.mp hp₂
    have hn : h ≠ 0 := by
      rintro rfl
      rw [CodingHits.hitPrimesZero H C b d z, ← CodingHits.hitPrimesZero H C b e z] at hhit
      exact Finset.disjoint_left.mp (hdis b e hb he z hF (Finset.mem_of_mem_erase hk)
        (Ne.symm (Finset.ne_of_mem_erase hk))) hhit khit
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨h,Finset.mem_erase.mpr ⟨hn,hh⟩,hhit⟩,hp₂⟩
  have h := (two_row_marks hθ.1 hθ.2 F (F.erase 0)
    (hitPrimes H C b d z) (hitPrimes H C b e z) (sharedPrimes H C b d e F z)
    (hdis b d hb hd z) (by
      intro a ha c hc hne
      exact hdis b e hb he z (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hc) hne) hE).2
  change (∫ w, rowWeight H C D b d z F w * offOriginWeight H C D b e z F w
    ∂marksLaw H C D) ≤ _ at h
  simpa only [CodingHits.rowWeightSplit H C D b d z F _ hF] using h

end
end OrdinaryV89.CodingOverlap
