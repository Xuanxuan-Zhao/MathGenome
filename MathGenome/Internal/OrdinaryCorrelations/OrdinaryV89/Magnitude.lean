import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Magnitude
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.PSeries
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Topology
open Filter Finset

namespace OrdinaryV89.Magnitude

open MagnitudeSpec

noncomputable section

theorem divergent : divergentStatement := AffineRadialLoss.absoluteMean

private theorem le_cappedExponent {p K k n : ℕ} (hp : p.Prime) (hk : k ≤ K) :
    k ≤ cappedExponent p K n ↔ p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn, cappedExponent, hk]
  · simp [cappedExponent, hn, hk, hp.pow_dvd_iff_le_factorization hn]

private theorem periodic_truncation (b : ArithmeticSequence) (hb : OneBounded b) (P K : ℕ) :
    RealPeriodicUnitInterval (truncatedMagnitude b P K) := by
  have hprime : ∀ p ∈ smallPrimes P, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  refine ⟨fun n => ⟨prod_nonneg (fun _ _ => norm_nonneg _), ?_⟩, ?_⟩
  · exact prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun p hp => hb _ (pow_pos (hprime p hp).pos _))
  · let q := ∏ p ∈ smallPrimes P, p ^ K
    refine ⟨q, prod_pos (fun p hp => pow_pos (hprime p hp).pos _), fun n => ?_⟩
    apply prod_congr rfl
    intro p hp
    have hd : p ^ K ∣ q := dvd_prod_of_mem _ hp
    have hmod : n + q ≡ n [MOD p ^ K] := by
      simpa only [add_zero] using (Nat.ModEq.refl n).add hd.modEq_zero_nat
    have hle (m : ℕ) : cappedExponent p K m ≤ K := by
      unfold cappedExponent
      split <;> omega
    have he : cappedExponent p K (n + q) = cappedExponent p K n := by
      apply le_antisymm
      · rw [le_cappedExponent (hprime p hp) (hle (n + q)), ←
          hmod.dvd_iff (pow_dvd_pow p (hle (n + q))), ← le_cappedExponent (hprime p hp) (hle (n + q))]
      · rw [le_cappedExponent (hprime p hp) (hle n),
          hmod.dvd_iff (pow_dvd_pow p (hle n)), ← le_cappedExponent (hprime p hp) (hle n)]
    rw [he]

private theorem abs_prod_sub_le_sum {S : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ p ∈ S, f p ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ p ∈ S, g p ∈ Set.Icc (0 : ℝ) 1) :
    |(∏ p ∈ S, f p) - ∏ p ∈ S, g p| ≤ ∑ p ∈ S, |f p - g p| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, sum_insert hp]
    have hf' : ∀ i ∈ S, f i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hg i (mem_insert_of_mem hi)
    have hfprod : (∏ i ∈ S, f i) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨prod_nonneg fun i hi => (hf' i hi).1,
        prod_le_one₀ (fun i hi => (hf' i hi).1) (fun i hi => (hf' i hi).2)⟩
    have hgp := hg p (mem_insert_self _ _)
    have he : f p * (∏ i ∈ S, f i) - g p * (∏ i ∈ S, g i) =
        (f p - g p) * (∏ i ∈ S, f i) + g p * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) := by ring
    rw [he]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hfprod.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hfprod.2
    · rw [abs_mul, abs_of_nonneg hgp.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hgp.2).trans (ih hf' hg')

private theorem norm_eq_prod (b : ArithmeticSequence) (hm : Multiplicative b)
    {n M : ℕ} (hn : 0 < n) (hM : n ≤ M) :
    ‖b n‖ = ∏ p ∈ smallPrimes M, ‖b (p ^ n.factorization p)‖ := by
  have hm' (x y : ℕ) (hxy : x.Coprime y) : ‖b (x * y)‖ = ‖b x‖ * ‖b y‖ := by
    by_cases hx : x = 0
    · subst x
      have : y = 1 := by simpa using hxy
      simp [this, hm.1]
    by_cases hy : y = 0
    · subst y
      have : x = 1 := by simpa using hxy
      simp [this, hm.1]
    rw [hm.2 x y (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hxy, norm_mul]
  rw [Nat.multiplicative_factorization (fun n => ‖b n‖) hm' (by simp [hm.1]) hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_subset
  · intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hn hp'.2.1; omega), hp'.1⟩
  · intro p _ hp
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    simp [hz, hm.1]

private def localError (b : ArithmeticSequence) (P K p n : ℕ) : ℝ :=
  if p ≤ P then
    if p ^ K ∣ n then 1 else 0
  else
    (if p ∣ n then 1 - ‖b p‖ else 0) + (if p ^ 2 ∣ n then 1 else 0)

private theorem pointwise_error (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) {n M : ℕ} (hn : 0 < n) (hnM : n ≤ M)
    (P K : ℕ) (hPM : P ≤ M) :
    |‖b n‖ - truncatedMagnitude b P K n| ≤ ∑ p ∈ smallPrimes M, localError b P K p n := by
  let f (p : ℕ) := ‖b (p ^ n.factorization p)‖
  let g (p : ℕ) := if p ≤ P then ‖b (p ^ cappedExponent p K n)‖ else 1
  have hp' (p) (hp : p ∈ smallPrimes M) := (mem_filter.mp hp).2
  have hg : truncatedMagnitude b P K n = ∏ p ∈ smallPrimes M, g p := by
    unfold truncatedMagnitude
    calc
      _ = ∏ p ∈ smallPrimes P, g p :=
        prod_congr rfl fun p hp => by
          have := mem_range.mp (mem_filter.mp hp).1
          simp [g, show p ≤ P by omega]
      _ = _ := prod_subset (fun p hp => by
        have h := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h.1; omega), h.2⟩)
        (fun p hp hnP => by
          have h : ¬ p ≤ P := fun h => hnP (mem_filter.mpr ⟨mem_range.mpr (by omega), hp' p hp⟩)
          simp [g, h])
  rw [norm_eq_prod b hm hn hnM, hg]
  refine (abs_prod_sub_le_sum (f := f) (g := g)
    (fun p hp => ⟨norm_nonneg _, hb _ (pow_pos (hp' p hp).pos _)⟩)
    (fun p hp => by
      unfold g
      split
      · exact ⟨norm_nonneg _, hb _ (pow_pos (hp' p hp).pos _)⟩
      · simp)).trans (sum_le_sum fun p hp => ?_)
  have hf0 : 0 ≤ f p := norm_nonneg _
  have hf1 : f p ≤ 1 := hb _ (pow_pos (hp' p hp).pos _)
  have hdiff {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
      |x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hP : p ≤ P
  · simp only [g, localError, ite_eq_left hP]
    by_cases hK : p ^ K ∣ n
    · rw [ite_eq_left hK]
      exact hdiff hf0 hf1 (norm_nonneg _) (hb _ (pow_pos (hp' p hp).pos _))
    · have hh := not_le.mp (mt ((hp' p hp).pow_dvd_iff_le_factorization hn.ne').mpr hK)
      simp [hK, cappedExponent, hn.ne', min_eq_left hh.le, f]
  · simp only [g, localError, ite_eq_right hP]
    by_cases h2 : p ^ 2 ∣ n
    · have h1 : p ∣ n := (pow_dvd_pow p (by decide : 1 ≤ 2)).trans h2 |> fun h => by
        simpa using h
      rw [ite_eq_left h2, ite_eq_left h1]
      exact (hdiff hf0 hf1 zero_le_one le_rfl).trans (by linarith [hb p (hp' p hp).pos])
    · have hh := not_le.mp (mt ((hp' p hp).pow_dvd_iff_le_factorization hn.ne').mpr h2)
      have h1 : p ∣ n ↔ 1 ≤ n.factorization p := by
        simpa using (hp' p hp).pow_dvd_iff_le_factorization (k := 1) hn.ne'
      by_cases hd : p ∣ n
      · have he : n.factorization p = 1 := by have := h1.mp hd; omega
        simp [f, he, hd, h2, abs_of_nonpos (sub_nonpos.mpr (hb p (hp' p hp).pos))]
      · have he : n.factorization p = 0 := by have := mt h1.mpr hd; omega
        simp [f, he, hd, h2, hm.1]


private theorem sum_multiples_le (N d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ LocalUniformity.initialSegment N, if d ∣ n then c else 0) ≤
      (N : ℝ) * (c / (d : ℝ)) := by
  rw [← sum_filter]
  have hcard : ((LocalUniformity.initialSegment N).filter (fun n => d ∣ n)).card = N / d := by
    have he : LocalUniformity.initialSegment N = Ioc 0 N := by
      ext n
      simp only [LocalUniformity.initialSegment, mem_Icc, mem_Ioc]
      omega
    rw [he, Nat.Ioc_filter_dvd_card_eq_div]
  rw [sum_const, hcard, nsmul_eq_mul]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self N d
  calc
    _ ≤ ((N : ℝ) / d) * c := mul_le_mul_of_nonneg_right hdiv hc
    _ = _ := by ring

private def inverseSquarePrime (p : ℕ) : ℝ :=
  if p.Prime then 1 / (p : ℝ) ^ 2 else 0

private theorem inverseSquarePrime_nonneg (p : ℕ) : 0 ≤ inverseSquarePrime p := by
  unfold inverseSquarePrime
  split <;> positivity

private theorem inverseSquarePrime_summable : Summable inverseSquarePrime :=
  Summable.of_nonneg_of_le inverseSquarePrime_nonneg
    (fun p => by unfold inverseSquarePrime; split; exact le_rfl; positivity)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem radialPrimeLoss_nonneg (b : ArithmeticSequence) (hb : OneBounded b) (p : ℕ) :
    0 ≤ radialPrimeLoss b p := by
  unfold radialPrimeLoss
  split
  · exact div_nonneg (sub_nonneg.mpr (hb p (by rename_i hp; exact hp.pos))) (Nat.cast_nonneg p)
  · exact le_rfl

private theorem summable_tail {u : ℕ → ℝ} (hu : Summable u) (hpos : ∀ p, 0 ≤ u p) (P : ℕ) :
    Summable (fun p => if P < p then u p else 0) :=
  Summable.of_nonneg_of_le (fun p => by split <;> simp_all)
    (fun p => by split <;> simp_all) hu

private theorem sum_localError_le (b : ArithmeticSequence) (hb : OneBounded b)
    (N P K p : ℕ) (hp : p.Prime) :
    (∑ n ∈ LocalUniformity.initialSegment N, localError b P K p n) ≤
    (N : ℝ) * ((if P < p then radialPrimeLoss b p else 0) +
      (if P < p then inverseSquarePrime p else 0) +
      (if p ≤ P then 1 / (p : ℝ) ^ K else 0)) := by
  by_cases h : p ≤ P
  · simpa [localError, h, not_lt_of_ge h, Nat.cast_pow] using
      sum_multiples_le N (p ^ K) (pow_pos hp.pos K) 1 zero_le_one
  · have h' := lt_of_not_ge h
    simp only [localError, ite_eq_right h, ite_eq_left h', add_zero, sum_add_distrib,
      mul_add, inverseSquarePrime, radialPrimeLoss, ite_eq_left hp]
    exact add_le_add (sum_multiples_le N p hp.pos _ (sub_nonneg.mpr (hb p hp.pos)))
      (by simpa only [Nat.cast_pow] using sum_multiples_le N (p ^ 2) (pow_pos hp.pos 2) 1 zero_le_one)

private theorem prefix_error_le (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (hs : Summable (radialPrimeLoss b)) (P K N : ℕ) (hN : 0 < N) :
    radialPrefixAverage (fun n => |‖b n‖ - truncatedMagnitude b P K n|) N ≤
      truncationBound b P K := by
  let M := max N P
  let S := smallPrimes M
  let u (p : ℕ) := if P < p then radialPrimeLoss b p else 0
  let v (p : ℕ) := if P < p then inverseSquarePrime p else 0
  let w (p : ℕ) := if p ≤ P then 1 / (p : ℝ) ^ K else 0
  have hu (p) : 0 ≤ u p := by unfold u; split <;> simp [radialPrimeLoss_nonneg b hb]
  have hv (p) : 0 ≤ v p := by unfold v; split <;> simp [inverseSquarePrime_nonneg]
  have hsv : Summable v := summable_tail inverseSquarePrime_summable inverseSquarePrime_nonneg P
  have hsu : Summable u := summable_tail hs (radialPrimeLoss_nonneg b hb) P
  have hsvEq : (∑' p, v p) = ∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0 := by
    apply tsum_congr
    intro p
    by_cases h : P < p <;> simp [v, h, inverseSquarePrime]
  have hwEq : ∑ p ∈ S, w p = ∑ p ∈ smallPrimes P, 1 / (p : ℝ) ^ K := by
    have hfilter : S.filter (fun p => p ≤ P) = smallPrimes P := by
      ext p
      simp only [S, smallPrimes, mem_filter, mem_range, M]
      constructor
      · rintro ⟨⟨_, hprime⟩, hp⟩
        exact ⟨by omega, hprime⟩
      · rintro ⟨hp, hprime⟩
        exact ⟨⟨lt_of_lt_of_le hp (Nat.succ_le_succ (le_max_right N P)), hprime⟩, by omega⟩
    simp only [w, ← sum_filter, hfilter]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [radialPrefixAverage, div_le_iff₀ hN']
  calc
    _ ≤ ∑ n ∈ LocalUniformity.initialSegment N, ∑ p ∈ S, localError b P K p n :=
      sum_le_sum fun n hn => pointwise_error b hb hm
        (by have := (mem_Icc.mp hn).1; omega) ((mem_Icc.mp hn).2.trans (le_max_left _ _))
        P K (le_max_right _ _)
    _ = ∑ p ∈ S, ∑ n ∈ LocalUniformity.initialSegment N, localError b P K p n := sum_comm
    _ ≤ ∑ p ∈ S, (N : ℝ) * (u p + v p + w p) :=
      sum_le_sum fun p hp => sum_localError_le b hb N P K p (mem_filter.mp hp).2
    _ = (N : ℝ) * ((∑ p ∈ S, u p) + (∑ p ∈ S, v p) + ∑ p ∈ S, w p) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ truncationBound b P K * N := by
      rw [mul_comm (truncationBound b P K), truncationBound, ← hsvEq, ← hwEq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add (hsu.sum_le_tsum S fun p _ => hu p)
          (hsv.sum_le_tsum S fun p _ => hv p)) _) hN'.le

theorem truncation : truncationStatement := by
  intro b hb hm hs P K
  refine ⟨periodic_truncation b hb P K, fun δ hδ => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (prefix_error_le b hb hm hs P K N hN).trans_lt (lt_add_of_pos_right _ hδ)


private theorem tail_tendsto_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun P : ℕ => ∑' p : ℕ, if P < p then u p else 0) atTop (𝓝 0) := by
  have hlim := tendsto_const_nhds.sub (hu.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))
    (f := fun _ : ℕ => ∑' p, u p)
  have he (P : ℕ) : (∑' p : ℕ, if P < p then u p else 0) =
      (∑' p, u p) - ∑ p ∈ range (P + 1), u p := by
    have h := hu.sum_add_tsum_subtype_compl (range (P + 1))
    have hc := _root_.tsum_subtype {p | p ∉ range (P + 1)} u
    have hc' : (∑' p : {p // p ∉ range (P + 1)}, u p) =
        ∑' p : ℕ, if P < p then u p else 0 := by
      change (∑' p : (↑{p : ℕ | p ∉ range (P + 1)} : Type), u p) =
        ∑' p : ℕ, if P < p then u p else 0
      simpa [Set.indicator, Nat.lt_succ_iff, not_le] using hc
    rw [← hc']
    exact eq_sub_of_add_eq' h
  simpa only [he, sub_self, Function.comp_apply] using hlim

private theorem choose_truncation (b : ArithmeticSequence) (hs : Summable (radialPrimeLoss b))
    (ε : ℝ) (hε : 0 < ε) : ∃ P K : ℕ, truncationBound b P K < ε := by
  have ht := (tail_tendsto_zero hs).add (tail_tendsto_zero inverseSquarePrime_summable)
  obtain ⟨P, hP⟩ := ((tendsto_order.mp ht).2 (ε / 2) (by linarith)).exists
  have hlim : Tendsto (fun K : ℕ => ∑ p ∈ smallPrimes P, 1 / (p : ℝ) ^ K) atTop (𝓝 0) := by
    rw [← sum_const_zero (s := smallPrimes P)]
    apply tendsto_finsetSum
    intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (show (0 : ℝ) ≤ p by positivity)) (inv_lt_one_of_one_lt₀ hp')
    simpa only [inv_pow, one_div] using hgeo
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hlim).2 (ε / 2) (by linarith)).exists
  refine ⟨P, K, ?_⟩
  have he : (∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) =
      ∑' p, if P < p then inverseSquarePrime p else 0 := by
    apply tsum_congr
    intro p
    by_cases h : P < p <;> simp [h, inverseSquarePrime]
  change (∑' p : ℕ, if P < p then radialPrimeLoss b p else 0) +
    (∑' p : ℕ, if P < p then inverseSquarePrime p else 0) < ε / 2 at hP
  unfold truncationBound
  rw [he]
  linarith

theorem approximation : approximationStatement := by
  intro b hb hm ε hε
  by_cases hs : Summable (radialPrimeLoss b)
  · obtain ⟨P, K, hPK⟩ := choose_truncation b hs ε hε
    refine ⟨truncatedMagnitude b P K, periodic_truncation b hb P K, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (prefix_error_le b hb hm hs P K N hN).trans_lt hPK
  · refine ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, 1, Nat.one_pos, fun _ => rfl⟩, ?_⟩
    simpa [abs_of_nonneg, norm_nonneg] using (tendsto_order.mp (divergent b hb hm hs)).2 ε hε

open private affine_sum_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss in
private theorem affine_error_sum_le (b : ArithmeticSequence) (r : ℕ → ℝ) (L : AffineForm) (N : ℕ) :
    (∑ n ∈ LocalUniformity.initialSegment N, affineError b r L n) ≤
    ∑ n ∈ LocalUniformity.initialSegment (L.a * N + L.c.natAbs), |‖b n‖ - r n| := by
  let u : ArithmeticSequence := fun n => Complex.ofReal |‖b n‖ - r n|
  have h := affine_sum_le u L N
  have he (n : ℕ) : ‖zeroExtend u (L.eval n)‖ = affineError b r L n := by
    unfold affineError
    split
    · rename_i hp
      rw [OrdinaryV89.zeroExtend_positive u _ hp, OrdinaryV89.zeroExtend_positive b _ hp]
      simp [u, Complex.norm_real, Real.norm_eq_abs]
    · rw [OrdinaryV89.zeroExtend_nonpositive u _ (by omega), norm_zero]
  simpa [he, u, Complex.norm_real, Real.norm_eq_abs] using h

theorem affineBound : affineBoundStatement := by
  intro b r B L hB δ hδ
  let a : ℝ := L.a
  have ha : 0 < a := by dsimp [a]; exact_mod_cast L.a_pos
  let η := δ / (2 * a)
  have hη : 0 < η := by positivity
  let cutoff (N : ℕ) := L.a * N + L.c.natAbs
  have hcut : Tendsto cutoff atTop atTop :=
    tendsto_atTop_mono (fun N => by
      have h := Nat.mul_le_mul_right N L.a_pos
      simpa [cutoff] using h.trans (Nat.le_add_right _ _)) tendsto_id
  have hrat : Tendsto (fun N : ℕ => (cutoff N : ℝ) / N) atTop (𝓝 a) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (L.c.natAbs : ℝ)).const_add a
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [cutoff, Nat.cast_add, Nat.cast_mul, add_div, a]
    field_simp
  have hclose : a * (B + η) < a * B + δ := by
    have he : a * η = δ / 2 := by dsimp [η]; field_simp
    rw [mul_add, he]
    linarith
  filter_upwards [hcut.eventually (hB η hη),
    (tendsto_order.mp (hrat.mul_const (B + η))).2 _ hclose,
    eventually_ge_atTop (1 : ℕ)] with N hN hlim hpos
  have hcutN : (cutoff N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.mul_pos L.a_pos (by omega : 0 < N))
      (Nat.le_add_right _ _)).ne'
  calc
    radialPrefixAverage (affineError b r L) N ≤
        (∑ m ∈ LocalUniformity.initialSegment (cutoff N), |‖b m‖ - r m|) / (N : ℝ) :=
      div_le_div_of_nonneg_right (affine_error_sum_le b r L N) (Nat.cast_nonneg _)
    _ = ((cutoff N : ℝ) / N) *
        radialPrefixAverage (fun n => |‖b n‖ - r n|) (cutoff N) := by
      unfold radialPrefixAverage
      field_simp
    _ ≤ ((cutoff N : ℝ) / N) * (B + η) :=
      mul_le_mul_of_nonneg_left hN.le (by positivity)
    _ < _ := hlim


theorem affineApproximation : affineApproximationStatement := by
  intro b hb hm L ε hε
  let a : ℝ := L.a
  have ha : 0 < a := by dsimp [a]; exact_mod_cast L.a_pos
  let B := ε / (2 * a)
  obtain ⟨r, ⟨hr, q, hq, hperiod⟩, hmean⟩ := approximation b hb hm B (by positivity)
  let s (n : ℕ) := r ((L.eval n % (q : ℤ)).toNat)
  have hq' : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  refine ⟨s, ⟨fun n => hr _, q, hq, fun n => ?_⟩, ?_⟩
  · have he : L.eval ((n + q : ℕ) : ℤ) = L.eval n + (L.a : ℤ) * q := by
      simp only [AffineForm.eval, Nat.cast_add]
      ring
    simp only [s, he, Int.add_mul_emod_self_right]
  have hmod (m : ℕ) : r (m % q) = r m := by
    have h := (hperiod.nat_mul (m / q)) (m % q)
    change r (m % q + (m / q) * q) = r (m % q) at h
    rw [mul_comm (m / q) q, Nat.mod_add_div] at h
    exact h.symm
  have hseq (n : ℕ) (hn : 0 < L.eval n) : s n = r (L.eval n).toNat := by
    unfold s
    rw [Int.toNat_emod hn.le hq', Int.toNat_natCast, hmod]
  have hbound : UpperMeanLE (fun n => |‖b n‖ - r n|) B :=
    fun δ hδ => hmean.mono fun N hN => hN.trans (lt_add_of_pos_right _ hδ)
  have hscale : a * B = ε / 2 := by dsimp [B]; field_simp
  have haff := affineBound b r B L hbound (ε / 4) (by linarith)
  change ∀ᶠ N : ℕ in atTop, radialPrefixAverage (affineError b r L) N < a * B + ε / 4 at haff
  rw [hscale] at haff
  have hinit := (tendsto_order.mp
    (tendsto_const_div_atTop_nhds_zero_nat (L.c.natAbs : ℝ))).2 (ε / 4) (by linarith)
  have herr (n : ℕ) :
      |‖zeroExtend b (L.eval n)‖ - s n| ≤ affineError b r L n +
        (if n ≤ L.c.natAbs then 1 else 0) := by
    by_cases hpos : 0 < L.eval n
    · rw [hseq n hpos, affineError, ite_eq_left hpos]
      split <;> linarith
    · have hn : n ≤ L.c.natAbs := by
        have hn' : (n : ℤ) ≤ (L.a : ℤ) * n := by
          exact_mod_cast (show n ≤ L.a * n by simpa using Nat.mul_le_mul_right n L.a_pos)
        have hc : -(L.c.natAbs : ℤ) ≤ L.c := by simpa using neg_abs_le L.c
        unfold AffineForm.eval at hpos
        exact_mod_cast (show (n : ℤ) ≤ (L.c.natAbs : ℤ) by omega)
      rw [affineError, ite_eq_right hpos, ite_eq_left hn, zero_add,
        OrdinaryV89.zeroExtend_nonpositive b _ (le_of_not_gt hpos), norm_zero,
        zero_sub, abs_neg, abs_of_nonneg (hr _).1]
      exact (hr _).2
  have hcount (N : ℕ) : (∑ n ∈ LocalUniformity.initialSegment N,
      if n ≤ L.c.natAbs then (1 : ℝ) else 0) ≤ (L.c.natAbs : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (calc
      _ ≤ (LocalUniformity.initialSegment L.c.natAbs).card :=
        card_le_card fun n hn => mem_Icc.mpr
          ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
      _ = L.c.natAbs := by simp [LocalUniformity.initialSegment, Nat.card_Icc])
  filter_upwards [haff, hinit] with N hN hsmall
  calc
    radialPrefixAverage (fun n => |‖zeroExtend b (L.eval n)‖ - s n|) N ≤
        radialPrefixAverage (affineError b r L) N + (L.c.natAbs : ℝ) / N := by
      unfold radialPrefixAverage
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      exact (sum_le_sum fun n _ => herr n).trans
        (by rw [sum_add_distrib]; exact add_le_add_right (hcount N) _)
    _ < ε := by linarith

end
end OrdinaryV89.Magnitude
