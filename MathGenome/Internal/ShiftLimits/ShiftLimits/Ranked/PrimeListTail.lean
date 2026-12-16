import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.PrimeListTail
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Finset Real LocalUniformity
open scoped BigOperators Topology ENNReal

namespace ShiftLimits

open PrimeListTailSpec
open private lengthSequence_norm_eq_tsum_abs from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable

noncomputable section

private def padded (l : List ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (l[i]?.map f).getD 0

private theorem padded_zero (l : List ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : l.length ≤ i) :
    padded l f i = 0 := by simp [padded, List.getElem?_eq_none hi]

private theorem padded_nonneg (l : List ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ l, 0 ≤ f p) (i : ℕ) : 0 ≤ padded l f i := by
  by_cases hi : i < l.length
  · simpa [padded, List.getElem?_eq_getElem hi] using hf l[i] (List.getElem_mem hi)
  · rw [padded_zero l f (by omega)]

private theorem padded_mem (l : List ℕ) (f : ℕ → ℝ) : Memℓp (padded l f) 1 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := range l.length)
  intro i hi
  simp [padded_zero l f (by simpa using hi)]

private theorem tsum_padded_map (l : List ℕ) (f : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : g 0 = 0) : (∑' i, g (padded l f i)) = (l.map (g ∘ f)).sum := by
  rw [tsum_eq_sum (s := range l.length) (fun i hi => by
    rw [padded_zero l f (by simpa using hi), hg])]
  rw [← Fin.sum_univ_eq_sum_range]
  have he : (l.map (g ∘ f)) = List.ofFn (fun i : Fin l.length => g (padded l f i)) := by
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    funext i
    simp [padded]
  rw [he]
  exact List.sum_ofFn.symm

private theorem prime_padded_nonneg (N n : ℕ) :
    ∀ i, 0 ≤ padded n.primeFactorsList (fun p => log (p : ℝ) / log (N : ℝ)) i :=
  padded_nonneg _ _ fun p hp => div_nonneg
    (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).one_lt.le))
    (by cases N with | zero => simp | succ N => exact log_nonneg (by exact_mod_cast Nat.succ_pos N))

private theorem prime_lengths_eq (N n : ℕ) :
    primeFactorLengthsAt N n =
      rankedLengths (padded n.primeFactorsList (fun p => log (p : ℝ) / log (N : ℝ))) := by
  unfold primeFactorLengthsAt ListsSpec.primeFactorLengthsAt padded
  congr 1
  funext i
  cases n.primeFactorsList[i]? <;> rfl

set_option maxHeartbeats 800000 in
theorem discardedPrimeMass : discardedPrimeMassStatement := by
  intro N n δ hN hδ
  let l := n.primeFactorsList
  let f : ℕ → ℝ := fun p => log (p : ℝ) / log (N : ℝ)
  let g : ℝ → ℝ := fun x => if δ < x then 0 else x
  have hg : g 0 = 0 := by simp [g]
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  unfold truncationError
  change ‖primeFactorLengthsAt N n - truncateLengths δ (primeFactorLengthsAt N n)‖ = _
  rw [prime_lengths_eq]
  change ‖rankedLengths (padded l f) - truncateLengths δ (rankedLengths (padded l f))‖ = _
  rw [(truncate_rankedLengths _ _ (padded_mem l f) (prime_padded_nonneg N n) hδ).2]
  change (∑' i, g (padded l f i)) = _
  rw [tsum_padded_map l f g hg, Finset.sum_list_map_count, Finset.sum_div]
  simp only [nsmul_eq_mul]
  let s := primesUpTo ((N : ℝ) ^ δ)
  have hf (p : ℕ) (hp : p.Prime) : g (f p) = if p ∈ s then f p else 0 := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hn0 : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans hN)
    have he : δ < f p ↔ (N : ℝ) ^ δ < (p : ℝ) := by
      rw [show f p = log (p : ℝ) / log (N : ℝ) by rfl, lt_div_iff₀ hl,
        ← log_rpow hn0, log_lt_log_iff (Real.rpow_pos_of_pos hn0 _) hp0]
    have hs : p ∈ s ↔ (p : ℝ) ≤ (N : ℝ) ^ δ :=
      (mem_primesUpTo _ _).trans (and_iff_right hp)
    simp only [g, he, hs]
    by_cases h : (p : ℝ) ≤ (N : ℝ) ^ δ <;> simp [h]
  calc
    _ = ∑ p ∈ l.toFinset, if p ∈ s then (l.count p : ℝ) * log (p : ℝ) / log (N : ℝ) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [Function.comp_apply, hf p (Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp))]
      split <;> simp [f, mul_div_assoc]
    _ = ∑ p ∈ l.toFinset ∩ s, (l.count p : ℝ) * log (p : ℝ) / log (N : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
    _ = _ := by
      simp_rw [show ∀ p, l.count p = n.factorization p from fun _ => Nat.primeFactorsList_count_eq]
      apply sum_subset inter_subset_right
      intro p hp hnot
      have hp' : p ∉ l := fun h => hnot (mem_inter.mpr ⟨List.mem_toFinset.mpr h, hp⟩)
      have hc : n.factorization p = 0 :=
        Nat.primeFactorsList_count_eq.symm.trans (List.count_eq_zero_of_not_mem hp')
      simp [hc]

private theorem prime_lengths_mass (N n : ℕ) :
    (∑' i, primeFactorLengthsAt N n i) = log (n : ℝ) / log (N : ℝ) := by
  let l := n.primeFactorsList
  let f : ℕ → ℝ := fun p => log (p : ℝ) / log (N : ℝ)
  rw [prime_lengths_eq]
  change (∑' i, rankedLengths (padded l f) i) = _
  rw [tsum_rankedLengths (padded_mem l f) (prime_padded_nonneg N n),
    show (∑' i, padded l f i) = (l.map f).sum from tsum_padded_map l f id rfl,
    Finset.sum_list_map_count, log_nat_eq_sum_factorization n, Finsupp.sum, Finset.sum_div]
  have hsupport : n.factorization.support = l.toFinset := by
    ext p
    simp [l]
  rw [hsupport]
  apply sum_congr rfl
  intro p hp
  rw [← Nat.primeFactorsList_count_eq]
  simp [f, l, mul_div_assoc]

set_option maxHeartbeats 800000 in
theorem primeListRenormalization : primeListRenormalizationStatement := by
  intro N n hn hnN
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hlog' : log (n : ℝ) ≤ log (N : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast hnN)
  let l := n.primeFactorsList
  let f (M : ℕ) (p : ℕ) := log (p : ℝ) / log (M : ℝ)
  have hle (i : ℕ) : primeFactorLengthsAt N n i ≤ primeFactorLengths n i := by
    rw [show primeFactorLengths n = primeFactorLengthsAt n n by rfl,
      prime_lengths_eq N n, prime_lengths_eq n n]
    change rankedLengths (padded l (f N)) i ≤ rankedLengths (padded l (f n)) i
    by_contra! h
    have ht := rankedLengths_nonneg (padded_mem l (f n)) (prime_padded_nonneg n n) i
    rw [rankedLengths_apply (padded_mem l (f N)) (prime_padded_nonneg N n),
      lt_rankedLength_iff (padded_mem l (f N)) ht] at h
    obtain ⟨e, he⟩ := h
    have hpoint (j : ℕ) : padded l (f N) j ≤ padded l (f n) j := by
      by_cases hj : j < l.length
      · simp only [padded, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, f]
        apply div_le_div_of_nonneg_left _ hlog hlog'
        exact log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primeFactorsList (List.getElem_mem hj)).one_lt.le)
      · rw [padded_zero l _ (by omega), padded_zero l _ (by omega)]
    have hh := (lt_rankedLength_iff (padded_mem l (f n)) ht i).2
      ⟨e, fun j => (he j).trans_le (hpoint (e j))⟩
    rw [rankedLengths_apply (padded_mem l (f n)) (prime_padded_nonneg n n)] at hh
    exact (lt_irrefl _ hh)
  rw [lengthSequence_norm_eq_tsum_abs]
  simp_rw [lp.coeFn_sub, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hle _))]
  rw [Summable.tsum_sub, show primeFactorLengths n = primeFactorLengthsAt n n by rfl,
    prime_lengths_mass, prime_lengths_mass, div_self hlog.ne']
  all_goals
    first | change Summable (fun i => primeFactorLengthsAt n n i)
          | change Summable (fun i => primeFactorLengthsAt N n i)
    simp only [prime_lengths_eq]
    apply Summable.congr ((lp.memℓp (rankedLengths (padded l (f _)))).summable
      (by simp : 0 < (1 : ℝ≥0∞).toReal))
    intro i
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    exact abs_of_nonneg (rankedLengths_nonneg (padded_mem _ _) (prime_padded_nonneg _ _) i)

private theorem sum_factorization_prefix (N p : ℕ) :
    (∑ n ∈ Icc 1 N, n.factorization p) = N.factorial.factorization p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Icc 1 N.succ = insert N.succ (Icc 1 N) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    rfl

private theorem cutoff_prime_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ p ∈ primesUpTo x, log (p : ℝ) / ((p : ℝ) - 1)) ≤ log x + C := by
  obtain ⟨A, hA, hM⟩ := OrdinaryV89.PrimeCounts.weightedMertens
  let a (p : ℕ) : ℝ := 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)
  have ha : Summable a :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)).mul_left 4
  have ha₀ (p : ℕ) : 0 ≤ a p := by dsimp [a]; positivity
  refine ⟨A + ∑' p, a p, add_nonneg hA (tsum_nonneg ha₀), fun x hx => ?_⟩
  by_cases hx' : 2 ≤ x
  · have hterm (p : ℕ) (hp : p ∈ primesUpTo x) :
        log (p : ℝ) / ((p : ℝ) - 1) ≤ log (p : ℝ) / (p : ℝ) + a p := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast ((mem_primesUpTo x p).mp hp).1.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hlog := Real.log_le_rpow_div (x := (p : ℝ)) (ε := 1 / 2) hp0.le (by norm_num)
      have hpow : (p : ℝ) ^ (-(3 / 2) : ℝ) =
          (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hp0]
        norm_num
      calc
        _ = log (p : ℝ) / (p : ℝ) + log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp0.ne', sub_ne_zero.mpr (by linarith : (p : ℝ) ≠ 1)]
          ring
        _ ≤ _ := by
          apply add_le_add_right
          dsimp [a]
          rw [hpow]
          have hz : 0 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by positivity
          have hp2' : 0 < (p : ℝ) - 1 := by linarith
          calc
            _ ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hlog (by positivity)
            _ ≤ 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by
              rw [← mul_div_assoc]
              apply (div_le_div_iff₀ (by positivity) (by positivity)).2
              have hh : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
              have := mul_le_mul_of_nonneg_left hh (mul_nonneg hp0.le hz)
              nlinarith
    calc
      _ ≤ ∑ p ∈ primesUpTo x, (log (p : ℝ) / (p : ℝ) + a p) := sum_le_sum hterm
      _ ≤ _ := by
        rw [sum_add_distrib, ← add_assoc]
        exact add_le_add (by linarith [(abs_le.mp (hM x hx')).2])
          (ha.sum_le_tsum _ fun p _ => ha₀ p)
  · have hempty : primesUpTo x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hpx⟩ := (mem_primesUpTo x p).mp hp
      exact hx' ((by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p).trans hpx)
    rw [hempty, sum_empty]
    exact add_nonneg (log_nonneg hx) (add_nonneg hA (tsum_nonneg ha₀))

private theorem goodShift_toNat_mem {N : ℕ+} {n : ℕ} {h : ℤ} (hg : goodShift N n h) :
    ((n : ℤ) + h).toNat ∈ Icc 1 (N : ℕ) := by
  have he : (1 : ℤ) ≤ (n : ℤ) + h := hg.1
  have hl := hg.2
  simp only [mem_Icc]
  omega

theorem expectedDiscardedPrimeMass : expectedDiscardedPrimeMassStatement := by
  obtain ⟨C, hC, hsum⟩ := cutoff_prime_sum
  refine ⟨C, hC, ?_⟩
  intro δ hδ _ N h hN
  let s := Icc 1 (N : ℕ)
  let u := s.filter (fun n => goodShift N n h)
  let f (n : ℕ) := truncationError (N : ℕ) n δ
  let b (n : ℕ) := ((n : ℤ) + h).toNat
  have hi : Set.InjOn b (u : Set ℕ) := by
    intro i hi j hj he
    have h₁ := (mem_filter.mp (show i ∈ u from hi)).2.1
    have h₂ := (mem_filter.mp (show j ∈ u from hj)).2.1
    dsimp [b] at he
    omega
  have hb : u.image b ⊆ s := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact goodShift_toNat_mem (mem_filter.mp hn).2
  have hN' : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hshift :
      (∑ n ∈ s, if goodShift N n h then f (b n) else 0) ≤ ∑ n ∈ s, f n := by
    rw [← sum_filter, ← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hb (fun n _ _ => norm_nonneg _)
  change (∑ n ∈ s, if goodShift N n h then f (b n) else 0) / (N : ℝ) ≤ _
  apply (div_le_div_of_nonneg_right hshift hN'.le).trans
  let x : ℝ := (N : ℝ) ^ δ
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast N.property) hδ.le
  have hf (n : ℕ) : f n =
      (∑ p ∈ primesUpTo x, (n.factorization p : ℝ) * log (p : ℝ)) / log (N : ℝ) :=
    discardedPrimeMass _ _ _ hN hδ
  simp_rw [hf, ← sum_div]
  rw [sum_comm]
  change ((∑ p ∈ primesUpTo x, ∑ n ∈ Icc 1 (N : ℕ),
      (n.factorization p : ℝ) * log (p : ℝ)) / log (N : ℝ)) / (N : ℝ) ≤ _
  simp_rw [← sum_mul, ← Nat.cast_sum, sum_factorization_prefix]
  have ht (p : ℕ) (hp : p ∈ primesUpTo x) :
      ((Nat.factorial (N : ℕ)).factorization p : ℝ) * log (p : ℝ) ≤
        (N : ℝ) * (log (p : ℝ) / ((p : ℝ) - 1)) := by
    have hp' := ((mem_primesUpTo x p).mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hh := Nat.sub_one_mul_factorization_factorial (n := (N : ℕ)) hp'
    have hh' : (p - 1) * (Nat.factorial (N : ℕ)).factorization p ≤ (N : ℕ) :=
      hh.trans_le (Nat.sub_le _ _)
    have hr := Nat.cast_le (α := ℝ).mpr hh'
    push_cast [Nat.cast_sub hp'.one_lt.le] at hr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by linarith)).2
    have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
    calc
      _ = (((p : ℝ) - 1) * ((Nat.factorial (N : ℕ)).factorization p : ℝ)) *
          log (p : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr hlogp
  calc
    _ ≤ ((∑ p ∈ primesUpTo x, (N : ℝ) * (log (p : ℝ) / ((p : ℝ) - 1))) /
        log (N : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (sum_le_sum ht) hlog.le) hN'.le
    _ ≤ _ := by
      rw [← mul_sum, mul_div_assoc, mul_div_cancel_left₀ _ hN'.ne']
      apply (div_le_div_of_nonneg_right (hsum x hx) hlog.le).trans
      rw [show log x = δ * log (N : ℝ) by rw [log_rpow hN', mul_comm],
        add_div, mul_div_cancel_right₀ _ hlog.ne']

private theorem uniformPrefix_real_apply (N : ℕ+) (E : Set ℕ) [DecidablePred (· ∈ E)] :
    ((ProcessSpec.uniformPrefix N : Measure ℕ) E).toReal =
      (((Icc 1 (N : ℕ)).filter (· ∈ E)).card : ℝ) / (N : ℝ) := by
  let s := Icc 1 (N : ℕ)
  let t := s.filter (· ∈ E)
  change (ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)) E).toReal = (t.card : ℝ) / _
  have hst : Set.Icc 1 (N : ℕ) ∩ E = (t : Set ℕ) := by ext n; simp [t, s]
  rw [← ProbabilityTheory.uniformOn_inter_self (Set.finite_Icc _ _), hst,
    ← Finset.coe_Icc, ProbabilityTheory.uniformOn_apply_finset]
  have hsub : s ∩ t = t := inter_eq_right.mpr (filter_subset _ _)
  change (((s ∩ t).card : ℝ≥0∞) / (s.card : ℝ≥0∞)).toReal = _
  simp [hsub, s, ENNReal.toReal_div, Nat.card_Icc]

private theorem card_bad_shift (N : ℕ+) (h : ℤ) :
    ((Icc 1 (N : ℕ)).filter (fun n => ¬ goodShift N n h)).card ≤ h.natAbs := by
  cases h with
  | ofNat k =>
    change _ ≤ k
    apply le_trans ?_ (show (range k).card ≤ k by simp)
    apply card_le_card_of_injOn (fun n => (N : ℕ) - n)
    · intro n hn
      have hs := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hs.1
      apply mem_range.mpr
      have hbad := hs.2
      change ¬ (1 ≤ (n : ℤ) + (k : ℤ) ∧ (n : ℤ) + (k : ℤ) ≤ ((N : ℕ) : ℤ)) at hbad
      change (N : ℕ) - n < k
      omega
    · intro a ha b hb he
      have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
      have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
      dsimp only at he
      omega
  | negSucc k =>
    change _ ≤ k + 1
    apply le_trans ?_ (show (Icc 1 (k + 1)).card ≤ k + 1 by simp [Nat.card_Icc])
    apply card_le_card
    intro n hn
    obtain ⟨hs, hbad⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hs
    change ¬ (1 ≤ (n : ℤ) + Int.negSucc k ∧ (n : ℤ) + Int.negSucc k ≤ ((N : ℕ) : ℤ)) at hbad
    exact mem_Icc.mpr ⟨hn₁, by omega⟩

theorem primeListBoundary : primeListBoundaryStatement := by
  classical
  intro H N
  rw [uniformPrefix_real_apply]
  let f (h : ℤ) := (Icc 1 (N : ℕ)).filter (fun n => ¬ goodShift N n h)
  have he : (Icc 1 (N : ℕ)).filter (· ∈ {n | ∃ h ∈ H, ¬ goodShift N n h}) =
      H.biUnion f := by
    ext n
    simp only [mem_filter, Set.mem_ofPred_eq, mem_biUnion, f]
    exact ⟨fun ⟨hn, h, hh, hg⟩ => ⟨h, hh, hn, hg⟩,
      fun ⟨h, hh, hn, hg⟩ => ⟨hn, h, hh, hg⟩⟩
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun h _ => card_bad_shift N h))

private theorem card_small_shift (N : ℕ+) (h : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    (((Icc 1 (N : ℕ)).filter (fun n => goodShift N n h)).filter
      (fun n : ℕ => (((n : ℤ) + h).toNat : ℝ) ≤ x)).card ≤ ⌊x⌋₊ := by
  rw [← show (Icc 1 ⌊x⌋₊).card = ⌊x⌋₊ by simp [Nat.card_Icc]]
  apply card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + h).toNat)
  · intro n hn
    have hh := (mem_filter.mp (mem_filter.mp hn).1).2
    exact mem_Icc.mpr ⟨(mem_Icc.mp (goodShift_toNat_mem hh)).1,
      (Nat.le_floor_iff hx).2 (mem_filter.mp hn).2⟩
  · intro n hn m hm he
    have hh := (mem_filter.mp (mem_filter.mp hn).1).2.1
    have hh' := (mem_filter.mp (mem_filter.mp hm).1).2.1
    dsimp only at he
    omega

private theorem uniformPrefix_bad_or_small (H : Finset ℤ) (N : ℕ+) {x : ℝ} (hx : 0 ≤ x)
    (E : Set ℕ)
    (hE : ∀ n ∈ E, ∃ h ∈ H, ¬ goodShift N n h ∨
      (goodShift N n h ∧ (((n : ℤ) + h).toNat : ℝ) ≤ x)) :
    ((ProcessSpec.uniformPrefix N : Measure ℕ) E).toReal ≤
      (∑ h ∈ H, (h.natAbs : ℝ)) / (N : ℝ) + (H.card : ℝ) * (x / (N : ℝ)) := by
  classical
  let s := Icc 1 (N : ℕ)
  let f (h : ℤ) := (s.filter (fun n => ¬ goodShift N n h)) ∪
    ((s.filter (fun n => goodShift N n h)).filter (fun n : ℕ => (((n : ℤ) + h).toNat : ℝ) ≤ x))
  have hsub : s.filter (· ∈ E) ⊆ H.biUnion f := by
    intro n hn
    obtain ⟨hs, he⟩ := mem_filter.mp hn
    obtain ⟨h, hh, hns | ⟨hg, hns⟩⟩ := hE n he
    · exact mem_biUnion.mpr ⟨h, hh, mem_union_left _ (mem_filter.mpr ⟨hs, hns⟩)⟩
    · exact mem_biUnion.mpr ⟨h, hh, mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs, hg⟩, hns⟩)⟩
  have hc : (s.filter (· ∈ E)).card ≤ ∑ h ∈ H, (h.natAbs + ⌊x⌋₊) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun h _ =>
      (card_union_le _ _).trans (Nat.add_le_add (card_bad_shift N h) (card_small_shift N h hx))))
  have hc' : ((s.filter (· ∈ E)).card : ℝ) ≤ (∑ h ∈ H, (h.natAbs : ℝ)) + (H.card : ℝ) * x := by
    have hr : ((s.filter (· ∈ E)).card : ℝ) ≤ ((∑ h ∈ H, (h.natAbs + ⌊x⌋₊)) : ℕ) :=
      by exact_mod_cast hc
    push_cast at hr
    rw [sum_add_distrib] at hr
    exact hr.trans (add_le_add_right
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by positivity :
        (0 : ℝ) ≤ H.card)) _)
  rw [uniformPrefix_real_apply, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hc' (by positivity)

theorem primeListRenormalizationInProbability : primeListRenormalizationInProbabilityStatement := by
  intro H N hN outside insideCutoff ε hε
  let η := min ε (1 / 2)
  have hη₀ : 0 < η := lt_min hε (by norm_num)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  let C : ℝ := ∑ h ∈ H, (h.natAbs : ℝ)
  have hlim : Tendsto (fun j => C / (N j : ℝ) + (H.card : ℝ) * (N j : ℝ) ^ (-η))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop hNreal).add
      ((tendsto_rpow_neg_atTop hη₀).comp hNreal |>.const_mul (H.card : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  filter_upwards [hN.eventually_ge_atTop 2] with j hj
  have hN₀ : 0 < (N j : ℝ) := by positivity
  have hN₁ : 1 < (N j : ℝ) := by exact_mod_cast (show 1 < (N j : ℕ) by omega)
  let x := (N j : ℝ) ^ (1 - η)
  have hx : 1 ≤ x := Real.one_le_rpow hN₁.le (by linarith)
  have heq : x / (N j : ℝ) = (N j : ℝ) ^ (-η) := by
    change (N j : ℝ) ^ (1 - η) / (N j : ℝ) = _
    calc
      _ = (N j : ℝ) ^ (1 - η) / (N j : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hN₀]; congr 1; ring
  rw [← heq]
  apply uniformPrefix_bad_or_small H (N j) (zero_le_one.trans hx)
  intro n hn
  obtain ⟨h, hh, herr⟩ := hn
  refine ⟨h, hh, ?_⟩
  by_cases hg : goodShift (N j) n h
  · right
    refine ⟨hg, le_of_not_gt fun hgt => ?_⟩
    let m := ((n : ℤ) + h).toNat
    have hm : 1 < m := by exact_mod_cast hx.trans_lt hgt
    have hmN := (mem_Icc.mp (goodShift_toNat_mem hg)).2
    have hlN : 0 < log (N j : ℝ) := log_pos hN₁
    have hlx : log x ≤ log (m : ℝ) := log_le_log (zero_lt_one.trans_le hx) hgt.le
    rw [show log x = (1 - η) * log (N j : ℝ) from Real.log_rpow hN₀ _] at hlx
    have hratio : 1 - η ≤ log (m : ℝ) / log (N j : ℝ) :=
      (le_div_iff₀ hlN).2 (by linarith)
    simp [MarksSpec.extendObservation, hg] at herr
    rw [primeListRenormalization _ _ hm hmN] at herr
    linarith
  · exact Or.inl hg

end
end ShiftLimits
