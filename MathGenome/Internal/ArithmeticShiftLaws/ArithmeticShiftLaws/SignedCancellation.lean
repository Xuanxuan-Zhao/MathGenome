import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedCancellation
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

private def primeMass (Q : Finset ℕ) : ℝ :=
  ∑ p ∈ Q, (p : ℝ)⁻¹

private theorem small_prime_block (L : ℕ) (hLpos : 0 < L) {a : ℝ} (ha : 0 < a)
    (hL : (L : ℝ)⁻¹ ≤ a) :
    ∃ B : Finset ℕ, IsPrimeSet B ∧ (∀ p ∈ B, L < p) ∧
      a ≤ primeMass B ∧ primeMass B ≤ a + a := by
  classical
  let w (p : ℕ) : ℝ := if p.Prime ∧ L < p then (p : ℝ)⁻¹ else 0
  have hw : ∀ p, 0 ≤ w p := fun p => by unfold w; split <;> positivity
  have hns : ¬ Summable w := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_nat_add_iff (L + 1)).mp
    apply ((summable_nat_add_iff (L + 1)).mpr h).congr
    intro n
    have hn : L < n + (L + 1) := by omega
    simp [w, hn, Set.indicator, one_div]
  have hex : ∃ k, a ≤ ∑ p ∈ range k, w p := by
    by_contra! hn
    exact hns (summable_of_sum_range_le hw (fun k => (hn k).le))
  let k := Nat.find hex
  have hk : a ≤ ∑ p ∈ range k, w p := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro he; rw [he, sum_range_zero] at hk; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : (∑ p ∈ range m, w p) < a :=
    lt_of_not_ge (Nat.find_min hex (by omega : m < Nat.find hex))
  have hwm : w m ≤ a := by
    unfold w
    split
    · rename_i hp
      have hcast : (L : ℝ) ≤ m := by exact_mod_cast hp.2.le
      exact (inv_anti₀ (by exact_mod_cast hLpos) hcast).trans hL
    · exact ha.le
  refine ⟨(range k).filter (fun p => p.Prime ∧ L < p), ?_, ?_, ?_, ?_⟩
  · exact fun p hp => (mem_filter.mp hp).2.1
  · exact fun p hp => (mem_filter.mp hp).2.2
  · simpa [primeMass, w, sum_filter] using hk
  · rw [primeMass, sum_filter]
    change (∑ p ∈ range k, w p) ≤ a + a
    rw [hm, sum_range_succ]
    linarith

private def blockCut (S : Finset ℕ) (k : ℕ) : ℕ :=
  (∏ p ∈ S, p) + (k + 1)

private theorem block_exists (S : Finset ℕ) (k : ℕ) :
    ∃ B : Finset ℕ, IsPrimeSet B ∧ (∀ p ∈ B, blockCut S k < p) ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ ≤ primeMass B ∧
      primeMass B ≤ ((k + 1 : ℕ) : ℝ)⁻¹ + ((k + 1 : ℕ) : ℝ)⁻¹ := by
  apply small_prime_block (blockCut S k) (by unfold blockCut; omega) (by positivity)
  apply inv_anti₀ (by positivity)
  exact_mod_cast (Nat.le_add_left (k + 1) (∏ p ∈ S, p))

private def block (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (block_exists S k).choose

/-- Primes selected before the next block is chosen. -/
private def earlier : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => earlier k ∪ block (earlier k) k

private abbrev batch (k : ℕ) := block (earlier k) k
private abbrev cutoff (k : ℕ) := blockCut (earlier k) k

private theorem batch_spec (k : ℕ) :
    IsPrimeSet (batch k) ∧ (∀ p ∈ batch k, cutoff k < p) ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ ≤ primeMass (batch k) ∧
      primeMass (batch k) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ + ((k + 1 : ℕ) : ℝ)⁻¹ :=
  (block_exists (earlier k) k).choose_spec

private theorem earlier_prime (k : ℕ) : IsPrimeSet (earlier k) := by
  induction k with
  | zero => simp [earlier, IsPrimeSet, CoreSpec.IsPrimeSet]
  | succ k ih =>
    intro p hp
    exact (mem_union.mp hp).elim (ih p) ((batch_spec k).1 p)

private theorem earlier_le_cutoff {k p : ℕ} (hp : p ∈ earlier k) : p ≤ cutoff k :=
  (single_le_prod (f := id) (fun q hq => (earlier_prime k q hq).one_lt.le) hp).trans
    (Nat.le_add_right _ _)

private theorem batch_disjoint (k : ℕ) : Disjoint (earlier k) (batch k) :=
  disjoint_left.mpr fun _ h₁ h₂ => ((batch_spec k).2.1 _ h₂).not_ge (earlier_le_cutoff h₁)

private theorem cutoff_strictMono : StrictMono cutoff := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hprod : (∏ p ∈ earlier k, p) ≤ ∏ p ∈ earlier (k + 1), p :=
    prod_le_prod_of_subset_of_one_le subset_union_left
      (fun p hp _ => (earlier_prime (k + 1) p hp).one_lt.le)
  unfold cutoff blockCut
  omega

private def selected : Set ℕ := {p | ∃ k, p ∈ batch k}

private theorem earlier_selected {k p : ℕ} (hp : p ∈ earlier k) : p ∈ selected := by
  induction k with
  | zero => simp [earlier] at hp
  | succ k ih => exact (mem_union.mp hp).elim ih (fun h => ⟨k, h⟩)

private theorem earlier_monotone : Monotone earlier :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem primeMass_earlier (k : ℕ) :
    primeMass (earlier k) = ∑ i ∈ range k, primeMass (batch i) := by
  induction k with
  | zero => simp [earlier, primeMass]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    exact sum_union (batch_disjoint k)

private theorem not_bounded_primeMass_earlier (C : ℝ) :
    ¬ ∀ k, primeMass (earlier k) ≤ C := by
  intro h
  have hs : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun _ => by positivity) fun k =>
      (sum_le_sum (fun i _ => (batch_spec i).2.2.1)).trans ((primeMass_earlier k).symm ▸ h k)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [one_div] using hs

private def cancellationKernel (P : Set ℕ) : ℕ → ℂ := by
  classical
  exact primePowerProduct ∅ (fun p k => if p ∈ P ∧ k = 1 then -1 else 0)

private theorem cancellationKernel_multiplicative (P : Set ℕ) :
    IsMultiplicative (cancellationKernel P) := by
  classical
  exact (primePowerProduct_spec ∅ (fun p k => if p ∈ P ∧ k = 1 then (-1 : ℂ) else 0)).1

open scoped Classical in
private theorem cancellationKernel_pow (P : Set ℕ) {p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) :
    cancellationKernel P (p ^ k) = if p ∈ P ∧ k = 1 then -1 else 0 := by
  classical
  simpa only [cancellationKernel] using
    (primePowerProduct_spec ∅ (fun q l => if q ∈ P ∧ l = 1 then (-1 : ℂ) else 0)).2
      p k hp (notMem_empty p) hk

private theorem cancellationKernel_support {P : Set ℕ} {n : ℕ}
    (h : cancellationKernel P n ≠ 0) :
    ∀ p ∈ n.primeFactors, p ∈ P ∧ n.factorization p = 1 := by
  classical
  intro p hp
  by_contra hnot
  apply h
  unfold cancellationKernel primePowerProduct PrimePartsSpec.primePowerProduct CoreSpec.primeExponent
  exact prod_eq_zero (mem_filter.mpr ⟨hp, notMem_empty p⟩) (ite_eq_right hnot)

private theorem cancellationKernel_congr {P Q : Set ℕ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, p ∈ P ↔ p ∈ Q) :
    cancellationKernel P n = cancellationKernel Q n := by
  classical
  unfold cancellationKernel primePowerProduct PrimePartsSpec.primePowerProduct
  refine prod_congr rfl fun p hp => ?_
  dsimp only
  rw [h p (mem_filter.mp hp).1]

private def cancellationArithmeticFunction (P : Set ℕ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else cancellationKernel P n
  map_zero' := by simp

private theorem cancellationArithmeticFunction_multiplicative (P : Set ℕ) :
    (cancellationArithmeticFunction P).IsMultiplicative := by
  have h := cancellationKernel_multiplicative P
  refine ⟨by simpa [cancellationArithmeticFunction] using h.1, ?_⟩
  intro m n hc
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simpa [cancellationArithmeticFunction, hm, hn, mul_ne_zero hm hn] using
    h.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc

private theorem sum_cancellationKernel_eq_zero {P : Set ℕ} {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpP : p ∈ P) (hpn : p ∣ n) :
    (∑ d ∈ n.divisors, cancellationKernel P d) = 0 := by
  classical
  let A := cancellationArithmeticFunction P
  let Z : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  have hmul := (cancellationArithmeticFunction_multiplicative P).mul
    (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℂ))
  change (A * Z).IsMultiplicative at hmul
  have heval (x : ℕ) : (A * Z) x = ∑ d ∈ x.divisors, cancellationKernel P d := by
    rw [show (A * Z) x = ∑ d ∈ x.divisors, A d from ArithmeticFunction.coe_mul_zeta_apply]
    apply sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := fun he => (Nat.mem_divisors.mp hd).2 (by
      simpa [he] using (Nat.mem_divisors.mp hd).1)
    simp [A, cancellationArithmeticFunction, hd0]
  rw [← heval]
  have he : (A * Z) n = (A * Z) (∏ q ∈ n.primeFactors, q ^ n.factorization q) :=
    congrArg (fun x => (A * Z) x) (Nat.prod_primeFactors_pow_factorization hn)
  rw [he]
  rw [hmul.map_prod _ _ (fun q hq r hr hqr =>
      Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hr) hqr)]
  have hpf := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  apply prod_eq_zero hpf
  rw [heval, Nat.sum_divisors_prime_pow hp]
  have hk := hp.factorization_pos_of_dvd hn hpn
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hk', sum_range_succ', sum_range_succ']
  simp only [Nat.pow_zero, (cancellationKernel_multiplicative P).1]
  have hlabel : cancellationKernel P (p ^ 1) = -1 := by
    rw [cancellationKernel_pow P hp (by decide), ite_eq_left ⟨hpP, rfl⟩]
  have hrest : (∑ i ∈ range k, cancellationKernel P (p ^ (i + 1 + 1))) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [cancellationKernel_pow P hp (by omega), ite_eq_right (by omega)]
  rw [pow_one] at hlabel
  simp [hlabel, hrest]

/-- With an earlier hit and no current hit, the truncated sum equals the full
divisor sum for the kernel restricted to earlier primes. Both it and the
unrestricted full sum vanish. -/
private theorem cancellation_on_gap {k D n : ℕ} (hlo : cutoff k ≤ D)
    (hhi : D < cutoff (k + 1)) (hn : n ≠ 0)
    (hhit : ∃ p ∈ earlier k, p ∣ n) (hmiss : ∀ p ∈ batch k, ¬ p ∣ n) :
    truncationError (cancellationKernel selected) constantOne D n = 0 := by
  classical
  obtain ⟨p, hp, hpn⟩ := hhit
  have hpprime := earlier_prime k p hp
  have hfull := sum_cancellationKernel_eq_zero hn hpprime (earlier_selected hp) hpn
  have hshort := sum_cancellationKernel_eq_zero (P := ↑(earlier k)) hn hpprime hp hpn
  change (∑ d ∈ n.divisors, cancellationKernel selected d * 1) -
    (∑ d ∈ n.divisors.filter (· ≤ D), cancellationKernel selected d * 1) = 0
  simp only [mul_one]
  rw [hfull, zero_sub, neg_eq_zero, ← hshort, sum_filter]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := fun he => hn (by simpa [he] using hdn)
  by_cases hdD : d ≤ D
  · rw [ite_eq_left hdD]
    by_cases hs : cancellationKernel selected d = 0
    · rw [hs]
      by_contra h
      have he : cancellationKernel selected d = cancellationKernel (↑(earlier k) : Set ℕ) d :=
        cancellationKernel_congr fun q hq =>
          ⟨fun _ => (cancellationKernel_support (Ne.symm h) q hq).1, earlier_selected⟩
      rw [hs] at he
      exact h he
    · apply cancellationKernel_congr
      intro q hq
      refine ⟨fun h => ?_, earlier_selected⟩
      obtain ⟨i, hi⟩ := h
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact earlier_monotone (Nat.succ_le_of_lt hik) (mem_union_right _ hi)
      · exact False.elim (hmiss q hi (hqd.trans hdn))
      · have hqD := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd).trans hdD
        have hcut := cutoff_strictMono.monotone (Nat.succ_le_of_lt hki)
        exact False.elim (((batch_spec i).2.1 q hi).not_ge (hqD.trans (hhi.le.trans hcut) ))
  · rw [ite_eq_right hdD]
    by_contra h
    have hsupport := cancellationKernel_support (Ne.symm h)
    have hprod : d = ∏ q ∈ d.primeFactors, q := by
      refine (Nat.prod_primeFactors_pow_factorization hd0).trans ?_
      exact prod_congr rfl (fun q hq => by rw [(hsupport q hq).2, pow_one])
    have hle : (∏ q ∈ d.primeFactors, q) ≤ ∏ q ∈ earlier k, q :=
      prod_le_prod_of_subset_of_one_le (fun q hq => (hsupport q hq).1)
        (fun q hq _ => (earlier_prime k q hq).one_lt.le)
    exact hdD ((hprod.le.trans hle).trans ((Nat.le_add_right _ _).trans hlo))

private theorem cancellationKernel_not_primeTailCriterion :
    ¬ PrimeTailCriterion (cancellationKernel selected) := by
  classical
  intro h
  change Summable (fun p : Nat.Primes => min 1 ‖cancellationKernel selected p‖ / (p : ℝ)) at h
  apply not_bounded_primeMass_earlier (∑' p : Nat.Primes,
    min 1 ‖cancellationKernel selected p‖ / (p : ℝ))
  intro k
  let w (p : ℕ) : ℝ := min 1 ‖cancellationKernel selected p‖ / (p : ℝ)
  have hsum : primeMass (earlier k) = ∑ p ∈ (earlier k).subtype Nat.Prime, w p := by
    rw [sum_subtype_of_mem _ (earlier_prime k)]
    apply sum_congr rfl
    intro p hp
    have hj : cancellationKernel selected p = -1 := by
      simpa using cancellationKernel_pow selected (earlier_prime k p hp) (k := 1)
        Nat.one_pos |>.trans (ite_eq_left ⟨earlier_selected hp, rfl⟩)
    simp [w, hj, one_div]
  rw [hsum]
  let Q : Finset Nat.Primes := (earlier k).subtype Nat.Prime
  change (∑ p ∈ Q, w p) ≤ _
  exact h.sum_le_tsum Q (fun p _ => by positivity)

private def noHit (Q : Finset ℕ) : Set ℕ := {n | ∀ p ∈ Q, ¬ p ∣ n}

private def hit (Q : Finset ℕ) : Set ℕ := {n | ∃ p ∈ Q, p ∣ n}

private theorem noHit_tendsto (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
    Tendsto (fun j => prefixEventProbability (N j) (noHit Q)) atTop
      (𝓝 (∏ p ∈ Q, (1 - (p : ℝ)⁻¹))) := by
  have h := prime_exponents_probability_tendsto N hN Q hQ (fun _ => 0)
  simp only [pow_zero, inv_one, mul_one] at h
  refine h.congr fun j => ?_
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  rw [dite_eq_left (hN.1 j)]
  apply measureReal_congr
  have hae : ∀ᵐ n ∂(uniformPrefix (N j) (hN.1 j) : Measure ℕ), 0 < n := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N j)), 0 < n
    exact ProbabilityTheory.ae_cond_of_forall_mem MeasurableSet.of_discrete fun n hn => hn.1
  filter_upwards [hae] with n hn
  apply propext
  change (∀ p ∈ Q, n.factorization p = 0) ↔ ∀ p ∈ Q, ¬ p ∣ n
  constructor
  · intro hz p hp hd
    exact ((hQ p hp).factorization_pos_of_dvd hn.ne' hd).ne' (hz p hp)
  · exact fun hz p hp => Nat.factorization_eq_zero_of_not_dvd (hz p hp)

private theorem hit_probability_le (N : ℕ) (hN : 0 < N) (Q : Finset ℕ)
    (hQ : IsPrimeSet Q) : prefixEventProbability N (hit Q) ≤ primeMass Q := by
  have he : hit Q = ⋃ p ∈ Q, {n : ℕ | p ∣ n} := by ext n; simp [hit]
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  rw [dite_eq_left hN, he]
  refine (measureReal_biUnion_finset_le Q _).trans (sum_le_sum fun p hp => ?_)
  simpa only [pow_one] using prime_pow_dvd_probability_le N hN p 1 (hQ p hp)

private theorem probability_union_le (N : ℕ) (E F : Set ℕ) :
    prefixEventProbability N (E ∪ F) ≤ prefixEventProbability N E + prefixEventProbability N F := by
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  split
  · exact measureReal_union_le _ _
  · simp

private theorem noHit_product_le (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
    (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)) ≤ Real.exp (-primeMass Q) := by
  rw [primeMass, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · exact fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (hQ p hp).one_lt.le))
  · exact fun p _ => Real.one_sub_le_exp_neg _

private theorem primeMass_earlier_tendsto : Tendsto (primeMass ∘ earlier) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨k, hk⟩ : ∃ k, C < primeMass (earlier k) := by
    by_contra! h
    exact not_bounded_primeMass_earlier C h
  exact eventually_atTop.2 ⟨k, fun l hl => hk.le.trans
    (sum_le_sum_of_subset_of_nonneg (earlier_monotone hl) (fun _ _ _ => by positivity))⟩

private theorem gap_exists {K D : ℕ} (hD : cutoff K ≤ D) :
    ∃ k, K ≤ k ∧ cutoff k ≤ D ∧ D < cutoff (k + 1) := by
  have he : ∃ k, D < cutoff (k + 1) := ⟨D, by unfold cutoff blockCut; omega⟩
  let k := Nat.find he
  have hk : D < cutoff (k + 1) := Nat.find_spec he
  have hK : K ≤ k := by
    by_contra! h
    exact hk.not_ge ((cutoff_strictMono.monotone (Nat.succ_le_of_lt h)).trans hD)
  refine ⟨k, hK, ?_, hk⟩
  cases hk' : k with
  | zero =>
    have hK' : K = 0 := by omega
    simpa only [hK'] using hD
  | succ l =>
    exact le_of_not_gt (Nat.find_min he (show l < k by omega))

/-- The two exceptional events are a miss on all earlier primes and a hit
on the current block. The row limit is taken while both sets are fixed. -/
private theorem gap_limsup_le (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    {k D : ℕ} (hlo : cutoff k ≤ D) (hhi : D < cutoff (k + 1)) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun j => prefixEventProbability (N j)
      {n | ε < ‖truncationError (cancellationKernel selected) constantOne D n‖}) atTop
      ≤ Real.exp (-primeMass (earlier k)) + primeMass (batch k) := by
  classical
  let E := {n | ε < ‖truncationError (cancellationKernel selected) constantOne D n‖}
  have hsub : E ⊆ noHit (earlier k) ∪ hit (batch k) := by
    intro n hn
    by_contra h
    have hmiss : ∀ p ∈ batch k, ¬ p ∣ n := fun p hp hd => h (Or.inr ⟨p, hp, hd⟩)
    have hhit : ∃ p ∈ earlier k, p ∣ n := by
      have hnot : ¬ ∀ p ∈ earlier k, ¬ p ∣ n := fun he => h (Or.inl he)
      push Not at hnot
      exact hnot
    change ε < ‖truncationError (cancellationKernel selected) constantOne D n‖ at hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [truncationError, TailCriteriaSpec.truncationError,
        CoreSpec.dirichletConvolution, TailCriteriaSpec.truncatedConvolution] at hn
      linarith
    rw [cancellation_on_gap hlo hhi hn0 hhit hmiss, norm_zero] at hn
    exact hε.not_gt hn
  have hlim := (noHit_tendsto N hN (earlier k) (earlier_prime k)).add
    (tendsto_const_nhds (x := primeMass (batch k)))
  calc
    _ ≤ limsup (fun j => prefixEventProbability (N j) (noHit (earlier k)) +
        primeMass (batch k)) atTop := by
      refine limsup_le_limsup ?_
        (isCoboundedUnder_le_of_le _ (fun j => prefixEventProbability_nonneg (N j) E)) ?_
      · exact Eventually.of_forall fun j =>
          ((prefixEventProbability_mono (N j) hsub).trans
            (probability_union_le (N j) _ _)).trans
            (add_le_add_right (hit_probability_le (N j) (hN.1 j) _ (batch_spec k).1) _)
      · exact isBoundedUnder_of ⟨1 + primeMass (batch k), fun j =>
          add_le_add_left (prefixEventProbability_le_one (N j) _) _⟩
    _ = (∏ p ∈ earlier k, (1 - (p : ℝ)⁻¹)) + primeMass (batch k) := hlim.limsup_eq
    _ ≤ _ := add_le_add_left (noHit_product_le _ (earlier_prime k)) _

theorem signedCancellation : SignedCancellationSpec.signedCancellationStatement := by
  refine ⟨cancellationKernel selected, cancellationKernel_multiplicative _,
    cancellationKernel_not_primeTailCriterion, ⟨rfl, by simp⟩, ?_⟩
  intro N hN ε hε
  let E (D : ℕ) := {n | ε < ‖truncationError (cancellationKernel selected) constantOne D n‖}
  change Tendsto (fun D => limsup (fun j => prefixEventProbability (N j) (E D)) atTop) atTop (𝓝 0)
  have he : Tendsto (fun k => Real.exp (-primeMass (earlier k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp primeMass_earlier_tendsto)
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)
  have hb : Tendsto (fun k => Real.exp (-primeMass (earlier k)) +
      (((k + 1 : ℕ) : ℝ)⁻¹ + ((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero] using he.add (hinv.add hinv)
  apply tendsto_order.2
  constructor
  · intro b hb
    refine Eventually.of_forall fun D => hb.trans_le ?_
    exact le_limsup_of_le (isBoundedUnder_of ⟨1, fun j => prefixEventProbability_le_one (N j) _⟩)
      (fun a ha => le_trans (prefixEventProbability_nonneg _ _) ha.exists.choose_spec)
  · intro b hb'
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hb).2 _ hb')
    refine eventually_atTop.2 ⟨cutoff K, fun D hD => ?_⟩
    obtain ⟨k, hk, hlo, hhi⟩ := gap_exists hD
    exact (gap_limsup_le N hN hlo hhi hε).trans_lt
      ((add_le_add_right (batch_spec k).2.2.2 _).trans_lt (hK k hk))

end
end ArithmeticShiftLaws
