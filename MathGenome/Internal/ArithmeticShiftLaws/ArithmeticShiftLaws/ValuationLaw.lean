import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseClass
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ValuationLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

private theorem ae_prefix_pos (N : ℕ) (hN : 0 < N) :
    ∀ᵐ n ∂(uniformPrefix N hN : Measure ℕ), 0 < n := by
  change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N), 0 < n
  exact ProbabilityTheory.ae_cond_of_forall_mem MeasurableSet.of_discrete fun n hn => hn.1

theorem prefix_dvd_probability (N : ℕ) (hN : 0 < N) (d : ℕ) :
    (uniformPrefix N hN : Measure ℕ).real {n | d ∣ n} =
      ((N / d : ℕ) : ℝ) / (N : ℝ) := by
  have he := integral_indicator_const (μ := (uniformPrefix N hN : Measure ℕ))
    (s := {n : ℕ | d ∣ n}) (1 : ℝ) MeasurableSet.of_discrete
  simp only [smul_eq_mul, mul_one] at he
  rw [← he]
  rw [← prefixAverage_eq_integral]
  have hs : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  simp only [prefixAverage, CoreSpec.prefixAverage, hs, Set.indicator, Set.mem_ofPred_eq,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.Ioc_filter_dvd_card_eq_div]

private theorem prefix_dvd_probability_le (N : ℕ) (hN : 0 < N) (d : ℕ) :
    (uniformPrefix N hN : Measure ℕ).real {n | d ∣ n} ≤ (d : ℝ)⁻¹ := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [prefix_dvd_probability, div_le_iff₀ hNR, mul_comm, ← div_eq_mul_inv]
  exact Nat.cast_div_le

theorem prime_pow_dvd_probability_le (N : ℕ) (hN : 0 < N) (p k : ℕ) (_hp : p.Prime) :
    (uniformPrefix N hN : Measure ℕ).real {n | p ^ k ∣ n} ≤ ((p : ℝ) ^ k)⁻¹ := by
  simpa only [Nat.cast_pow] using prefix_dvd_probability_le N hN (p ^ k)

private theorem prime_powers_dvd_iff {Q : Finset ℕ} (hQ : IsPrimeSet Q) (k : ℕ → ℕ) (n : ℕ) :
    (∏ p ∈ Q, p ^ k p) ∣ n ↔ ∀ p ∈ Q, p ^ k p ∣ n := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    have hp' := hQ p (mem_insert_self p Q)
    have hQ' : IsPrimeSet Q := fun q hq => hQ q (mem_insert_of_mem hq)
    rw [prod_insert hp, forall_mem_insert, ← ih hQ']
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨h₁, h₂⟩
      have hc : (p ^ k p).Coprime (∏ q ∈ Q, q ^ k q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          Nat.coprime_pow_primes _ _ hp' (hQ' q hq) (fun e => hp (e ▸ hq))
      exact hc.mul_dvd_of_dvd_of_dvd h₁ h₂

theorem prime_powers_dvd_probability_le (N : ℕ) (hN : 0 < N) (Q : Finset ℕ)
    (hQ : IsPrimeSet Q) (k : ℕ → ℕ) :
    (uniformPrefix N hN : Measure ℕ).real {n | ∀ p ∈ Q, p ^ k p ∣ n} ≤
      ∏ p ∈ Q, ((p : ℝ) ^ k p)⁻¹ := by
  simp_rw [← prime_powers_dvd_iff hQ k]
  simpa only [Nat.cast_prod, Nat.cast_pow, Finset.prod_inv_distrib] using
    prefix_dvd_probability_le N hN (∏ p ∈ Q, p ^ k p)

private theorem prefix_dvd_probability_tendsto (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (d : ℕ) (hd : 0 < d) :
    Tendsto (fun j => (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real {n | d ∣ n})
      atTop (𝓝 (d : ℝ)⁻¹) := by
  have hlim : Tendsto (fun j => (d : ℝ)⁻¹ - ((N j : ℕ) : ℝ)⁻¹) atTop (𝓝 (d : ℝ)⁻¹) := by
    simpa only [sub_zero, Function.comp_apply] using
      tendsto_const_nhds.sub ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hN.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun j => ?_) (fun j => prefix_dvd_probability_le (N j) (hN.1 j) d)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hNj : (0 : ℝ) < N j := by exact_mod_cast hN.1 j
  have hround : (N j : ℝ) / d ≤ ((N j / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hD).2
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N j / d)) |>.le
  rw [prefix_dvd_probability, le_div_iff₀ hNj, sub_mul, inv_mul_cancel₀ hNj.ne',
    mul_comm, ← div_eq_mul_inv]
  linarith

private def valuationEvent (Q : Finset ℕ) (k : ℕ → ℕ) (d : ℕ) : Set ℕ :=
  {n | d ∣ n ∧ ∀ p ∈ Q, primeExponent p n = k p}

private theorem valuationEvent_insert (N : ℕ) (hN : 0 < N) {Q : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (k : ℕ → ℕ) {d : ℕ} (hdp : d.Coprime p) :
    (uniformPrefix N hN : Measure ℕ).real (valuationEvent (insert p Q) k d) =
      (uniformPrefix N hN : Measure ℕ).real (valuationEvent Q k (d * p ^ k p)) -
      (uniformPrefix N hN : Measure ℕ).real (valuationEvent Q k (d * p ^ (k p + 1))) := by
  let A := valuationEvent Q k (d * p ^ k p)
  let B := valuationEvent Q k (d * p ^ (k p + 1))
  have hBA : B ⊆ A := fun n hn =>
    ⟨(mul_dvd_mul_left d (pow_dvd_pow p (Nat.le_succ (k p)))).trans hn.1, hn.2⟩
  rw [← measureReal_sdiff hBA MeasurableSet.of_discrete]
  apply measureReal_congr
  filter_upwards [ae_prefix_pos N hN] with n hn
  apply propext
  change (d ∣ n ∧ ∀ q ∈ insert p Q, primeExponent q n = k q) ↔
    (((d * p ^ k p) ∣ n) ∧ ∀ q ∈ Q, primeExponent q n = k q) ∧
      ¬ (((d * p ^ (k p + 1)) ∣ n) ∧ ∀ q ∈ Q, primeExponent q n = k q)
  have hmul (l : ℕ) : d * p ^ l ∣ n ↔ d ∣ n ∧ l ≤ primeExponent p n := by
    rw [show primeExponent p n = n.factorization p from rfl, ← hp.pow_dvd_iff_le_factorization hn.ne']
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => (hdp.pow_right l).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [forall_mem_insert, hmul]
  constructor
  · rintro ⟨hd, he, hQ⟩
    exact ⟨⟨⟨hd, he.ge⟩, hQ⟩, fun h => by omega⟩
  · rintro ⟨⟨⟨hd, hle⟩, hQ⟩, hnot⟩
    have hlt : ¬ k p + 1 ≤ primeExponent p n := fun h => hnot ⟨⟨hd, h⟩, hQ⟩
    exact ⟨hd, by omega, hQ⟩

/-- Adding a prime subtracts two divisibility events with consecutive powers of that prime. -/
private theorem valuationEvent_tendsto (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (Q : Finset ℕ) (hQ : IsPrimeSet Q) (k : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (hc : ∀ p ∈ Q, d.Coprime p) :
    Tendsto (fun j => (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real (valuationEvent Q k d))
      atTop (𝓝 ((d : ℝ)⁻¹ * ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k p)⁻¹)) := by
  induction Q using Finset.induction_on generalizing d with
  | empty => simpa [valuationEvent] using prefix_dvd_probability_tendsto N hN d hd
  | @insert p Q hpQ ih =>
    have hp := hQ p (mem_insert_self p Q)
    have hQ' : IsPrimeSet Q := fun q hq => hQ q (mem_insert_of_mem hq)
    have hi (l : ℕ) (q : ℕ) (hq : q ∈ Q) : (d * p ^ l).Coprime q :=
      (hc q (mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hQ' q hq)).2 (fun e => hpQ (e ▸ hq))).pow_left l)
    have ht := (ih hQ' (d * p ^ k p) (Nat.mul_pos hd (pow_pos hp.pos _)) (hi _)).sub
      (ih hQ' (d * p ^ (k p + 1)) (Nat.mul_pos hd (pow_pos hp.pos _)) (hi _))
    convert (ht.congr fun j => (valuationEvent_insert (N j) (hN.1 j) hp k
      (hc p (mem_insert_self p Q))).symm) using 2
    push_cast
    rw [prod_insert hpQ, pow_succ]
    simp only [mul_inv_rev]
    ring

theorem prime_exponents_probability_tendsto :
    ValuationLawSpec.prime_exponents_probability_tendstoStatement := by
  intro N hN Q hQ k
  simpa [valuationEvent] using valuationEvent_tendsto N hN Q hQ k 1 Nat.one_pos
    (fun p _ => Nat.coprime_one_left p)

theorem exact_one_probability_tendsto : ValuationLawSpec.exact_one_probability_tendstoStatement := by
  intro N hN Q hQ
  convert prime_exponents_probability_tendsto N hN Q hQ (fun _ => 1) using 2
  apply prod_congr rfl
  intro p hp
  rw [pow_one, pow_two, mul_inv_rev]
  ring

theorem prime_part_tight : ValuationLawSpec.prime_part_tightStatement := by
  intro N hN Q hQ ε hε
  have ht : Tendsto (fun k : ℕ => (Q.card : ℝ) * ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)).const_mul (Q.card : ℝ)
  obtain ⟨k, hk⟩ := (eventually_atTop.1 (ht.eventually_lt_const hε))
  refine ⟨((∏ p ∈ Q, p ^ k : ℕ) : ℝ), fun j => ?_⟩
  let μ : Measure ℕ := uniformPrefix (N j) (hN.1 j)
  change μ _ < ENNReal.ofReal ε
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hε.le]
  change μ.real _ < ε
  let A (p : ℕ) : Set ℕ := {n | p ^ k ∣ n}
  have hsub : {n | ((∏ p ∈ Q, p ^ k : ℕ) : ℝ) < ‖(primePart Q n : ℝ)‖} ⊆
      ⋃ p ∈ Q, A p := by
    intro n h
    by_contra hout
    have hle (p : ℕ) (hp : p ∈ Q) : primeExponent p n ≤ k := by
      have hnd : ¬ p ^ k ∣ n := fun hd =>
        hout (Set.mem_iUnion₂.mpr ⟨p, hp, hd⟩)
      have hn : n ≠ 0 := fun hzero => hnd (hzero ▸ dvd_zero _)
      exact (Nat.lt_of_not_ge (((hQ p hp).pow_dvd_iff_le_factorization hn).not.mp hnd)).le
    have hb : primePart Q n ≤ ∏ p ∈ Q, p ^ k :=
      Nat.le_of_dvd (prod_pos fun p hp => pow_pos (hQ p hp).pos _)
        (prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hle p hp))
    change ((∏ p ∈ Q, p ^ k : ℕ) : ℝ) < ‖(primePart Q n : ℝ)‖ at h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    exact h.not_ge (by exact_mod_cast hb)
  calc
    _ ≤ μ.real (⋃ p ∈ Q, A p) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ p ∈ Q, μ.real (A p) := measureReal_biUnion_finset_le Q A
    _ ≤ ∑ _p ∈ Q, ((2 : ℝ)⁻¹) ^ k := by
      apply sum_le_sum
      intro p hp
      refine (prime_pow_dvd_probability_le (N j) (hN.1 j) p k (hQ p hp)).trans ?_
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by
        exact_mod_cast (hQ p hp).two_le)) _
    _ < ε := by simpa using hk k le_rfl

theorem prime_exponents_probability_le :
    ValuationLawSpec.prime_exponents_probability_leStatement := by
  intro N hN Q hQ k
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (prime_powers_dvd_probability_le N hN Q hQ k)
  filter_upwards [ae_prefix_pos N hN] with n hn he p hp
  exact ((hQ p hp).pow_dvd_iff_le_factorization hn.ne').mpr (he p hp).ge

private theorem probabilityMeasure_tendsto_of_singleton {X : Type*} [Countable X]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : ∀ x : X, Tendsto (fun j => (μ j : Measure X) {x}) atTop (𝓝 ((ν : Measure X) {x}))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G _
  have hsum := tsum_measure_preimage_singleton (μ := (ν : Measure X)) (f := id)
    (Set.to_countable G) (fun x _ => measurableSet_singleton x)
  simp only [Set.preimage_id_eq, id_eq] at hsum
  rw [← hsum, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hfin (m : Measure X) :
      ∑ x ∈ S, m {((x : G) : X)} = m (S.image Subtype.val : Finset X) := by
    rw [← sum_measure_singleton]
    exact (sum_image (f := fun x => m {x}) (fun _ _ _ _ e => Subtype.ext e)).symm
  have hlim := tendsto_finsetSum S (fun x _ => h (x : X))
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (.of_forall fun j => ?_)
  rw [hfin]
  exact measure_mono (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property)

open ValuationLawSpec in
theorem prime_exponents_law_tendsto : prime_exponents_law_tendstoStatement := by
  intro N hN Q hQ
  classical
  let f (n : ℕ) (p : Q) := primeExponent p n
  let μ (j : ℕ) := (uniformPrefix (N j) (hN.1 j)).map f
  let m (p : Q) := ProbabilityTheory.geometricMeasure (valuationParameter (hQ p p.property))
  let ν : ProbabilityMeasure (Q → ℕ) := ⟨Measure.pi m, inferInstance⟩
  change Tendsto μ atTop (𝓝 ν)
  apply probabilityMeasure_tendsto_of_singleton
  intro a
  let k (p : ℕ) := if hp : p ∈ Q then a ⟨p, hp⟩ else 0
  have hpre : f ⁻¹' {a} = {n | ∀ p ∈ Q, primeExponent p n = k p} := by
    ext n
    change f n = a ↔ _
    constructor
    · intro e p hp
      simpa [f, k, hp] using congrFun e ⟨p, hp⟩
    · intro he
      funext p
      simpa [f, k, p.property] using he p p.property
  have hm (p : Q) : (m p).real {a p} =
      (1 - (p.val : ℝ)⁻¹) * ((p.val : ℝ) ^ k p)⁻¹ := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast (hQ p p.property).one_lt
    have hparam : valuationParameter (hQ p p.property) ≠ 0 := by
      intro hzero
      have hpos : 0 < 1 - (p.val : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
      exact hpos.ne' (congrArg Subtype.val hzero)
    change (ProbabilityTheory.geometricMeasure (valuationParameter (hQ p p.property))).real
      {a p} = _
    rw [ProbabilityTheory.geometricMeasure_real_singleton hparam]
    change (1 - (1 - (p.val : ℝ)⁻¹)) ^ a p * (1 - (p.val : ℝ)⁻¹) = _
    rw [sub_sub_cancel]
    simp [k, p.property, inv_pow, mul_comm]
  have hν : (ν : Measure (Q → ℕ)).real {a} =
      ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k p)⁻¹ := by
    change (Measure.pi m {a}).toReal = _
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    change (∏ p : Q, (m p).real {a p}) = _
    simp only [hm]
    exact Finset.prod_coe_sort Q (fun p : ℕ => (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k p)⁻¹)
  have ht := prime_exponents_probability_tendsto N hN Q hQ k
  rw [← hν] at ht
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ofReal_measureReal] at ht'
  refine ht'.congr' ?_
  filter_upwards with j
  rw [ofReal_measureReal]
  exact ((uniformPrefix (N j) (hN.1 j)).map_apply'
    (measurable_of_countable f).aemeasurable (measurableSet_singleton a)).trans (congrArg _ hpre) |>.symm

end ArithmeticShiftLaws
