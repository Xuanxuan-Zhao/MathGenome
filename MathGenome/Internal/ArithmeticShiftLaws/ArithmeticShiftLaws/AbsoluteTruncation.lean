import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AbsoluteTruncation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

private theorem small_finite_tails {w : ℕ → ℝ} (hw : Summable w)
    (hn : ∀ n, 0 ≤ w n) {η : ℝ} (hη : 0 < η) :
    ∃ y : ℕ, ∀ t : Finset ℕ, (∀ n ∈ t, y < n) → ∑ n ∈ t, w n < η := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hw η hη
  refine ⟨s.sup id, fun t ht => ?_⟩
  have hd : Disjoint t s := disjoint_left.mpr fun n hnt hns =>
    (ht n hnt).not_ge (le_sup (f := id) hns)
  simpa only [Real.norm_of_nonneg (sum_nonneg fun n _ => hn n)] using hs t hd

private def primeWeight (J : ℕ → ℂ) : ℕ → ℝ :=
  {p : ℕ | p.Prime}.indicator (fun p => min 1 ‖J p‖ / (p : ℝ))

private theorem primeWeight_nonneg (J : ℕ → ℂ) (p : ℕ) : 0 ≤ primeWeight J p := by
  unfold primeWeight
  apply Set.indicator_nonneg
  intro q _
  exact div_nonneg (le_min (by norm_num) (norm_nonneg _)) (Nat.cast_nonneg q)

private theorem summable_primeWeight {J : ℕ → ℂ} (hJ : PrimeTailCriterion J) :
    Summable (primeWeight J) :=
  summable_subtype_iff_indicator.mp hJ

private def divisorWeight (J : ℕ → ℂ) (d : ℕ) : ℝ :=
  ‖J d‖ / (d : ℝ)

private theorem divisorWeight_nonneg (J : ℕ → ℂ) (d : ℕ) : 0 ≤ divisorWeight J d := by
  unfold divisorWeight
  positivity

private theorem squarefree_divisorWeight {J : ℕ → ℂ} (hJ : IsMultiplicative J)
    {b : ℕ} (hb : Squarefree b) (hsmall : ∀ p ∈ b.primeFactors, ‖J p‖ ≤ 1) :
    divisorWeight J b = ∏ p ∈ b.primeFactors, primeWeight J p := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hjprod : J b = ∏ p ∈ b.primeFactors, J p := by
    have h := primePowerProduct_unique ∅ (fun p k => J (p ^ k)) J hJ.1
      (fun m n hm hn _ _ hmn => hJ.2 m n hm hn hmn) (fun _ _ _ _ _ => rfl)
      b hbpos (by simp [Avoids, CoreSpec.Avoids])
    simp only [primePowerProduct, PrimePartsSpec.primePowerProduct, notMem_empty, not_false_eq_true, filter_true] at h
    refine h.trans (prod_congr rfl fun p hp => ?_)
    rw [show CoreSpec.primeExponent p b = 1 from
      Nat.factorization_eq_one_of_squarefree hb
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), pow_one]
  unfold divisorWeight
  have hcast : (b : ℝ) = ∏ p ∈ b.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
  rw [hjprod, norm_prod, hcast, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp [primeWeight, Nat.prime_of_mem_primeFactors hp, min_eq_right (hsmall p hp)]

private def GoodDivisor (J : ℕ → ℂ) (Q : Finset ℕ) (B d : ℕ) : Prop :=
  0 < d ∧ primePart Q d ≤ B ∧ Squarefree (primeFreePart Q d) ∧
    ∀ p ∈ (primeFreePart Q d).primeFactors, ‖J p‖ ≤ 1

private theorem summable_goodDivisorWeight {J : ℕ → ℂ} (hJ : IsMultiplicative J)
    (hc : PrimeTailCriterion J) {Q : Finset ℕ} (hQ : IsPrimeSet Q) (B : ℕ) :
    Summable ({d | GoodDivisor J Q B d}.indicator (divisorWeight J)) := by
  rw [← summable_subtype_iff_indicator]
  -- A good divisor is determined by its bounded part and the primes in its squarefree part.
  let f (d : {d | GoodDivisor J Q B d}) : Fin (B + 1) × Finset ℕ :=
    (⟨primePart Q d, Nat.lt_succ_of_le d.property.2.1⟩, (primeFreePart Q d).primeFactors)
  have hf : Function.Injective f := by
    intro d e he
    have ha := congrArg (fun x : Fin (B + 1) × Finset ℕ => (x.1 : ℕ)) he
    have hb := congrArg (fun x : Fin (B + 1) × Finset ℕ => ∏ p ∈ x.2, p) he
    change primePart Q d = primePart Q e at ha
    change (∏ p ∈ (primeFreePart Q d).primeFactors, p) =
      ∏ p ∈ (primeFreePart Q e).primeFactors, p at hb
    rw [Nat.prod_primeFactors_of_squarefree d.property.2.2.1,
      Nat.prod_primeFactors_of_squarefree e.property.2.2.1] at hb
    apply Subtype.ext
    rw [← (primeParts_spec Q d hQ d.property.1).2.2.2.2.2,
      ← (primeParts_spec Q e hQ e.property.1).2.2.2.2.2, ha, hb]
  let W (s : Finset ℕ) : ℝ := ∏ p ∈ s, primeWeight J p
  have hprod : Summable W := summable_finsetProd_of_summable_nonneg (primeWeight_nonneg J)
    (summable_primeWeight hc)
  let F (x : Fin (B + 1) × Finset ℕ) : ℝ := divisorWeight J x.1 * W x.2
  have hF : ∀ x, 0 ≤ F x := fun x => mul_nonneg (divisorWeight_nonneg J x.1)
    (prod_nonneg fun p _ => primeWeight_nonneg J p)
  have hsum : Summable F := by
    refine (summable_prod_of_nonneg hF).mpr ⟨?_, Summable.of_finite⟩
    intro a
    exact hprod.mul_left (divisorWeight J a)
  refine (hsum.comp_injective hf).congr fun d => ?_
  obtain ⟨ha, hb, _, _, hab, he⟩ := primeParts_spec Q d hQ d.property.1
  change divisorWeight J (primePart Q d) *
    (∏ p ∈ (primeFreePart Q d).primeFactors, primeWeight J p) = divisorWeight J d
  rw [← squarefree_divisorWeight hJ d.property.2.2.1 d.property.2.2.2]
  conv_rhs => rw [← he]
  simp only [divisorWeight, hJ.2 _ _ ha hb hab, norm_mul, Nat.cast_mul]
  exact (mul_div_mul_comm _ _ _ _).symm

private theorem goodDivisor_of_dvd {J : ℕ → ℂ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    {B n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hB : primePart Q n ≤ B)
    (hsq : ∀ p : ℕ, p.Prime → p ∉ Q → ¬ p ^ 2 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∉ Q → p ∣ n → ‖J p‖ ≤ 1) :
    GoodDivisor J Q B d := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hz
    have hkzero := Nat.eq_zero_of_le_zero hz
    simp [hk, hkzero] at hn
  have hpart : primePart Q d ∣ primePart Q n :=
    ⟨primePart Q k, by rw [hk, (primeParts_mul Q d k hQ hdpos hkpos).1]⟩
  have hfree : primeFreePart Q d ∣ n := by
    refine dvd_trans ?_ (show d ∣ n from ⟨k, hk⟩)
    exact ⟨primePart Q d, (primeParts_spec Q d hQ hdpos).2.2.2.2.2.symm.trans
      (Nat.mul_comm _ _)⟩
  have havoids := (primeParts_spec Q d hQ hdpos).2.2.2.1
  refine ⟨hdpos, (Nat.le_of_dvd (primeParts_spec Q n hQ hn).1 hpart).trans hB, ?_, ?_⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpd
    have hpdiv : p ∣ primeFreePart Q d := dvd_trans (dvd_mul_right p p) hpd
    exact hsq p hp (fun hpQ => havoids p hpQ hpdiv) (by
      simpa only [pow_two] using dvd_trans hpd hfree)
  · intro p hp
    have hpdiv := Nat.dvd_of_mem_primeFactors hp
    exact hsmall p (Nat.prime_of_mem_primeFactors hp) (fun hpQ => havoids p hpQ hpdiv)
      (dvd_trans hpdiv hfree)

private theorem uniform_prime_part_bound (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∀ N (hN : 0 < N),
      (uniformPrefix N hN : Measure ℕ).real {n | B < primePart Q n} < η := by
  let L (j : ℕ) := j + 1
  have hL : IsCutoffSequence L := ⟨fun _ => Nat.succ_pos _, tendsto_add_atTop_nat 1⟩
  obtain ⟨K, hK⟩ := prime_part_tight L hL Q hQ η hη
  obtain ⟨B, hB⟩ := exists_nat_ge K
  refine ⟨B, fun N hN => ?_⟩
  have he : L (N - 1) = N := by dsimp [L]; omega
  have hprob (j : ℕ) :
      (uniformPrefix (L j) (hL.1 j) : Measure ℕ).real
        {n | K < ‖(primePart Q n : ℝ)‖} < η := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hη.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hK j)
  have hprobN := hprob (N - 1)
  simp only [he] at hprobN
  apply lt_of_le_of_lt (measureReal_mono ?_) hprobN
  intro n hn
  change B < primePart Q n at hn
  change K < ‖(primePart Q n : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hB.trans_lt (by exact_mod_cast hn)

private theorem finite_divisor_tail_probability_le (N : ℕ) (hN : 0 < N)
    (J : ℕ → ℂ) (s : Finset ℕ) {ε : ℝ} :
    ε * (uniformPrefix N hN : Measure ℕ).real
      {n | ε < ∑ d ∈ s, ({m : ℕ | d ∣ m}.indicator (fun _ => ‖J d‖)) n} ≤
        ∑ d ∈ s, divisorWeight J d := by
  let μ : Measure ℕ := uniformPrefix N hN
  let A (d : ℕ) : Set ℕ := {m | d ∣ m}
  let F (d : ℕ) : ℕ → ℝ := (A d).indicator (fun _ => ‖J d‖)
  let E : Set ℕ := {n | ε < ∑ d ∈ s, F d n}
  change ε * μ.real E ≤ _
  have hF (d : ℕ) : Integrable (F d) μ :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  have hpoint : ∀ n, E.indicator (fun _ => ε) n ≤ ∑ d ∈ s, F d n := by
    intro n
    by_cases hn : n ∈ E
    · rw [Set.indicator_of_mem hn]
      exact hn.le
    · rw [Set.indicator_of_notMem hn]
      exact sum_nonneg fun d _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  calc
    ε * μ.real E = ∫ n, E.indicator (fun _ => ε) n ∂μ := by
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
    _ ≤ ∫ n, ∑ d ∈ s, F d n ∂μ :=
      integral_mono ((integrable_const _).indicator MeasurableSet.of_discrete)
        (integrable_finsetSum _ fun d _ => hF d) hpoint
    _ = ∑ d ∈ s, μ.real (A d) * ‖J d‖ := by
      rw [integral_finsetSum _ (fun d _ => hF d)]
      exact sum_congr rfl fun d _ => integral_indicator_const _ MeasurableSet.of_discrete
    _ ≤ ∑ d ∈ s, divisorWeight J d := by
      apply sum_le_sum
      intro d _
      rw [divisorWeight, div_eq_inv_mul]
      have hprob : μ.real (A d) ≤ (d : ℝ)⁻¹ := by
        rw [show μ.real (A d) = _ from prefix_dvd_probability N hN d,
          div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN), mul_comm, ← div_eq_mul_inv]
        exact Nat.cast_div_le
      exact mul_le_mul_of_nonneg_right hprob (norm_nonneg _)

theorem absolute_divisor_tail_uniform :
    AbsoluteTruncationSpec.absolute_divisor_tail_uniformStatement := by
  classical
  intro J hJ hc ε hε δ hδ
  let η : ℝ := δ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hsqsum : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) := by
    exact Real.summable_nat_pow_inv.mpr (by decide)
  obtain ⟨y₁, hy₁⟩ := small_finite_tails hsqsum (fun _ => by positivity) hη
  obtain ⟨y₂, hy₂⟩ := small_finite_tails (summable_primeWeight hc)
    (primeWeight_nonneg J) hη
  let y := max y₁ y₂
  let Q := (range (y + 1)).filter Nat.Prime
  have hQ : IsPrimeSet Q := fun _ hp => (mem_filter.mp hp).2
  obtain ⟨B, hB⟩ := uniform_prime_part_bound Q hQ hη
  let w := {d | GoodDivisor J Q B d}.indicator (divisorWeight J)
  have hw : ∀ d, 0 ≤ w d := fun d => Set.indicator_nonneg
    (fun a _ => divisorWeight_nonneg J a) d
  obtain ⟨D₀, hD₀⟩ := small_finite_tails (summable_goodDivisorWeight hJ hc hQ B)
    hw (mul_pos hε hη)
  refine ⟨D₀, fun D hD N hN => ?_⟩
  let μ : Measure ℕ := uniformPrefix N hN
  rw [TailCriteriaSpec.prefixEventProbability, dite_eq_left hN]
  change μ.real {n | ε < absoluteDivisorTail J D n} < δ
  -- Only primes up to N can divide a positive sample from the prefix.
  let P := (range (N + 1)).filter fun p => y < p ∧ p.Prime
  let P' := P.filter fun p => 1 < ‖J p‖
  let E₁ : Set ℕ := ⋃ p ∈ P, {n | p ^ 2 ∣ n}
  let E₂ : Set ℕ := ⋃ p ∈ P', {n | p ∣ n}
  let E₃ : Set ℕ := {n | B < primePart Q n}
  let s := (range (N + 1)).filter fun d => D < d ∧ GoodDivisor J Q B d
  let E₄ : Set ℕ :=
    {n | ε < ∑ d ∈ s, ({m : ℕ | d ∣ m}.indicator (fun _ => ‖J d‖)) n}
  have hE₁ : μ.real E₁ < η := by
    refine (measureReal_biUnion_finset_le P (fun p => {n | p ^ 2 ∣ n})).trans_lt ?_
    refine (sum_le_sum fun p hp => prime_pow_dvd_probability_le N hN p 2
      (mem_filter.mp hp).2.2).trans_lt (hy₁ P fun p hp => ?_)
    exact (le_max_left y₁ y₂).trans_lt (mem_filter.mp hp).2.1
  have hE₂ : μ.real E₂ < η := by
    refine (measureReal_biUnion_finset_le P' (fun p => {n | p ∣ n})).trans_lt ?_
    refine (sum_le_sum (g := primeWeight J) fun p hp => ?_).trans_lt
      (hy₂ P' fun p hp => (le_max_right y₁ y₂).trans_lt
        (mem_filter.mp (mem_filter.mp hp).1).2.1)
    have hprime := (mem_filter.mp (mem_filter.mp hp).1).2.2
    have hlarge := (mem_filter.mp hp).2
    have hwprime : primeWeight J p = (p : ℝ)⁻¹ := by
      simp [primeWeight, hprime, min_eq_left hlarge.le, one_div]
    rw [hwprime]
    simpa only [pow_one] using (prime_pow_dvd_probability_le N hN p 1 hprime)
  have hE₃ : μ.real E₃ < η := hB N hN
  have hE₄ : μ.real E₄ < η := by
    have htail := hD₀ s fun d hd => hD.trans_lt (mem_filter.mp hd).2.1
    have hsum : ∑ d ∈ s, divisorWeight J d = ∑ d ∈ s, w d := by
      refine sum_congr rfl fun d hd => ?_
      have hgood : d ∈ {d | GoodDivisor J Q B d} := (mem_filter.mp hd).2.2
      exact (Set.indicator_of_mem hgood (divisorWeight J)).symm
    apply lt_of_mul_lt_mul_left _ hε.le
    exact (finite_divisor_tail_probability_le (ε := ε) N hN J s).trans_lt (hsum ▸ htail)
  have hae : ∀ᵐ n ∂μ, n ∈ Set.Icc 1 N := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N), n ∈ Set.Icc 1 N
    exact ProbabilityTheory.ae_cond_of_forall_mem MeasurableSet.of_discrete fun _ hn => hn
  have hcover : ∀ᵐ n ∂μ, n ∈ {n | ε < absoluteDivisorTail J D n} →
      n ∈ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    filter_upwards [hae] with n hn htail
    by_contra hbad
    have hnot₁ : n ∉ E₁ := fun h => hbad (Or.inl (Or.inl h))
    have hnot₂ : n ∉ E₂ := fun h => hbad (Or.inl (Or.inr h))
    have hnot₃ : n ∉ E₃ := fun h => hbad (Or.inr (Or.inl h))
    have hnpos : 0 < n := hn.1
    have hmemP (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) (hpd : p ∣ n) : p ∈ P := by
      have hple := (Nat.le_of_dvd hnpos hpd).trans hn.2
      have hpy : y < p := by
        by_contra! hy
        exact hpQ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy), hp⟩)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hple), hpy, hp⟩
    have hsq (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) (hpd : p ^ 2 ∣ n) : False :=
      hnot₁ (Set.mem_iUnion₂.mpr ⟨p, hmemP p hp hpQ (dvd_trans
        (by simpa only [pow_one] using pow_dvd_pow p (by decide : 1 ≤ 2)) hpd), hpd⟩)
    have hsmall (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) (hpd : p ∣ n) : ‖J p‖ ≤ 1 := by
      by_contra! hlarge
      exact hnot₂ (Set.mem_iUnion₂.mpr ⟨p, mem_filter.mpr ⟨hmemP p hp hpQ hpd, hlarge⟩, hpd⟩)
    have hsub : n.divisors.filter (D < ·) ⊆ s := by
      intro d hd
      obtain ⟨hdv, hdD⟩ := mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdv).1
      have hdN := (Nat.le_of_dvd hnpos hdn).trans hn.2
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdN), hdD,
        goodDivisor_of_dvd hQ hnpos hdn (le_of_not_gt hnot₃) hsq hsmall⟩
    apply hbad
    right
    right
    refine lt_of_lt_of_le htail ?_
    calc
      absoluteDivisorTail J D n =
          ∑ d ∈ n.divisors.filter (D < ·),
            ({m : ℕ | d ∣ m}.indicator (fun _ => ‖J d‖)) n := by
        refine sum_congr rfl fun d hd => ?_
        have hdiv : n ∈ {m | d ∣ m} := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        exact (Set.indicator_of_mem hdiv (fun _ => ‖J d‖)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  calc
    _ ≤ μ.real ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)
    _ ≤ (μ.real E₁ + μ.real E₂) + (μ.real E₃ + μ.real E₄) :=
      (measureReal_union_le _ _).trans (add_le_add
        (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ < δ := by dsimp [η] at hE₁ hE₂ hE₃ hE₄; linarith

theorem absolute_tail_negligible : AbsoluteTruncationSpec.absolute_tail_negligibleStatement := by
  intro J hJ hc ε hε
  change Tendsto (fun D : ℕ => limsup
    (fun N : ℕ => prefixEventProbability N {n | ε < absoluteDivisorTail J D n}) atTop)
    atTop (𝓝 0)
  let u (D N : ℕ) := prefixEventProbability N {n | ε < absoluteDivisorTail J D n}
  have hnonneg (D N : ℕ) : 0 ≤ u D N := prefixEventProbability_nonneg _ _
  have hle (D N : ℕ) : u D N ≤ 1 := prefixEventProbability_le_one _ _
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨D₀, hD₀⟩ := absolute_divisor_tail_uniform J hJ hc ε hε (δ / 2) (by positivity)
  filter_upwards [eventually_ge_atTop D₀] with D hD
  have hlo : 0 ≤ limsup (u D) atTop :=
    le_limsup_of_le (f := atTop) (u := u D)
      ⟨1, eventually_map.mpr (Eventually.of_forall (hle D))⟩ fun b hb =>
      let ⟨N, hN⟩ := hb.exists
      (hnonneg D N).trans hN
  have hhi : limsup (u D) atTop ≤ δ / 2 := by
    apply limsup_le_of_le (f := atTop) (u := u D)
      (isCoboundedUnder_le_of_le atTop (hnonneg D))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (hD₀ D hD N hN).le
  change dist (limsup (u D) atTop) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  exact hhi.trans_lt (by linarith)

theorem signed_divisor_tail_uniform :
    AbsoluteTruncationSpec.signed_divisor_tail_uniformStatement := by
  intro J hJ hc ε hε δ hδ
  obtain ⟨D₀, hD₀⟩ := absolute_divisor_tail_uniform J hJ hc ε hε δ hδ
  refine ⟨D₀, fun D hD N hN => lt_of_le_of_lt (prefixEventProbability_mono N ?_)
    (hD₀ D hD N hN)⟩
  rintro n ⟨f, hf, herr⟩
  exact herr.trans_le (norm_truncationError_le_absoluteDivisorTail J f D n hf)

end
end ArithmeticShiftLaws
