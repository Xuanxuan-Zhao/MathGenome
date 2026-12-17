import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteLabelQueries
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalLabels
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.FiniteLabelQueries

open FiniteLabelQueriesSpec

noncomputable section

private theorem avoids_one {Q : Finset ℕ} (hQ : IsPrimeSet Q) : Avoids 1 Q :=
  fun p hp => (hQ p hp).not_dvd_one

private theorem supported_one (P : Finset ℕ) : SupportedOnPrimes 1 P :=
  fun _ hp hd => (hp.not_dvd_one hd).elim

private theorem prime_dvd_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ q) : p = q :=
  ((hq.dvd_iff_eq hp.ne_one).mp hd).symm

private theorem supported_pow {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (k : ℕ) : SupportedOnPrimes (p ^ k) P := by
  intro r hr hd
  rwa [prime_dvd_prime_eq hr hp (hr.dvd_of_dvd_pow hd)]

private theorem supported_prime_iff {P : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    SupportedOnPrimes p P ↔ p ∈ P :=
  ⟨fun h => h p hp dvd_rfl, fun h _ hr hd => (prime_dvd_prime_eq hr hp hd).symm ▸ h⟩

private theorem prime_outside (S : Finset ℕ) : ∃ p : ℕ, p.Prime ∧ p ∉ S := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  exact ⟨p, hprime, fun hmem => (Nat.not_succ_le_self _)
    (hp.trans (Finset.le_sup (f := id) hmem))⟩

private theorem avoids_prime {p : ℕ} {Q : Finset ℕ} (hp : p.Prime) (hpQ : p ∉ Q)
    (hQ : IsPrimeSet Q) : Avoids p Q :=
  fun r hr hd => hpQ (prime_dvd_prime_eq (hQ r hr) hp hd ▸ hr)

private theorem constant_complete : IsCompletelyMultiplicative constantMap := by
  constructor
  · rfl
  · intros
    change (1 : ℂ × ℂ) = 1 * 1
    simp

private theorem supported_complete (P : Finset ℕ) :
    IsCompletelyMultiplicative (supportedMap P) := by
  classical
  have hmul (m n : ℕ) :
      SupportedOnPrimes (m * n) P ↔ SupportedOnPrimes m P ∧ SupportedOnPrimes n P := by
    refine ⟨fun h => ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd n),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd m)⟩, ?_⟩
    rintro ⟨hm, hn⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)
  refine ⟨?_, fun m n _ _ => ?_⟩
  · change supportedMap P 1 = (1, 1)
    simp [supportedMap, supported_one]
  · by_cases hm : SupportedOnPrimes m P <;> by_cases hn : SupportedOnPrimes n P <;>
      simp [supportedMap, hmul, hm, hn]

private theorem avoidsPrime_complete {q : ℕ} (hq : q.Prime) :
    IsCompletelyMultiplicative (avoidsPrimeMap q) := by
  refine ⟨?_, fun m n _ _ => ?_⟩
  · change avoidsPrimeMap q 1 = (1, 1)
    simp [avoidsPrimeMap, hq.not_dvd_one]
  · by_cases hm : q ∣ m <;> by_cases hn : q ∣ n <;>
      simp [avoidsPrimeMap, hq.dvd_mul, hm, hn]

private theorem diagonal_mem (z : ℂ × ℂ) :
    z ∈ diagonal.toSubmodule ↔ z.1 = z.2 := by
  change (∃ a : ℂ, (a, a) = z) ↔ z.1 = z.2
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hz
    exact ⟨z.1, Prod.ext rfl hz⟩

private theorem diagonal_ne_top : diagonal.toSubmodule ≠ ⊤ := by
  intro h
  have hm : (1, 0) ∈ diagonal.toSubmodule := by rw [h]; trivial
  exact one_ne_zero ((diagonal_mem _).mp hm)

private theorem value_mem (V : ℕ → ℂ × ℂ) {Q : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (ha : Avoids n Q) : V n ∈ primeAvoidingSpan V Q :=
  Submodule.subset_span ⟨n, hn, ha, rfl⟩

private theorem span_eq_diagonal {V : ℕ → ℂ × ℂ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (hV : ∀ n, 0 < n → Avoids n Q → V n = (1, 1)) :
    primeAvoidingSpan V Q = diagonal.toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, ha, rfl⟩
    rw [hV n hn ha]
    exact (diagonal_mem _).mpr rfl
  · intro z hz
    have h := value_mem V Nat.one_pos (avoids_one hQ)
    rw [hV 1 Nat.one_pos (avoids_one hQ)] at h
    have heq := (diagonal_mem z).mp hz
    have hzpair : z = (z.1, z.1) := Prod.ext rfl heq.symm
    have hm : (z.1, z.1) ∈ primeAvoidingSpan V Q := by
      simpa [Prod.smul_mk] using (primeAvoidingSpan V Q).smul_mem z.1 h
    exact hzpair.symm ▸ hm

private theorem span_eq_top {V : ℕ → ℂ × ℂ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (h1 : V 1 = (1, 1)) {n : ℕ} (hn : 0 < n) (ha : Avoids n Q) (hV : V n = (1, 0)) :
    primeAvoidingSpan V Q = ⊤ := by
  have hone := value_mem V Nat.one_pos (avoids_one hQ)
  have hleft := value_mem V hn ha
  rw [h1] at hone
  rw [hV] at hleft
  have hright : (0, 1) ∈ primeAvoidingSpan V Q := by
    simpa [Prod.sub_def] using (primeAvoidingSpan V Q).sub_mem hone hleft
  apply top_unique
  intro z _
  simpa [Prod.smul_mk, Prod.add_def] using (primeAvoidingSpan V Q).add_mem
    ((primeAvoidingSpan V Q).smul_mem z.1 hleft) ((primeAvoidingSpan V Q).smul_mem z.2 hright)

theorem stableSpans : FiniteLabelQueriesSpec.stableSpans := by
  classical
  refine ⟨constant_complete, fun P hP => ⟨supported_complete P, ?_, ?_⟩⟩
  · intro p hp k _
    simp [constantMap, supportedMap, supported_pow (hP p hp) hp k]
  · have hconst (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
        primeAvoidingSpan constantMap Q = diagonal.toSubmodule :=
      span_eq_diagonal hQ (fun _ _ _ => rfl)
    have hsupp (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
        primeAvoidingSpan (supportedMap P) Q = ⊤ := by
      obtain ⟨p, hp, hout⟩ := prime_outside (P ∪ Q)
      have hpP : p ∉ P := fun h => hout (Finset.mem_union_left _ h)
      have hpQ : p ∉ Q := fun h => hout (Finset.mem_union_right _ h)
      exact span_eq_top hQ (by simp [supportedMap, supported_one]) hp.pos
        (avoids_prime hp hpQ hQ) (by simp [supportedMap, supported_prime_iff hp, hpP])
    intro Q hQ
    exact ⟨⟨hQ, fun R hR _ => (hconst R hR).trans (hconst Q hQ).symm⟩,
      ⟨hQ, fun R hR _ => (hsupp R hR).trans (hsupp Q hQ).symm⟩,
      hconst Q hQ, hsupp Q hQ, diagonal_ne_top⟩

theorem falseCertificate : FiniteLabelQueriesSpec.falseCertificate := by
  intro P Q hP hQ
  obtain ⟨q, hq, hout⟩ := prime_outside (P ∪ Q)
  have hqQ : q ∉ Q := fun h => hout (Finset.mem_union_right _ h)
  have hinsert : IsPrimeSet (insert q Q) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq
    · exact hQ p hp
  have htop : primeAvoidingSpan (avoidsPrimeMap q) Q = ⊤ :=
    span_eq_top hQ (by simp [avoidsPrimeMap, hq.not_dvd_one]) hq.pos
      (avoids_prime hq hqQ hQ) (by simp [avoidsPrimeMap])
  have hdiag : primeAvoidingSpan (avoidsPrimeMap q) (insert q Q) = diagonal.toSubmodule :=
    span_eq_diagonal hinsert (fun n _ ha => by
      simp [avoidsPrimeMap, ha q (Finset.mem_insert_self q Q)])
  refine ⟨q, hq, hout, avoidsPrime_complete hq, ?_, htop, hdiag, ?_⟩
  · intro p hp k _
    have hnd : ¬ q ∣ p ^ k := fun hd =>
      hout (Finset.mem_union_left _ (prime_dvd_prime_eq hq (hP p hp) (hq.dvd_of_dvd_pow hd) ▸ hp))
    simp [constantMap, avoidsPrimeMap, hnd]
  · intro hs
    exact diagonal_ne_top (hdiag.symm.trans
      ((hs.2 _ hinsert (Finset.subset_insert _ _)).trans htop))

private theorem supported_reduced_iff {P : Finset ℕ} (hP : IsPrimeSet P)
    {n : ℕ} (hn : 0 < n) :
    SupportedOnPrimes (primeFreePart P n) P ↔ SupportedOnPrimes n P := by
  obtain ⟨_, _, hs, ha, _, heq⟩ := primeParts_spec P n hP hn
  constructor
  · intro hv p hp hd
    rw [← heq, hp.dvd_mul] at hd
    exact hd.elim (hs p hp) (hv p hp)
  · intro h p hp hd
    apply h p hp
    rw [← heq]
    exact dvd_mul_of_dvd_right hd _

private theorem supported_scalar_prime {P : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    observeSecond (supportedMap P p) = 0 ↔ p ∉ P := by
  classical
  change (if CoreSpec.SupportedOnPrimes p P then (1 : ℂ) else 0) = 0 ↔ p ∉ P
  rw [show CoreSpec.SupportedOnPrimes p P ↔ p ∈ P from supported_prime_iff hp]
  by_cases h : p ∈ P <;> simp [h]

private theorem supported_tail_diverges (P : Finset ℕ) :
    ¬ Summable (LocalLabelsSpec.zeroPrimeWeight (AlgHom.id ℂ ℂ)
      (fun n => observeSecond (supportedMap P n))) := by
  classical
  intro hs
  have heq : LocalLabelsSpec.zeroPrimeWeight (AlgHom.id ℂ ℂ)
      (fun n => observeSecond (supportedMap P n)) =ᶠ[cofinite]
      Set.indicator {p : ℕ | p.Prime} (fun p => (1 / p : ℝ)) := by
    apply eventually_cofinite.mpr
    apply P.finite_toSet.subset
    intro p hp
    by_contra hout
    apply hp
    by_cases hprime : p.Prime
    · simp [LocalLabelsSpec.zeroPrimeWeight, hprime, (supported_scalar_prime hprime).mpr hout,
        one_div]
    · simp [LocalLabelsSpec.zeroPrimeWeight, hprime, Set.indicator]
  exact Nat.Primes.not_summable_one_div
    (summable_subtype_iff_indicator.mpr (hs.congr_cofinite heq))

theorem scalarTails : FiniteLabelQueriesSpec.scalarTails := by
  classical
  constructor
  · intro χ
    ext x
    have hx : algebraMap ℂ diagonal (x : ℂ × ℂ).1 = x := by
      apply Subtype.ext
      exact Prod.ext rfl ((diagonal_mem _).mp x.property)
    rw [← hx, χ.commutes, AlgHom.commutes]
  · intro P hP
    refine ⟨fun _ _ => rfl, ?_, fun _ _ => one_ne_zero, fun _ hp => supported_scalar_prime hp,
      ?_, supported_tail_diverges P⟩
    · intro n hn
      change supportedMap P (primeFreePart P n) = supportedMap P n
      simp [supportedMap, supported_reduced_iff hP hn]
    · apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr
      intro p
      unfold LocalLabelsSpec.zeroPrimeWeight
      exact (ite_eq_right fun h => one_ne_zero h.2).symm

private theorem supported_binary (P : Finset ℕ) (n : ℕ) :
    observeSecond (supportedMap P n) ∈ ({0, 1} : Set ℂ) := by
  classical
  change (if CoreSpec.SupportedOnPrimes n P then (1 : ℂ) else 0) ∈ ({0, 1} : Set ℂ)
  split <;> simp

private theorem tight_binary {V : ℕ → ℂ × ℂ}
    (hV : ∀ n, observeSecond (V n) ∈ ({0, 1} : Set ℂ))
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) :
    IsTightMeasureSet (Set.range (fun j => (oneSiteLaw V (N j) (hN.1 j) : Measure ℂ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  let K : Set ℂ := {0, 1}
  have hK : IsCompact K := isCompact_singleton.insert 0
  intro ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  change ((uniformPrefix (N j) (hN.1 j) : Measure ℕ).map
    (fun n => observeSecond (V n))) Kᶜ ≤ ε
  rw [Measure.map_apply Measurable.of_discrete hK.isClosed.measurableSet.compl]
  have hempty : (fun n => observeSecond (V n)) ⁻¹' Kᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun n hn => hn (hV n))
  rw [hempty, measure_empty]
  exact hε.le

private theorem constant_law (N : ℕ) (hN : 0 < N) : oneSiteLaw constantMap N hN = pointLaw 1 := by
  apply Subtype.ext
  change (uniformPrefix N hN : Measure ℕ).map (fun _ => (1 : ℂ)) = Measure.dirac 1
  rw [Measure.map_const, measure_univ, one_smul]

private theorem supported_law_tendsto (P : Finset ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N) :
    Tendsto (fun j => oneSiteLaw (supportedMap P) (N j) (hN.1 j)) atTop (𝓝 (pointLaw 0)) := by
  let G : ℕ → ℂ := fun n => observeSecond (supportedMap P n)
  have hG : IsMultiplicative G := by
    have hc := supported_complete P
    refine ⟨?_, fun m n hm hn _ => ?_⟩
    · exact congrArg Prod.snd hc.1
    · exact congrArg Prod.snd (hc.2 m n hm hn)
  let E : Set ℕ := {n | G n = 0}
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (N j) (hN.1 j)
  have hχ : (RingHom.ker (AlgHom.id ℂ ℂ).toRingHom) ^ 1 = ⊥ := by
    rw [pow_one]
    ext x
    simp [RingHom.mem_ker]
  have hmass : Tendsto (fun j => (μ j).real E) atTop (𝓝 1) :=
    LocalLabels.vanishes (AlgHom.id ℂ ℂ) 1 Nat.one_pos hχ G hG
      (supported_tail_diverges P) N hN
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto (fun j => ∫ z, f z ∂((μ j).map G)) atTop
    (𝓝 (∫ z, f z ∂Measure.dirac 0))
  rw [integral_dirac]
  have htest (j : ℕ) : (∫ z, f z ∂((μ j).map G)) =
      (μ j).real E * f 0 + (1 - (μ j).real E) * f 1 := by
    have hmeas : Measurable G := Measurable.of_discrete
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have : IsProbabilityMeasure (μ j) := inferInstanceAs (IsProbabilityMeasure
      (uniformPrefix (N j) (hN.1 j) : Measure ℕ))
    have : IsProbabilityMeasure ((μ j).map G) :=
      inferInstanceAs (IsProbabilityMeasure (oneSiteLaw (supportedMap P) (N j) (hN.1 j) : Measure ℂ))
    have hfi : Integrable (fun n => f (G n)) (μ j) :=
      (f.integrable (μ := (μ j).map G)).comp_measurable hmeas
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_add_compl hE hfi]
    have h0 : Set.EqOn (fun n => f (G n)) (fun _ => f 0) E :=
      fun n hn => congrArg f (show G n = 0 from hn)
    have h1 : Set.EqOn (fun n => f (G n)) (fun _ => f 1) Eᶜ := by
      intro n hn
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        supported_binary P n : G n = 0 ∨ G n = 1) with h | h
      · exact (hn h).elim
      · exact congrArg f h
    rw [setIntegral_congr_fun hE h0, setIntegral_congr_fun hE.compl h1,
      setIntegral_const, setIntegral_const, measureReal_compl hE, probReal_univ]
    rfl
  simp only [htest]
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using ((hmass.mul_const (f 0)).add
    ((hconst.sub hmass).mul_const (f 1)))

theorem limitingLaws : FiniteLabelQueriesSpec.limitingLaws := by
  constructor
  · intro heq
    have h := congrArg (fun ν : ProbabilityMeasure ℂ => (ν : Measure ℂ) {1}) heq
    simp [pointLaw, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator] at h
  intro P _ N hN
  refine ⟨tight_binary (fun _ => by simp [observeSecond, constantMap]) N hN,
    tight_binary (supported_binary P) N hN, ?_, supported_law_tendsto P N hN⟩
  simp only [constant_law]
  exact tendsto_const_nhds

theorem adaptiveQueries : FiniteLabelQueriesSpec.adaptiveQueries := by
  intro choose k Q hQ
  let nextPrime (j : ℕ) : ℕ := (choose (queryAnswers choose constantMap j)).1
  let P := (Finset.range k).image nextPrime
  have hP : IsPrimeSet P := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (choose (queryAnswers choose constantMap j)).1.property
  have replay (V : ℕ → ℂ × ℂ) (hV : agrees P constantMap V) (j : ℕ) (hj : j ≤ k) :
      queryAnswers choose V j = queryAnswers choose constantMap j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [queryAnswers, queryAnswers, ih (Nat.le_of_succ_le hj)]
      congr 1
      have hp : nextPrime j ∈ P := Finset.mem_image_of_mem nextPrime
        (Finset.mem_range.mpr hj)
      exact congrArg List.singleton
        (hV _ hp _ (choose (queryAnswers choose constantMap j)).2.property).symm
  obtain ⟨q, hq, hout, _, hagree, _, _, hbad⟩ := falseCertificate P Q hP hQ
  exact ⟨P, q, hP, hq, hout, fun j hj => ⟨replay _ (stableSpans.2 P hP).2.1 j hj,
    replay _ hagree j hj⟩, hbad⟩

abbrev constantMap := FiniteLabelQueriesSpec.constantMap
abbrev supportedMap := FiniteLabelQueriesSpec.supportedMap
abbrev avoidsPrimeMap := FiniteLabelQueriesSpec.avoidsPrimeMap
abbrev diagonal := FiniteLabelQueriesSpec.diagonal
abbrev observeSecond := FiniteLabelQueriesSpec.observeSecond
abbrev oneSiteLaw := FiniteLabelQueriesSpec.oneSiteLaw
abbrev queryAnswers := FiniteLabelQueriesSpec.queryAnswers

end

end ArithmeticShiftLaws.FiniteLabelQueries
