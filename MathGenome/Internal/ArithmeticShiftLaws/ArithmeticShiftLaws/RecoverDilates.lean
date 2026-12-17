import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoverDilates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Finset
open LocalUniformity (primesUpTo)
open scoped BigOperators

namespace ArithmeticShiftLaws

open RecoverDilatesSpec SmallPrimePartSpec
open private ae_prefix_mem primesUpTo_prime prefix_real_eq_count
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart

theorem stableRecoverySpan : stableRecoverySpanStatement := by
  intro A _ _ _ V hV
  obtain ⟨Q, hQ, _⟩ := exists_minimal_stablePrimeSet V
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V Q hV hQ
  exact ⟨Q, W, hQ, hW⟩

/-- Finitely many initial rows can be absorbed into the threshold when each
sampling law is supported on its finite prefix. -/
private theorem prefix_tight_of_eventually {E : Type*} [NormedAddCommGroup E]
    (M : ℕ → ℕ) (μ : ℕ → Measure ℕ)
    (X : ℕ → ℕ → E) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hμ : ∀ j, ∀ᵐ n ∂μ j, n ∈ Set.Icc 1 (M j))
    (hK : ∀ᶠ j in atTop, μ j {n | K < ‖X j n‖} < ENNReal.ofReal ε) :
    ∃ K' : ℝ, ∀ j, μ j {n | K' < ‖X j n‖} < ENNReal.ofReal ε := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hK
  let B : ℝ := ∑ j ∈ range J, ∑ n ∈ Icc 1 (M j), ‖X j n‖
  refine ⟨max K B, fun j => ?_⟩
  by_cases hj : J ≤ j
  · exact (measure_mono (fun n hn => (le_max_left K B).trans_lt hn)).trans_lt (hJ j hj)
  · have hzero : μ j {n | max K B < ‖X j n‖} = 0 := by
      apply measure_mono_null_ae (t := ∅)
      · filter_upwards [hμ j] with n hn hn'
        have h₁ : ‖X j n‖ ≤ ∑ i ∈ Icc 1 (M j), ‖X j i‖ :=
          single_le_sum (fun i _ => norm_nonneg (X j i)) (mem_Icc.mpr hn)
        have h₂ : (∑ i ∈ Icc 1 (M j), ‖X j i‖) ≤ B := by
          dsimp only [B]
          exact single_le_sum (f := fun i => ∑ n ∈ Icc 1 (M i), ‖X i n‖)
            (fun i _ => sum_nonneg fun k _ => norm_nonneg (X i k))
            (mem_range.mpr (lt_of_not_ge hj))
        exact (not_lt_of_ge ((h₁.trans h₂).trans (le_max_right K B)) hn').elim
      · exact measure_empty
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr hε

private theorem coprime_of_supported_avoids {s v : ℕ} {P : Finset ℕ}
    (hs : SupportedOnPrimes s P) (hv : Avoids v P) : s.Coprime v := by
  by_contra h
  obtain ⟨p, hp, hps, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hv p (hs p hp hps) hpv

/-- Recover each fixed multiplier of the prime-free part from the original tight rows. -/
theorem recoverDilates : recoverDilatesStatement := by
  classical
  intro A E _ _ _ _ _ V hV Q hQ W hW N hN L hF P hP hQP s hs hsP w C hC ε hε
  let M (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hM := enlargedCutoff N hN C hC
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (M j) (hM.1 j)
  -- Choose a basis from values at integers avoiding P.
  let S : Set A := {x | ∃ d : ℕ, 0 < d ∧ Avoids d P ∧ V d = x}
  obtain ⟨t, ht, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ S
  have hd (i : t) : ∃ d : ℕ, 0 < d ∧ Avoids d P ∧ V d = (i : A) := ht i.property
  choose d hdi using hd
  let a := univ.image (fun i : t => s * d i)
  let D := max 1 (a.sup id)
  have hD : 0 < D := (Nat.one_pos.trans_le (le_max_left _ _))
  have ha (k : ℕ) (hk : k ∈ a) : 0 < k ∧ k ≤ D := by
    refine ⟨?_, (le_sup (f := id) hk).trans (le_max_right _ _)⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact Nat.mul_pos hs (hdi i).1
  -- The common cofactor must also avoid every prime in a basis argument.
  let R := P ∪ univ.biUnion (fun i : t => (d i).primeFactors)
  have hPR : P ⊆ R := subset_union_left
  have hR : IsPrimeSet R := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hP p hp
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors hi
  obtain ⟨y, B, K, _, hgood⟩ :=
    smallPrimePartTransfer N hN (fun j => observe V (L j)) hF C hC D R a
      hD hR ha ε hε
  obtain ⟨G, hG, hGeq, _⟩ := primeReducedMap_lift V Q hV hQ W hW P hP hQP
  have hspanW : Submodule.span ℂ (↑t : Set A) = W.toSubmodule :=
    hspan.trans ((hQ.2 P hP hQP).trans hW.symm)
  have hex (u : ℕ) : ∃ c : t → ℂ, (∑ i : t, c i • (i : A)) = ((w * G u : W) : A) := by
    apply (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp
    rw [Subtype.range_coe, hspanW]
    exact (w * G u).property
  choose c hc using hex
  -- The bounded small-prime part gives only finitely many coefficient vectors.
  let K' := (∑ u ∈ range (B + 1), ∑ i : t, ‖c u i‖) * max K 0
  apply prefix_tight_of_eventually M μ (fun j n => L j (V s * (w : A) * primeReducedMap V P n)) hε
    (K := K') (fun j => ae_prefix_mem (M j) (hM.1 j))
  filter_upwards [hgood] with j hj
  refine (measure_mono_ae ?_).trans_lt hj
  filter_upwards [ae_prefix_mem (M j) (hM.1 j)] with n hn hbad
  change ¬ (InPrimePartWindow C D y B n ∧
    (0 < primeFreePart (primesUpTo y) n ∧ D * primeFreePart (primesUpTo y) n ≤ N j) ∧
    Avoids (primeFreePart (primesUpTo y) n) R ∧
    ∀ k ∈ a, ‖observe V (L j) (k * primeFreePart (primesUpTo y) n)‖ ≤ K)
  rintro ⟨hwin, ⟨hv, _⟩, havoids, hbound⟩
  let u := primePart (primesUpTo y) n
  let v := primeFreePart (primesUpTo y) n
  obtain ⟨hu, _, _, _, huv, hsplit⟩ :=
    primeParts_spec (primesUpTo y) n (primesUpTo_prime y) hn.1
  have hs_v : s.Coprime v := coprime_of_supported_avoids hsP
    (fun p hp => havoids p (hPR hp))
  have hvalue (i : t) : L j (V s * (i : A) * V v) = observe V (L j) (s * d i * v) := by
    have hd_v : (d i).Coprime v := by
      by_contra h
      obtain ⟨p, hp, hpd, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply havoids p (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩)) hpv
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, (hdi i).1.ne'⟩
    change _ = L j (V (s * d i * v))
    rw [hV.2 _ _ (Nat.mul_pos hs (hdi i).1) hv
        (Nat.coprime_mul_iff_left.mpr ⟨hs_v, hd_v⟩),
      hV.2 _ _ hs (hdi i).1 (coprime_of_supported_avoids hsP (hdi i).2.1), (hdi i).2.2]
  have hreduce : primeReducedMap V P n = (G u : A) * V v := by
    rw [← hGeq n hn.1, ← hsplit, hG.2 _ _ hu hv huv]
    change (G u : A) * (G v : A) = _
    rw [hGeq v hv, primeReducedMap_of_avoids V P v hP hv (fun p hp => havoids p (hPR hp))]
  have hlin : L j (V s * (w : A) * primeReducedMap V P n) =
      ∑ i : t, c u i • observe V (L j) (s * d i * v) := by
    rw [hreduce, ← mul_assoc (V s * (w : A)) (G u : A) (V v), mul_assoc (V s) (w : A)]
    change L j (V s * ((w * G u : W) : A) * V v) = _
    rw [← hc u, mul_sum, sum_mul, map_sum]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, hvalue]
  have hle : ‖L j (V s * (w : A) * primeReducedMap V P n)‖ ≤ K' := by
    rw [hlin]
    calc
      _ ≤ ∑ i : t, ‖c u i • observe V (L j) (s * d i * v)‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, ‖c u i‖ * max K 0 := by
        apply sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hbound _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).trans (le_max_left _ _)) (norm_nonneg _)
      _ ≤ K' := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (single_le_sum (fun i _ => sum_nonneg fun k _ => norm_nonneg (c i k))
            (mem_range.mpr (Nat.lt_succ_of_le hwin.2))) (le_max_right K 0)
  exact (not_lt_of_ge hle) hbad

/-- Recovery at the original cutoffs with only the stable primes removed. -/
theorem recoverDilates_originalPrefix {A E : Type*} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ℕ → A) (hV : IsMultiplicative V) (Q : Finset ℕ) (hQ : IsStablePrimeSet V Q)
    (W : Subalgebra ℂ A) (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] E)
    (hF : IsTight N hN (fun j => observe V (L j)))
    (s : ℕ) (hs : 0 < s) (hsQ : SupportedOnPrimes s Q) (w : W) :
    IsTight N hN (fun j n => L j (V s * (w : A) * primeReducedMap V Q n)) := by
  have h := recoverDilates V hV Q hQ W hW N hN L hF Q hQ.1 Subset.rfl
    s hs hsQ w 1 le_rfl
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  exact ⟨K, fun j => by simpa only [one_mul, Nat.floor_natCast] using hK j⟩

private theorem finite_family_tight {E : Type*} [Norm E] {ι : Type*}
    {M : ℕ → ℕ} (hM : IsCutoffSequence M) (S : Finset ι)
    (X : ι → ℕ → ℕ → E) (hX : ∀ i ∈ S, IsTight M hM (X i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ j, (uniformPrefix (M j) (hM.1 j) : Measure ℕ)
      {n | ∃ i ∈ S, K < ‖X i j n‖} < ENNReal.ofReal ε := by
  classical
  induction S using Finset.induction_on generalizing ε with
  | empty => exact ⟨0, fun j => by simpa using ENNReal.ofReal_pos.mpr hε⟩
  | insert i S hi ih =>
    obtain ⟨K₁, h₁⟩ := hX i (mem_insert_self _ _) (ε / 2) (by positivity)
    obtain ⟨K₂, h₂⟩ := ih (fun k hk => hX k (mem_insert_of_mem hk)) (ε / 2) (by positivity)
    refine ⟨max K₁ K₂, fun j => ?_⟩
    let μ : Measure ℕ := uniformPrefix (M j) (hM.1 j)
    let T₁ : Set ℕ := {n | K₁ < ‖X i j n‖}
    let T₂ : Set ℕ := {n | ∃ k ∈ S, K₂ < ‖X k j n‖}
    have hsub : {n | ∃ k ∈ insert i S, max K₁ K₂ < ‖X k j n‖} ⊆ T₁ ∪ T₂ := by
      rintro n ⟨k, hk, hn⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inl ((le_max_left _ _).trans_lt hn)
      · exact Or.inr ⟨k, hk, (le_max_right _ _).trans_lt hn⟩
    calc
      _ ≤ μ (T₁ ∪ T₂) := measure_mono hsub
      _ ≤ μ T₁ + μ T₂ := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add (h₁ j) (h₂ j)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem tight_enlargedPrefix : tight_enlargedPrefixStatement := by
  classical
  intro A E _ _ _ _ _ V hV N hN L hF C hC ε hε
  obtain ⟨Q, W, hQ, hW⟩ := stableRecoverySpan V hV
  let M (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hM := enlargedCutoff N hN C hC
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (M j) (hM.1 j)
  obtain ⟨y, B, hQy, hwindow⟩ :=
    smallPrimePartWindow N hN C hC 1 Q Nat.one_pos hQ.1 (ε / 2) (by positivity)
  let S := (Icc 1 B).filter (fun s => SupportedOnPrimes s Q)
  let X (s j n : ℕ) := L j (V s * primeReducedMap V Q n)
  have hX (s : ℕ) (hs : s ∈ S) : IsTight M hM (X s) := by
    obtain ⟨hsrange, hsQ⟩ := mem_filter.mp hs
    simpa [X] using recoverDilates V hV Q hQ W hW N hN L hF Q hQ.1 (Subset.rfl)
      s (mem_Icc.mp hsrange).1 hsQ (1 : W) C hC
  obtain ⟨K, hK⟩ := finite_family_tight hM S X hX (ε / 2) (by positivity)
  apply prefix_tight_of_eventually M μ (fun j => observe V (L j)) hε
    (K := K) (fun j => ae_prefix_mem (M j) (hM.1 j))
  filter_upwards [hwindow] with j hj
  let T₁ : Set ℕ := {n | ¬ InPrimePartWindow C 1 y B n}
  let T₂ : Set ℕ := {n | ∃ s ∈ S, K < ‖X s j n‖}
  have hsub : {n | K < ‖observe V (L j) n‖} ≤ᵐ[μ j] T₁ ∪ T₂ := by
    filter_upwards [ae_prefix_mem (M j) (hM.1 j)] with n hn hbad
    by_cases hw : InPrimePartWindow C 1 y B n
    · right
      obtain ⟨hs, hv, hsQ, _, hc, heq⟩ := primeParts_spec Q n hQ.1 hn.1
      have hle : primePart Q n ≤ primePart (primesUpTo y) n := by
        change (∏ p ∈ Q, p ^ primeExponent p n) ≤ ∏ p ∈ primesUpTo y, p ^ primeExponent p n
        exact prod_le_prod_of_subset_of_one_le hQy fun p hp _ =>
          Nat.one_le_pow _ _ (primesUpTo_prime y p hp).pos
      refine ⟨primePart Q n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs, hle.trans hw.2⟩, hsQ⟩, ?_⟩
      change K < ‖L j (V (primePart Q n) * V (primeFreePart Q n))‖
      rw [← hV.2 _ _ hs hv hc, heq]
      exact hbad
    · exact Or.inl hw
  calc
    _ ≤ μ j (T₁ ∪ T₂) := measure_mono_ae hsub
    _ ≤ μ j T₁ + μ j T₂ := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hj (hK j)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Each complete block of length a contributes one point to the residue class. -/
private theorem progression_mass_lower (T a b : ℕ) (hT : 0 < T) (ha : 0 < a)
    (hb : b < a) (hlarge : 2 * a ≤ T) :
    ENNReal.ofReal (1 / (2 * (a : ℝ))) ≤
      (uniformPrefix T hT : Measure ℕ) {n | n % a = b} := by
  let μ : Measure ℕ := uniformPrefix T hT
  let s : Set ℕ := {n | n % a = b}
  have hcard : T / a ≤ ((Icc 1 T).filter (fun n => n % a = b)).card := by
    let r := if b = 0 then a else b
    have hrpos : 0 < r := by dsimp [r]; split_ifs <;> omega
    have hrle : r ≤ a := by dsimp [r]; split_ifs <;> omega
    have hrmod : r % a = b := by
      by_cases h : b = 0
      · simp [r, h]
      · simp [r, h, Nat.mod_eq_of_lt hb]
    rw [← card_range (T / a)]
    apply card_le_card_of_injOn (fun i => i * a + r)
    · intro i hi
      have hi' : i < T / a := mem_range.mp hi
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hrpos.trans_le (Nat.le_add_left _ _), ?_⟩, ?_⟩
      · calc
          i * a + r ≤ (i + 1) * a := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ (T / a) * a := Nat.mul_le_mul_right _ (by omega)
          _ ≤ T := Nat.div_mul_le_self _ _
      · change (i * a + r) % a = b
        rw [Nat.mul_comm i a, Nat.mul_add_mod, hrmod]
    · intro i _ k _ heq
      exact Nat.eq_of_mul_eq_mul_right ha (Nat.add_right_cancel heq)
  have hbound : 1 / (2 * (a : ℝ)) ≤ μ.real s := by
    change _ ≤ (uniformPrefix T hT : Measure ℕ).real {n | n % a = b}
    rw [prefix_real_eq_count]
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hlarge' : 2 * (a : ℝ) ≤ T := by exact_mod_cast hlarge
    have hdiv : T < (T / a + 1) * a :=
      (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
    have hdiv' : (T : ℝ) < ((T / a : ℕ) + 1 : ℝ) * a := by exact_mod_cast hdiv
    have hc : ((T / a : ℕ) : ℝ) ≤ (((Icc 1 T).filter (fun n => n % a = b)).card : ℝ) := by
      exact_mod_cast hcard
    apply (le_div_iff₀ hT').mpr
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (a : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right hc ha'.le]
  have h := ENNReal.ofReal_le_ofReal hbound
  rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)] at h

theorem tight_enlargedProgression : tight_enlargedProgressionStatement := by
  intro A E _ _ _ _ _ V hV N hN L hF C hC a b ha hb ε hε
  let M (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hM := enlargedCutoff N hN C hC
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (M j) (hM.1 j)
  let s : Set ℕ := {n | n % a = b}
  let ν (j : ℕ) := ProbabilityTheory.cond (μ j) s
  let δ : ℝ := 1 / (2 * (a : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := tight_enlargedPrefix V hV N hN L hF C hC (ε * δ) (mul_pos hε hδ)
  have hsupport (j : ℕ) : ∀ᵐ n ∂ν j, n ∈ Set.Icc 1 (M j) := by
    have habs : ν j ≪ μ j :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    exact habs.ae_le (ae_prefix_mem (M j) (hM.1 j))
  apply prefix_tight_of_eventually M ν (fun j n => L j (V n)) hε (K := K) hsupport
  filter_upwards [hM.2.eventually_ge_atTop (2 * a)] with j hj
  let t : Set ℕ := {n | K < ‖L j (V n)‖}
  have hδs : ENNReal.ofReal δ ≤ μ j s := progression_mass_lower (M j) a b (hM.1 j) ha hb hj
  have hs0 : μ j s ≠ 0 := ((ENNReal.ofReal_pos.mpr hδ).trans_le hδs).ne'
  change ProbabilityTheory.cond (μ j) s t < _
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ← ENNReal.div_eq_inv_mul,
    ENNReal.div_lt_iff (Or.inl hs0) (Or.inl (measure_ne_top _ _))]
  calc
    μ j (s ∩ t) ≤ μ j t := measure_mono Set.inter_subset_right
    _ < ENNReal.ofReal (ε * δ) := hK j
    _ = ENNReal.ofReal ε * ENNReal.ofReal δ := ENNReal.ofReal_mul hε.le
    _ ≤ ENNReal.ofReal ε * μ j s := by gcongr

end ArithmeticShiftLaws
