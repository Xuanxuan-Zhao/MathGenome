import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SmallPrimePart

open Filter MeasureTheory Finset
open LocalUniformity (primesUpTo mem_primesUpTo)
open scoped Topology

namespace ArithmeticShiftLaws

open SmallPrimePartSpec

private theorem primesUpTo_prime (y : ℝ) : IsPrimeSet (primesUpTo y) :=
  fun p hp => ((mem_primesUpTo y p).mp hp).1

private theorem primesUpTo_mono {x y : ℝ} (hxy : x ≤ y) : primesUpTo x ⊆ primesUpTo y :=
  fun p hp => (mem_primesUpTo y p).mpr
    ⟨primesUpTo_prime x p hp, ((mem_primesUpTo x p).mp hp).2.trans hxy⟩

private theorem cutoff_le_enlarged {C : ℝ} (hC : 1 ≤ C) (N : ℕ) :
    N ≤ ⌊C * (N : ℝ)⌋₊ :=
  Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N))

private theorem ae_prefix_mem (N : ℕ) (hN : 0 < N) :
    ∀ᵐ n ∂(uniformPrefix N hN : Measure ℕ), n ∈ Set.Icc 1 N := by
  change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N), n ∈ Set.Icc 1 N
  exact ProbabilityTheory.ae_cond_of_forall_mem MeasurableSet.of_discrete fun _ hn => hn

private theorem prefix_real_eq_count (N : ℕ) (hN : 0 < N) (P : ℕ → Prop)
    [DecidablePred P] :
    (uniformPrefix N hN : Measure ℕ).real {n | P n} =
      (((Icc 1 N).filter P).card : ℝ) / N := by
  have h := integral_indicator_const (μ := (uniformPrefix N hN : Measure ℕ))
    (s := {n : ℕ | P n}) (1 : ℝ) MeasurableSet.of_discrete
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, ← prefixAverage_eq_integral]
  simp only [prefixAverage, CoreSpec.prefixAverage, Set.indicator, Set.mem_ofPred_eq,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem prefix_real_lt_iff (N : ℕ) (hN : 0 < N) (s : Set ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (uniformPrefix N hN : Measure ℕ).real s < ε ↔
      (uniformPrefix N hN : Measure ℕ) s < ENNReal.ofReal ε := by
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε]
  rfl

/-- The limiting probability of avoiding all the primes between two cutoffs can
be made arbitrarily small by increasing the upper cutoff. -/
private theorem exists_small_avoidance_product (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ, x ≤ y ∧
      (∏ p ∈ primesUpTo y \ primesUpTo x, (1 - (p : ℝ)⁻¹)) < δ := by
  let f (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  have hpos (y : ℝ) (p : ℕ) (hp : p ∈ primesUpTo y) : 0 < f p := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (primesUpTo_prime y p hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  let P := ∏ p ∈ primesUpTo x, f p
  have hP : 0 < P := Finset.prod_pos (hpos x)
  obtain ⟨c, _, hc, _, hprod⟩ := PrimeEstimates.primeProduct
  have hlog : ∀ᶠ y : ℝ in atTop, (δ * P * c)⁻¹ < Real.log y :=
    Real.tendsto_log_atTop.eventually_gt_atTop _
  obtain ⟨y, hy, hy'⟩ := ((eventually_ge_atTop (max x 3)).and hlog).exists
  have hxy := (le_max_left x 3).trans hy
  have hy3 := (le_max_right x 3).trans hy
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have hc' : 0 < c * Real.log y := mul_pos hc hl
  have hfull : 0 < ∏ p ∈ primesUpTo y, f p := Finset.prod_pos (hpos y)
  have hbound : (∏ p ∈ primesUpTo y, f p) ≤ (c * Real.log y)⁻¹ := by
    have hh := (hprod y hy3).1
    simp only [one_div] at hh
    change c * Real.log y ≤ ∏ p ∈ primesUpTo y, (f p)⁻¹ at hh
    rw [Finset.prod_inv_distrib] at hh
    exact (le_inv_comm₀ hc' hfull).mp hh
  have hstrict : (c * Real.log y)⁻¹ < δ * P := by
    rw [← one_div, div_lt_iff₀ hc']
    rw [← one_div, div_lt_iff₀ (mul_pos (mul_pos hδ hP) hc)] at hy'
    nlinarith only [hy']
  refine ⟨y, hxy, (lt_of_mul_lt_mul_right ?_ hP.le)⟩
  change (∏ p ∈ primesUpTo y \ primesUpTo x, f p) * P < δ * P
  rw [Finset.prod_sdiff (primesUpTo_mono hxy)]
  exact hbound.trans_lt hstrict

private theorem exponent_zero_of_primePart_lt {n p : ℕ} {x y : ℝ} (hn : 0 < n)
    (hp : p ∈ primesUpTo y \ primesUpTo x)
    (hu : (primePart (primesUpTo y) n : ℝ) < x) : primeExponent p n = 0 := by
  obtain ⟨hpy, hpx⟩ := mem_sdiff.mp hp
  have hprime := primesUpTo_prime y p hpy
  have hx : x < (p : ℝ) :=
    lt_of_not_ge fun h => hpx ((mem_primesUpTo x p).mpr ⟨hprime, h⟩)
  by_contra hne
  have hd : p ∣ primePart (primesUpTo y) n :=
    (dvd_pow_self p hne).trans (Finset.dvd_prod_of_mem _ hpy)
  have hle := Nat.le_of_dvd (primeParts_spec _ n (primesUpTo_prime y) hn).1 hd
  exact (hu.trans hx).not_ge (by exact_mod_cast hle)

theorem smallPrimePartWindow : smallPrimePartWindowStatement := by
  intro N hN C hC D Q _hD hQ ε hε
  let M (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hNM (j : ℕ) : N j ≤ M j := cutoff_le_enlarged hC (N j)
  have hM : IsCutoffSequence M := ⟨fun j => (hN.1 j).trans_le (hNM j),
    tendsto_atTop_mono hNM hN.2⟩
  let x : ℝ := max (C * D) ((Q.sup id : ℕ) : ℝ)
  have hQx : Q ⊆ primesUpTo x := by
    intro p hp
    apply (mem_primesUpTo x p).mpr
    refine ⟨hQ p hp, le_trans ?_ (le_max_right _ _)⟩
    exact_mod_cast (Finset.le_sup (f := id) hp : p ≤ Q.sup id)
  obtain ⟨y, hxy, hy⟩ := exists_small_avoidance_product x (show 0 < ε / 2 by positivity)
  let R := primesUpTo y \ primesUpTo x
  have hR : IsPrimeSet R := fun p hp => primesUpTo_prime y p (mem_sdiff.mp hp).1
  have ht := prime_exponents_probability_tendsto M hM R hR (fun _ => 0)
  have hlo := ht.eventually_lt_const (show
      (∏ p ∈ R, (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (0 : ℕ))⁻¹) < ε / 2 by
        simpa only [pow_zero, inv_one, mul_one] using hy)
  obtain ⟨K, hK⟩ := prime_part_tight M hM (primesUpTo y) (primesUpTo_prime y)
    (ε / 2) (by positivity)
  let B := ⌈K⌉₊
  have hKB : K ≤ (B : ℝ) := Nat.le_ceil K
  refine ⟨y, B, hQx.trans (primesUpTo_mono hxy), ?_⟩
  filter_upwards [hlo] with j hj
  let μ : Measure ℕ := uniformPrefix (M j) (hM.1 j)
  let A : Set ℕ := {n | ∀ p ∈ R, primeExponent p n = 0}
  let T : Set ℕ := {n | K < ‖(primePart (primesUpTo y) n : ℝ)‖}
  have hsub : {n | ¬ InPrimePartWindow C D y B n} ≤ᵐ[μ] A ∪ T := by
    filter_upwards [ae_prefix_mem (M j) (hM.1 j)] with n hn h
    have hn' : 0 < n := hn.1
    by_cases hu : C * (D : ℝ) ≤ (primePart (primesUpTo y) n : ℝ)
    · right
      have hb : B < primePart (primesUpTo y) n :=
        lt_of_not_ge fun hb => h ⟨hu, hb⟩
      exact hKB.trans_lt (by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hb)
    · left
      exact fun p hp => exponent_zero_of_primePart_lt hn' hp
        ((lt_of_not_ge hu).trans_le (le_max_left _ _))
  apply (prefix_real_lt_iff (M j) (hM.1 j) _ hε.le).mp
  change μ.real _ < ε
  have hT : μ.real T < ε / 2 :=
    (prefix_real_lt_iff (M j) (hM.1 j) T (by positivity)).mpr (hK j)
  have hA : μ.real A < ε / 2 := hj
  calc
    _ ≤ μ.real (A ∪ T) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real A + μ.real T := measureReal_union_le A T
    _ < ε := by linarith

open Classical in
private theorem window_card_le (N : ℕ) (C y : ℝ) (D B : ℕ) (S : Finset ℕ) :
    ((Icc 1 ⌊C * (N : ℝ)⌋₊).filter
      (fun n => InPrimePartWindow C D y B n ∧ primeFreePart (primesUpTo y) n ∈ S)).card
      ≤ B * S.card := by
  classical
  let P := primesUpTo y
  let T := (Icc 1 ⌊C * (N : ℝ)⌋₊).filter
    (fun n => InPrimePartWindow C D y B n ∧ primeFreePart P n ∈ S)
  have hin (n : ℕ) (hn : n ∈ T) := (mem_filter.mp hn)
  change T.card ≤ B * S.card
  have hcard : (Icc 1 B).card = B := by simp
  rw [← hcard, ← card_product]
  apply card_le_card_of_injOn (fun n => (primePart P n, primeFreePart P n))
  · intro n hn
    obtain ⟨hprefix, hw, hs⟩ := hin n hn
    have hu := (primeParts_spec P n (primesUpTo_prime y) (mem_Icc.mp hprefix).1).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hu, hw.2⟩, hs⟩
  · intro m hm n hn he
    have hsplit (k : ℕ) (hk : k ∈ T) : primePart P k * primeFreePart P k = k :=
      (primeParts_spec P k (primesUpTo_prime y) (mem_Icc.mp (hin k hk).1).1).2.2.2.2.2
    exact (hsplit m hm).symm.trans ((congrArg (fun t : ℕ × ℕ => t.1 * t.2) he).trans
      (hsplit n hn))

private theorem bad_cofactor_card_le {E : Type*} [Norm E]
    (N D : ℕ) (F : ℕ → E) (d : Finset ℕ) (hd : ∀ a ∈ d, 0 < a ∧ a ≤ D)
    (K : ℝ) :
    let S := (Icc 1 N).filter (fun v => D * v ≤ N ∧ ∃ a ∈ d, K < ‖F (a * v)‖)
    S.card ≤ d.card * ((Icc 1 N).filter (fun n => K < ‖F n‖)).card := by
  classical
  let B := (Icc 1 N).filter (fun n => K < ‖F n‖)
  let T (a : ℕ) := (Icc 1 N).filter (fun v => D * v ≤ N ∧ K < ‖F (a * v)‖)
  have hsub : (Icc 1 N).filter (fun v => D * v ≤ N ∧ ∃ a ∈ d, K < ‖F (a * v)‖)
      ⊆ d.biUnion T := by
    intro v hv
    obtain ⟨hv, hDv, a, had, ha⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨a, had, mem_filter.mpr ⟨hv, hDv, ha⟩⟩
  change _ ≤ d.card * B.card
  calc
    _ ≤ (d.biUnion T).card := card_le_card hsub
    _ ≤ ∑ a ∈ d, (T a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ d, B.card := by
      apply sum_le_sum
      intro a ha
      have ⟨ha₀, haD⟩ := hd a ha
      apply card_le_card_of_injOn (a * ·)
      · intro v hv
        obtain ⟨hv, hDv, htail⟩ := mem_filter.mp hv
        have hv₀ : 0 < v := (mem_Icc.mp hv).1
        exact mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos ha₀ hv₀, (Nat.mul_le_mul_right v haD).trans hDv⟩, htail⟩
      · intro v _ w _ hvw
        exact Nat.eq_of_mul_eq_mul_left ha₀ hvw
    _ = d.card * B.card := by simp

private theorem cofactor_in_range {N n D B : ℕ} {C y : ℝ}
    (hC : 1 ≤ C) (hn : n ∈ Set.Icc 1 ⌊C * (N : ℝ)⌋₊)
    (hw : InPrimePartWindow C D y B n) :
    0 < primeFreePart (primesUpTo y) n ∧ D * primeFreePart (primesUpTo y) n ≤ N := by
  let P := primesUpTo y
  let v := primeFreePart P n
  obtain ⟨_, hv, _, _, _, hsplit⟩ :=
    primeParts_spec P n (primesUpTo_prime y) (show 0 < n from hn.1)
  have hnC : (n : ℝ) ≤ C * N :=
    (show (n : ℝ) ≤ (⌊C * (N : ℝ)⌋₊ : ℕ) by exact_mod_cast hn.2).trans
      (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  have h₁ := mul_le_mul_of_nonneg_right hw.1 (Nat.cast_nonneg v)
  have h₂ : (primePart P n : ℝ) * v = n := by exact_mod_cast hsplit
  rw [h₂, mul_assoc] at h₁
  exact ⟨hv, by
    exact_mod_cast (le_of_mul_le_mul_left (h₁.trans hnC) (by linarith : 0 < C))⟩

theorem smallPrimePartTransferCount : smallPrimePartTransferCountStatement := by
  classical
  intro E _ N hN F hF C y D B d hC hD hd η hη
  let scale : ℝ := (d.card : ℝ) + 1
  have hscale : 0 < scale := by dsimp [scale]; positivity
  obtain ⟨K, hK⟩ := hF (η / scale) (by positivity)
  refine ⟨K, fun j => ?_⟩
  let S := (Icc 1 (N j)).filter (fun v => D * v ≤ N j ∧ ∃ a ∈ d, K < ‖F j (a * v)‖)
  let bad := ((Icc 1 (N j)).filter (fun n => K < ‖F j n‖)).card
  have hbad : (bad : ℝ) / N j < η / scale := by
    have h := (prefix_real_lt_iff (N j) (hN.1 j) _ (by positivity)).mpr (hK j)
    rwa [prefix_real_eq_count] at h
  have hcard : (S.card : ℝ) ≤ (d.card : ℝ) * bad := by
    exact_mod_cast bad_cofactor_card_le (N j) D (F j) d hd K
  have hNreal : (0 : ℝ) < N j := by exact_mod_cast hN.1 j
  have hS : (S.card : ℝ) ≤ η * N j := by
    apply (div_le_iff₀ hNreal).mp
    calc
      _ ≤ ((d.card : ℝ) * bad) / N j := by gcongr
      _ ≤ scale * ((bad : ℝ) / N j) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [scale]; linarith) (by positivity)
      _ ≤ scale * (η / scale) := mul_le_mul_of_nonneg_left hbad.le hscale.le
      _ = η := by field_simp
  have hsub :
      ((Icc 1 ⌊C * (N j : ℝ)⌋₊).filter
        (fun n => InPrimePartWindow C D y B n ∧
          ∃ a ∈ d, K < ‖F j (a * primeFreePart (primesUpTo y) n)‖)) ⊆
      ((Icc 1 ⌊C * (N j : ℝ)⌋₊).filter
        (fun n => InPrimePartWindow C D y B n ∧ primeFreePart (primesUpTo y) n ∈ S)) := by
    intro n hn
    obtain ⟨hn, hw, ht⟩ := mem_filter.mp hn
    obtain ⟨hv, hvD⟩ := cofactor_in_range hC (mem_Icc.mp hn) hw
    have hvN : primeFreePart (primesUpTo y) n ≤ N j :=
      (by simpa using Nat.mul_le_mul_right (primeFreePart (primesUpTo y) n) hD :
        primeFreePart (primesUpTo y) n ≤ D * primeFreePart (primesUpTo y) n).trans hvD
    exact mem_filter.mpr ⟨hn, hw, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv, hvN⟩, hvD, ht⟩⟩
  calc
    _ ≤ (B : ℝ) * S.card := by
      exact_mod_cast (card_le_card hsub).trans (window_card_le (N j) C y D B S)
    _ ≤ (B : ℝ) * (η * N j) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by rw [mul_assoc]

theorem smallPrimePartTransfer : smallPrimePartTransferStatement := by
  classical
  intro E _ N hN F hF C hC D Q d hD hQ hd ε hε
  let M (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hNM (j : ℕ) : N j ≤ M j := cutoff_le_enlarged hC (N j)
  have hM (j : ℕ) : 0 < M j := (hN.1 j).trans_le (hNM j)
  obtain ⟨y, B, hQy, hwindow⟩ :=
    smallPrimePartWindow N hN C hC D Q hD hQ (ε / 2) (by positivity)
  let scale : ℝ := (B : ℝ) + 1
  have hscale : 0 < scale := by dsimp [scale]; positivity
  let η := (ε / 2) / scale
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK⟩ := smallPrimePartTransferCount N hN F hF C y D B d hC hD hd η hη
  refine ⟨y, B, K, hQy, ?_⟩
  filter_upwards [hwindow] with j hj
  let μ : Measure ℕ := uniformPrefix (M j) (hM j)
  let P := primesUpTo y
  let W : ℕ → Prop := InPrimePartWindow C D y B
  let T : Set ℕ := {n | W n ∧ ∃ a ∈ d, K < ‖F j (a * primeFreePart P n)‖}
  have hT : μ.real T < ε / 2 := by
    change (uniformPrefix (M j) (hM j) : Measure ℕ).real
      {n | W n ∧ ∃ a ∈ d, K < ‖F j (a * primeFreePart P n)‖} < _
    rw [prefix_real_eq_count]
    have hMreal : (0 : ℝ) < M j := by exact_mod_cast hM j
    have hNMreal : (N j : ℝ) ≤ M j := by exact_mod_cast hNM j
    apply (div_lt_iff₀ hMreal).mpr
    calc
      _ ≤ (B : ℝ) * η * (N j : ℝ) := hK j
      _ ≤ (B : ℝ) * η * (M j : ℝ) := by gcongr
      _ < scale * η * (M j : ℝ) := by
        gcongr
        dsimp [scale]
        linarith
      _ = (ε / 2) * (M j : ℝ) := by
        congr 1
        dsimp [η]
        field_simp
  have hW : μ.real {n | ¬ W n} < ε / 2 :=
    (prefix_real_lt_iff (M j) (hM j) _ (by positivity)).mpr hj
  have hsub :
      {n | ¬ (W n ∧
        (0 < primeFreePart P n ∧ D * primeFreePart P n ≤ N j) ∧
        Avoids (primeFreePart P n) Q ∧ ∀ a ∈ d, ‖F j (a * primeFreePart P n)‖ ≤ K)}
        ≤ᵐ[μ] {n | ¬ W n} ∪ T := by
    filter_upwards [ae_prefix_mem (M j) (hM j)] with n hn hbadn
    by_cases hw : W n
    · right
      have hrange := cofactor_in_range hC hn hw
      have hav := (primeParts_spec P n (primesUpTo_prime y) (show 0 < n from hn.1)).2.2.2.1
      refine ⟨hw, ?_⟩
      by_contra hall
      push Not at hall
      exact hbadn ⟨hw, hrange, (fun p hp => hav p (hQy hp)), hall⟩
    · exact Or.inl hw
  apply (prefix_real_lt_iff (M j) (hM j) _ hε.le).mp
  calc
    _ ≤ μ.real ({n | ¬ W n} ∪ T) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real {n | ¬ W n} + μ.real T := measureReal_union_le _ _
    _ < ε := by linarith

end ArithmeticShiftLaws
