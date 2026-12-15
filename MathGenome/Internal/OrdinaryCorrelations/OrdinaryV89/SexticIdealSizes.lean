import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticIdealSizes

open LocalUniformity.Eisenstein
open scoped BigOperators

noncomputable section

open private elementsOver idealDiskEquiv from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

theorem norm_index : Spec.normIndex := Eis.norm_index

theorem normalized_generator_mul : Spec.normalizedGeneratorMultiplicative :=
  Eis.normalized_generator_mul

theorem ramified_normalization : Spec.ramifiedNormalization := Eis.ramified_prime

theorem ideal_count : Spec.idealCount := by
  obtain ⟨C, hC, h⟩ := ZCount.ideal_count
  refine ⟨2 * C, by positivity, fun x hx => (h x hx).trans ?_⟩
  have hs : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by simpa using hx)
  linarith [mul_le_mul_of_nonneg_left hs hC.le]

theorem divisor_power_bound : Spec.divisorPower := ZCount.divisor_power_bound

theorem reciprocal_sum_bound : Spec.reciprocalSum := ZCount.reciprocal_sum_bound

theorem divisor_reciprocal_sum_bound : Spec.divisorReciprocalSum :=
  ZCount.divisor_reciprocal_sum_bound

private theorem ideal_count_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Nat.card (idealsUpTo x) : ℝ) ≤ C * x := by
  obtain ⟨C, hC, h⟩ := ideal_count
  let c := Real.pi / (3 * Real.sqrt 3)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c + C, by positivity, fun x hx => ?_⟩
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  have he : (Nat.card (idealsUpTo x) : ℝ) - c * x ≤ C * Real.sqrt x :=
    (le_abs_self _).trans (h x hx)
  linarith [mul_le_mul_of_nonneg_left hs hC.le]

private theorem ideal_norm_one_le (I : NonzeroIdeal) : 1 ≤ (idealNorm I : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos I

theorem element_count : Spec.elementCount := by
  have hcard (x : ℝ) :
      (Spec.elementsUpTo x).Finite ∧
        Nat.card (Spec.elementsUpTo x) = 6 * Nat.card (idealsUpTo x) := by
    change (elementsOver x).Finite ∧ Nat.card (elementsOver x) = _
    let : Finite (idealsUpTo x) := (ZCount.ideals_up_to_finite x).to_subtype
    exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ (idealDiskEquiv x)), by
      rw [← Nat.card_congr (idealDiskEquiv x), Nat.card_prod, Nat.card_fin, mul_comm]⟩
  have hempty (x : ℝ) (hx : x < 1) : Spec.elementsUpTo x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    change z ≠ 0 ∧ normSquared (embedding z) ≤ x at hz
    let I : NonzeroIdeal := ⟨principal z, fun h => hz.1 (Ideal.span_singleton_eq_bot.mp h)⟩
    have hq : (idealNorm I : ℝ) = normSquared (embedding z) := Eis.norm_index z hz.1
    exact (not_le_of_gt hx) ((ideal_norm_one_le I).trans (hq.trans_le hz.2))
  obtain ⟨C, hC, h⟩ := ideal_count_linear
  refine ⟨hcard, hempty, 6 * C, by positivity, fun x hx => ?_⟩
  by_cases h1 : 1 ≤ x
  · rw [(hcard x).2, Nat.cast_mul]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h x h1) (by norm_num : 0 ≤ (6 : ℝ))
  · rw [hempty x (lt_of_not_ge h1)]
    simp
    positivity

theorem band_reciprocal : Spec.bandReciprocal := by
  classical
  intro a b ha hab
  obtain ⟨C, hC, h⟩ := ideal_count_linear
  have hb : 0 < b := ha.trans_le hab
  refine ⟨C * b / a, by positivity, fun Y hY => ?_⟩
  have haY : 0 < a * Y := mul_pos ha hY
  have hsub : Spec.idealBand a b Y ⊆ idealsUpTo (b * Y) := fun _ hI => hI.2
  let : Fintype (Spec.idealBand a b Y) :=
    ((ZCount.ideals_up_to_finite (b * Y)).subset hsub).fintype
  by_cases hbY : 1 ≤ b * Y
  · let : Fintype (idealsUpTo (b * Y)) := (ZCount.ideals_up_to_finite _).fintype
    have hcard : (Nat.card (Spec.idealBand a b Y) : ℝ) ≤ C * (b * Y) := by
      refine le_trans ?_ (h _ hbY)
      exact_mod_cast Nat.card_le_card_of_injective
        (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ _ : Spec.idealBand a b Y, (a * Y)⁻¹ :=
        Finset.sum_le_sum fun I _ => inv_anti₀ haY I.property.1
      _ = (Nat.card (Spec.idealBand a b Y) : ℝ) * (a * Y)⁻¹ := by
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
      _ ≤ C * (b * Y) * (a * Y)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr haY.le)
      _ = C * b / a := by field_simp
  · have : IsEmpty (Spec.idealBand a b Y) := ⟨fun I =>
      hbY ((ideal_norm_one_le I.val).trans I.property.2)⟩
    rw [finsum_eq_sum_of_fintype, Finset.univ_eq_empty, Finset.sum_empty]
    positivity

theorem norm_series : Spec.normSeries := by
  have h := ZZeta.absolute_convergence (fun _ => 1) ((3 / 2 : ℝ) : ℂ)
    ⟨1, fun _ => by simp⟩ (by norm_num)
  unfold Spec.normSeries
  convert h using 2
  rename_i I
  unfold ZZetaSpec.dirichletTerm
  rw [one_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast ZCount.ideal_norm_pos I : 0 < (idealNorm I : ℝ))]
  simp

private theorem disk_finset_card :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : ℝ), 1 ≤ x → ∀ s : Finset Integer,
      (∀ z ∈ s, normSquared (embedding z) ≤ x) → (s.card : ℝ) ≤ B * x := by
  classical
  obtain ⟨hf, _, C, hC, h⟩ := element_count
  refine ⟨C + 1, by positivity, fun x hx s hs => ?_⟩
  let t := (hf x).1.toFinset
  have hsub : s ⊆ insert 0 t := by
    intro z hz
    by_cases he : z = 0
    · simp [he]
    · exact Finset.mem_insert_of_mem (((hf x).1.mem_toFinset).mpr ⟨he, hs z hz⟩)
  have hsize : s.card ≤ t.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcard : t.card = Nat.card (Spec.elementsUpTo x) :=
    (Set.ncard_eq_toFinset_card _ (hf x).1).symm
  have hle : (s.card : ℝ) ≤ (Nat.card (Spec.elementsUpTo x) : ℝ) + 1 := by
    rw [← hcard]
    exact_mod_cast hsize
  linarith [h x (zero_le_one.trans hx)]

theorem radial_sum : Spec.radialSum := by
  classical
  intro Φ f CΦ hΦ
  obtain ⟨_, _, hnonneg, _, hradial, _⟩ := hΦ
  obtain ⟨B, hB, hcount⟩ := disk_finset_card
  let K := max (SchwartzMap.seminorm ℝ 0 0 f) (SchwartzMap.seminorm ℝ 4 0 f) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK0 : SchwartzMap.seminorm ℝ 0 0 f ≤ K :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hK4 : SchwartzMap.seminorm ℝ 4 0 f ≤ K :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hdecay (u : ℝ) (hu : 0 ≤ u) : Φ u ≤ K ∧ u ^ 2 * Φ u ≤ K := by
    let w : ℂ := (Real.sqrt u : ℂ)
    have hw : ‖w‖ = Real.sqrt u := by
      simp [w, abs_of_nonneg (Real.sqrt_nonneg u)]
    have hq : normSquared w = u := by rw [normSquared, hw, Real.sq_sqrt hu]
    have hf : ‖f w‖ = Φ u := by rw [hradial w, hq, Complex.norm_real, Real.norm_of_nonneg (hnonneg u hu)]
    refine ⟨?_, ?_⟩
    · rw [← hf]
      exact (SchwartzMap.norm_le_seminorm ℝ f w).trans hK0
    · have h := (SchwartzMap.norm_pow_mul_le_seminorm ℝ f 4 w).trans hK4
      rwa [show ‖w‖ ^ 4 = u ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; rw [← normSquared, hq],
        hf] at h
  refine ⟨5 * B * K, by positivity, fun A hA => ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let q (z : Integer) := normSquared (embedding z)
  let W (z : Integer) := Φ (q z / A)
  have hq (z : Integer) : 0 ≤ q z := sq_nonneg _
  have hW (z : Integer) : 0 ≤ W z := hnonneg _ (div_nonneg (hq z) hA0.le)
  have hsum (x M : ℝ) (hx : 1 ≤ x) (hM : 0 ≤ M) (s : Finset Integer)
      (hs : ∀ z ∈ s, q z ≤ x) (hMs : ∀ z ∈ s, W z ≤ M) :
      ∑ z ∈ s, W z ≤ B * x * M := by
    calc
      _ ≤ ∑ _ ∈ s, M := Finset.sum_le_sum hMs
      _ = (s.card : ℝ) * M := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount x hx s hs) hM
  have hscale (n : ℕ) : 1 ≤ A * (2 : ℝ) ^ n := by
    exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
  have hdyadic (n : ℕ) (s : Finset Integer) (hs : ∀ z ∈ s, q z ≤ A * (2 : ℝ) ^ n) :
      ∑ z ∈ s, W z ≤ B * A * K * (5 - 4 * (1 / 2 : ℝ) ^ n) := by
    induction n generalizing s with
    | zero =>
        have h := hsum A K hA hK.le s (by simpa using hs)
          (fun z _ => (hdecay _ (div_nonneg (hq z) hA0.le)).1)
        norm_num at ⊢
        simpa using h
    | succ n ih =>
        let t := s.filter (fun z => q z ≤ A * (2 : ℝ) ^ n)
        let u := s.filter (fun z => ¬ q z ≤ A * (2 : ℝ) ^ n)
        have ht := ih t (fun z hz => (Finset.mem_filter.mp hz).2)
        have hu := hsum (A * 2 ^ (n + 1)) (K / ((2 : ℝ) ^ n) ^ 2)
          (hscale _) (by positivity) u
          (fun z hz => hs z (Finset.mem_filter.mp hz).1) (by
            intro z hz
            have hlow : (2 : ℝ) ^ n ≤ q z / A := by
              apply (le_div_iff₀ hA0).mpr
              exact (mul_comm A _).symm ▸ le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hz).2)
            apply (le_div_iff₀ (by positivity)).mpr
            calc
              _ ≤ W z * (q z / A) ^ 2 := by
                gcongr
                exact hW z
              _ ≤ K := by
                rw [mul_comm]
                exact (hdecay _ (div_nonneg (hq z) hA0.le)).2)
        have hsplit : ∑ z ∈ t, W z + ∑ z ∈ u, W z = ∑ z ∈ s, W z :=
          Finset.sum_filter_add_sum_filter_not s _ _
        rw [← hsplit]
        refine (add_le_add ht hu).trans_eq ?_
        rw [pow_succ (1 / 2 : ℝ), pow_succ (2 : ℝ), one_div_pow]
        field_simp
        ring
  have htotal (s : Finset Integer) : ∑ z ∈ s, W z ≤ 5 * B * K * A := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ z ∈ s, q z) / A) (by norm_num : (1 : ℝ) < 2)
    have hs (z : Integer) (hz : z ∈ s) : q z ≤ A * (2 : ℝ) ^ n := by
      have h := (div_lt_iff₀ hA0).mp hn
      rw [mul_comm] at h
      exact (Finset.single_le_sum (fun z _ => hq z) hz).trans h.le
    refine (hdyadic n s hs).trans ?_
    calc
      _ ≤ B * A * K * 5 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by ring
  have hWsum := summable_of_sum_le hW htotal
  exact ⟨hWsum, hWsum.tsum_le_of_sum_le htotal⟩

theorem split_primes : Spec.splitPrimes := Residue.split

theorem inert_primes : Spec.inertPrimes := Residue.inert

theorem primes_over_three : Spec.primesOverThree := by
  obtain ⟨_, _, hsq, hn, hp, hu⟩ := Eis.ramified_prime
  have hne : ramifiedInteger ≠ 0 := by
    intro h
    simp [h, normSquared] at hn
  let P : NonzeroIdeal :=
    ⟨principal ramifiedInteger, fun h => hne (Ideal.span_singleton_eq_bot.mp h)⟩
  have hr : ramifiedInteger ∈ P.val := Ideal.subset_span (by simp)
  have h3 : (3 : Integer) ∈ P.val := by
    have h := P.val.neg_mem (P.val.pow_mem_of_mem hr 2 (by decide))
    simpa only [hsq, neg_neg] using h
  have hnorm : (idealNorm P : ℝ) = (3 : ℝ) :=
    (Eis.norm_index ramifiedInteger hne).trans hn
  exact ⟨P, rfl, hp, h3, by exact_mod_cast hnorm, Eis.normalized_generator_ramified P rfl, hu⟩

theorem rational_prime_below : Spec.rationalPrimeBelow := by
  intro P hp
  let R := Integer ⧸ P.val
  let : P.val.IsPrime := hp
  let : Finite R := (Residue.prime_residue P hp).2.1
  have hprime : (ringChar R).Prime := CharP.prime_ringChar R
  have hmem (p : ℕ) : (p : Integer) ∈ P.val ↔ ringChar R ∣ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.spec R p
  refine ⟨ringChar R, ⟨hprime, (hmem _).mpr dvd_rfl⟩, fun p hp' => ?_⟩
  exact ((Nat.dvd_prime hp'.1).mp ((hmem p).mp hp'.2)).resolve_left hprime.ne_one |>.symm

theorem rational_prime_cases : Spec.rationalPrimeCases := by
  intro p hp
  have hlt := Nat.mod_lt p (by decide : 0 < 3)
  by_cases h0 : p % 3 = 0
  · have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    exact Or.inl ((h.resolve_left (by decide)).symm)
  · omega

end

end OrdinaryV89.SexticIdealSizes
