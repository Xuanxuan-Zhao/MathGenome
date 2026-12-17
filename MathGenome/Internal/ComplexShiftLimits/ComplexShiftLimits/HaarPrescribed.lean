import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarPrescribed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.HaarPrescribed

open RandomRootsSpec
open HaarPrescribedSpec
open ShiftLimits.Phase (ofPrimeValues_apply_prime)

open private shiftedNat monomial phase_product norm_monomial prefixSum movingPrefix
  endpoint le_endpoint prefixSum_eq_filter haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots
open private iidMarked_from_cancellation monomial_of_nonexceptional_haar
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization

noncomputable section

/-- The truncated valuations at the prescribed primes and tested shifts. -/
private def profile (S : Finset Nat.Primes) (H : Finset ℤ) (K n : ℕ) :
    S × H → Fin (K + 1) :=
  fun i => ⟨min K ((shiftedNat n i.2.val).factorization i.1.val.val),
    Nat.lt_succ_of_le (min_le_left ..)⟩

private def profileWeight (S : Finset Nat.Primes) (H : Finset ℤ) (K : ℕ)
    (u : S × H → Fin (K + 1)) (q c n : ℕ) : ℂ :=
  open Classical in if profile S H K n = u ∧ n % q = c % q then 1 else 0

private theorem profileWeight_bound (S : Finset Nat.Primes) (H : Finset ℤ) (K : ℕ)
    (u : S × H → Fin (K + 1)) (q c n : ℕ) : ‖profileWeight S H K u q c n‖ ≤ 1 := by
  unfold profileWeight
  split <;> simp

private abbrev WeightIndex (S : Finset Nat.Primes) :=
  Σ H : Finset ℤ, Σ K : ℕ, (S × H → Fin (K + 1)) × ℕ × ℕ

private def weightFamily (S : Finset Nat.Primes) : Set (ℕ → ℂ) :=
  Set.range fun j : WeightIndex S => profileWeight S j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

/-- Moving rational interval endpoints are obtained by subtracting two prefixes. -/
private theorem profile_interval (S : Finset Nat.Primes) {H : Finset ℤ} (a : H → ℤ)
    (x : ℕ → Circle) (K : ℕ) (u : S × H → Fin (K + 1)) (q c : ℕ)
    (l v : ℚ) (lc uc : Bool)
    (ht : Tendsto (fun N => average H a (profileWeight S H K u q c) N x) atTop (𝓝 0)) :
    Tendsto (fun N => average H a
      (fun n => if profile S H K n = u then intervalWeight q c l v lc uc N n else 0)
      N x) atTop (𝓝 0) := by
  classical
  let b n := profileWeight S H K u q c n * monomial a n x
  have hb n : ‖b n‖ ≤ 1 := by
    simpa only [b, norm_mul, norm_monomial, mul_one] using profileWeight_bound S H K u q c n
  let U := endpoint uc (v : ℝ)
  let L := endpoint (!lc) (l : ℝ)
  have hU (N : ℕ) : U N ≤ N := min_le_left _ _
  have hL (N : ℕ) : min (L N) (U N) ≤ N := (min_le_right _ _).trans (hU N)
  have hh := (movingPrefix hb ht U hU).sub (movingPrefix hb ht _ hL)
  rw [sub_self] at hh
  apply hh.congr
  intro N
  rw [← sub_div, prefixSum_eq_filter b (hU N), prefixSum_eq_filter b (hL N),
    ← Finset.sum_sub_distrib]
  change _ = (∑ n ∈ Finset.Icc 1 N, (if profile S H K n = u then
      intervalWeight q c l v lc uc N n else 0) * monomial a n x) / (N : ℂ)
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn, hnN⟩ := Finset.mem_Icc.mp hn
  have hupper := le_endpoint uc (v : ℝ) hn hnN
  have hlower : ¬ n ≤ L N ↔
      if lc then (l : ℝ) ≤ (n : ℝ) / N else (l : ℝ) < (n : ℝ) / N := by
    rw [le_endpoint (!lc) (l : ℝ) hn hnN]
    cases lc <;> simp
  change n ≤ U N ↔ _ at hupper
  simp only [intervalWeight, ← hupper, ← hlower, le_min_iff]
  by_cases hu : n ≤ U N <;> by_cases hl : n ≤ L N <;>
    by_cases hp : profile S H K n = u <;> simp [hu, hl, hp, b, profileWeight]

private def primeRatio (S : Finset Nat.Primes) (r : S → Circle) (n : ℕ) : Circle :=
  if h : ∃ p : S, p.val.val = n then r h.choose else 1

private theorem primeRatio_at (S : Finset Nat.Primes) (r : S → Circle) (p : S) :
    primeRatio S r p.val.val = r p := by
  have h : ∃ q : S, q.val.val = p.val.val := ⟨p, rfl⟩
  have he : h.choose = p := Subtype.ext (Subtype.ext h.choose_spec)
  simp [primeRatio, he]

private theorem phase_with_ratio (S : Finset Nat.Primes) (r : S → Circle)
    (x : ℕ → Circle) (k : ℕ) :
    ((ofPrimeValues (fun p => x p * primeRatio S r p) k : Circle) : ℂ) =
      ((ofPrimeValues x k : Circle) : ℂ) *
        ∏ p : S, (r p : ℂ) ^ k.factorization p.val.val := by
  classical
  let T := Finset.univ.image (fun p : S => p.val.val)
  let P := k.primeFactors ∪ T
  have h₁ : k.primeFactors ⊆ P := Finset.subset_union_left
  have h₂ : T ⊆ P := Finset.subset_union_right
  rw [phase_product _ k P h₁, phase_product _ k P h₁]
  simp only [Circle.coe_mul, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_subset h₂ (fun p _ hp => ?_)]
  · rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun p _ => by rw [primeRatio_at]
    · exact fun a _ b _ hab => Subtype.ext (Subtype.ext hab)
  · have he : ¬ ∃ j : S, j.val.val = p := fun ⟨j, hj⟩ =>
      hp (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp [primeRatio, he]

private def profileRotation (S : Finset Nat.Primes) (r : S → Circle)
    {H : Finset ℤ} (a : H → ℤ) {K : ℕ} (u : S × H → Fin (K + 1)) : ℂ :=
  ∏ h : H, (∏ p : S, (r p : ℂ) ^ (u (p, h)).val) ^ a h

private theorem rotation_norm (S : Finset Nat.Primes) (r : S → Circle)
    {H : Finset ℤ} (a : H → ℤ) {K : ℕ} (u : S × H → Fin (K + 1)) :
    ‖profileRotation S r a u‖ = 1 := by
  simp [profileRotation, norm_prod, norm_zpow, norm_pow]

private theorem monomial_with_ratio (S : Finset Nat.Primes) (r : S → Circle)
    {H : Finset ℤ} (a : H → ℤ) (x : ℕ → Circle) {K n : ℕ}
    (hn : ∀ p : S, ∀ h : H, (shiftedNat n h.val).factorization p.val.val ≤ K) :
    monomial a n (fun p => x p * primeRatio S r p) =
      profileRotation S r a (profile S H K n) * monomial a n x := by
  simp only [monomial, profileRotation, phase_with_ratio, mul_zpow, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun h _ => by
    congr 1
    exact Finset.prod_congr rfl fun p _ => by simp [profile, min_eq_right (hn p h)]

/-- Division by the prime power injects these shifted integers into a short prefix. -/
private theorem highValuation_count (p : Nat.Primes) (h : ℤ) (K N : ℕ)
    (hh : h.toNat ≤ N) :
    ((Finset.Icc 1 N).filter
      (fun n => K < (shiftedNat n h).factorization p.val)).card ≤ 2 * N / 2 ^ K := by
  let A := (Finset.Icc 1 N).filter fun n => K < (shiftedNat n h).factorization p.val
  have hval {n : ℕ} (hn : n ∈ A) :
      shiftedNat n h ≠ 0 ∧ p.val ^ K ∣ shiftedNat n h := by
    have hv := (Finset.mem_filter.mp hn).2
    have hk : shiftedNat n h ≠ 0 := by
      intro hk
      simp [hk] at hv
    exact ⟨hk, (p.property.pow_dvd_iff_le_factorization hk).mpr (Nat.le_of_lt hv)⟩
  have hpow : 2 ^ K ≤ p.val ^ K := Nat.pow_le_pow_left p.property.two_le _
  have hpos : 0 < p.val ^ K := pow_pos p.property.pos _
  calc
    A.card ≤ (Finset.Icc 1 (2 * N / 2 ^ K)).card := by
      apply Finset.card_le_card_of_injOn (fun n => shiftedNat n h / p.val ^ K)
      · intro n hn
        obtain ⟨hk, hd⟩ := hval hn
        have hmul := Nat.div_mul_cancel hd
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hs : shiftedNat n h ≤ 2 * N := by
          unfold shiftedNat
          omega
        apply Finset.mem_Icc.mpr
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd) hpos
        · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
          exact ((Nat.mul_le_mul_left _ hpow).trans_eq hmul).trans hs
      · intro n hn m hm he
        change shiftedNat n h / p.val ^ K = shiftedNat m h / p.val ^ K at he
        have he' : shiftedNat n h = shiftedNat m h := by
          rw [← Nat.div_mul_cancel (hval hn).2, ← Nat.div_mul_cancel (hval hm).2, he]
        have h₁ := (hval hn).1
        have h₂ := (hval hm).1
        unfold shiftedNat at he' h₁ h₂
        omega
    _ = 2 * N / 2 ^ K := by simp [Nat.card_Icc]

private def largeValuation (S : Finset Nat.Primes) (H : Finset ℤ) (K n : ℕ) : Prop :=
  ∃ i : S × H, K < (shiftedNat n i.2.val).factorization i.1.val.val

private theorem largeValuation_count (S : Finset Nat.Primes) (H : Finset ℤ) (K N : ℕ)
    (hN : H.sup Int.toNat ≤ N) :
    letI := Classical.propDecidable
    ((Finset.Icc 1 N).filter (largeValuation S H K)).card ≤
      Fintype.card (S × H) * (2 * N / 2 ^ K) := by
  classical
  let V (i : S × H) := (Finset.Icc 1 N).filter
    (fun n => K < (shiftedNat n i.2.val).factorization i.1.val.val)
  have hsubset : ((Finset.Icc 1 N).filter (largeValuation S H K)) ⊆ Finset.univ.biUnion V := by
    intro n hn
    obtain ⟨hn, i, hi⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hn, hi⟩⟩
  refine (Finset.card_le_card hsubset).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ i : S × H, (V i).card ≤ ∑ _i : S × H, 2 * N / 2 ^ K :=
      Finset.sum_le_sum fun i _ => highValuation_count i.1.val i.2.val K N
        ((Finset.le_sup (f := Int.toNat) i.2.property).trans hN)
    _ = _ := by simp

private def truncatedAverage (S : Finset Nat.Primes) (r : S → Circle) {H : Finset ℤ}
    (a : H → ℤ) (x : ℕ → Circle) (K : ℕ) (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N,
    w n * (profileRotation S r a (profile S H K n) * monomial a n x)) / (N : ℂ)

private theorem truncatedAverage_tendsto (S : Finset Nat.Primes) (r : S → Circle)
    {H : Finset ℤ} (a : H → ℤ) (x : ℕ → Circle) (K q c : ℕ) (l v : ℚ) (lc uc : Bool)
    (ht : ∀ u : S × H → Fin (K + 1),
      Tendsto (fun N => average H a (profileWeight S H K u q c) N x) atTop (𝓝 0)) :
    Tendsto (fun N => truncatedAverage S r a x K (intervalWeight q c l v lc uc N) N)
      atTop (𝓝 0) := by
  classical
  let w := intervalWeight q c l v lc uc
  have hsum := tendsto_finsetSum (Finset.univ : Finset (S × H → Fin (K + 1))) fun u _ =>
    (profile_interval S a x K u q c l v lc uc (ht u)).const_mul (profileRotation S r a u)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  apply hsum.congr
  intro N
  change (∑ u : S × H → Fin (K + 1), profileRotation S r a u *
    ((∑ n ∈ Finset.Icc 1 N, (if profile S H K n = u then w N n else 0) *
      monomial a n x) / (N : ℂ))) = _
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold truncatedAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single (profile S H K n)]
  · simp only [ite_true]
    ring
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

private theorem truncation_error (S : Finset Nat.Primes) (r : S → Circle)
    {H : Finset ℤ} (a : H → ℤ) (x : ℕ → Circle)
    (K N : ℕ) (hN : H.sup Int.toNat ≤ N) (hpos : 0 < N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖average H a w N (fun p => x p * primeRatio S r p) -
      truncatedAverage S r a x K w N‖ ≤ 4 * (Fintype.card (S × H) : ℝ) / (2 : ℝ) ^ K := by
  classical
  let y p := x p * primeRatio S r p
  let b n := w n * monomial a n y -
    w n * (profileRotation S r a (profile S H K n) * monomial a n x)
  have hb n : ‖b n‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simpa [b, norm_mul, norm_monomial, rotation_norm, one_add_one_eq_two] using
      (add_le_add (hw n) (hw n)))
  let V := (Finset.Icc 1 N).filter (largeValuation S H K)
  have he : (∑ n ∈ V, b n) = ∑ n ∈ Finset.Icc 1 N, b n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hv
    have hh : ¬ largeValuation S H K n := fun h => hv (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hc (p : S) (h : H) : (shiftedNat n h.val).factorization p.val.val ≤ K :=
      le_of_not_gt fun he => hh ⟨(p, h), he⟩
    simp only [b, y, monomial_with_ratio S r a x hc, sub_self]
  change ‖(∑ n ∈ Finset.Icc 1 N, _) / (N : ℂ) - (∑ n ∈ Finset.Icc 1 N, _) / (N : ℂ)‖ ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib]
  change ‖(∑ n ∈ Finset.Icc 1 N, b n) / (N : ℂ)‖ ≤ _
  rw [← he, norm_div, Complex.norm_natCast]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
  have hcount : (V.card : ℝ) ≤ (Fintype.card (S × H) : ℝ) * (2 * (N : ℝ) / (2 : ℝ)^K) := by
    have hcard := largeValuation_count S H K N hN
    have hdiv : ((2 * N / 2 ^ K : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / (2 : ℝ)^K := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self (2 * N) (2 ^ K)
    exact (Nat.cast_le.mpr hcard).trans (by simpa only [Nat.cast_mul] using
      (mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (Fintype.card (S × H) : ℝ) by positivity)))
  calc
    ‖∑ n ∈ V, b n‖ / (N : ℝ) ≤ (2 * (V.card : ℝ)) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNr.le
      refine (norm_sum_le _ _).trans ?_
      simpa [mul_comm] using (Finset.sum_le_sum fun n (_ : n ∈ V) => hb n)
    _ ≤ (2 * ((Fintype.card (S × H) : ℝ) * (2 * (N : ℝ) / (2 : ℝ)^K))) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) hNr.le
    _ = _ := by field_simp; ring

private theorem overwriteCancellation (S : Finset Nat.Primes) (r : S → Circle)
    (x : ℕ → Circle)
    (hx : ∀ (H : Finset ℤ) (a : H → ℤ), (∃ h, Exceptional none (a h)) →
      ∀ w ∈ weightFamily S, Tendsto (fun N => average H a w N x) atTop (𝓝 0))
    (H : Finset ℤ) (a : H → ℤ) (he : ∃ h, Exceptional none (a h))
    (q c : ℕ) (l v : ℚ) (lc uc : Bool) :
    Tendsto (fun N => average H a (intervalWeight q c l v lc uc N) N
      (fun p => x p * primeRatio S r p)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun e he => Eventually.of_forall fun _ => he.trans_le (norm_nonneg _), ?_⟩
  intro e hp
  have hsmall : Tendsto (fun K : ℕ => 4 * (Fintype.card (S × H) : ℝ) / (2 : ℝ)^K)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hsmall).2 (e / 2) (by positivity)).exists
  let w := intervalWeight q c l v lc uc
  have ht := truncatedAverage_tendsto S r a x K q c l v lc uc
    (fun u => hx H a he _ ⟨⟨H, K, u, q, c⟩, rfl⟩)
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp ht
  filter_upwards [(tendsto_order.mp hnorm).2 (e / 2) (by positivity),
    eventually_ge_atTop (H.sup Int.toNat), eventually_ge_atTop 1] with N hN hH hpos
  let A := average H a (w N) N (fun p => x p * primeRatio S r p)
  let B := truncatedAverage S r a x K (w N) N
  have hb n : ‖w N n‖ ≤ 1 := by
    unfold w intervalWeight
    rw [apply_ite (fun z : ℂ => ‖z‖)]
    rw [apply_ite (fun d : ℝ => d ≤ 1)]
    simp
  have herr := truncation_error S r a x K N hH hpos (w N) hb
  change ‖A‖ < e
  calc
    ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    _ < e / 2 + e / 2 := add_lt_add (herr.trans_lt hK) hN
    _ = e := by ring

/-- Overwriting finitely many prime phases preserves marked Haar convergence
for a sample satisfying cancellation on all truncated valuation profiles. -/
theorem prescribedPrimeHaar : prescribedPrimeHaarStatement := by
  classical
  intro S v
  let : IsProbabilityMeasure (law none) := by unfold law; infer_instance
  have hB : (weightFamily S).Countable := Set.countable_range _
  have hbound : ∀ w ∈ weightFamily S, ∀ n, ‖w n‖ ≤ 1 := by
    rintro w ⟨⟨H, K, u, q, c⟩, rfl⟩ n
    exact profileWeight_bound S H K u q c n
  obtain ⟨x, hx⟩ := (RandomRoots.cancellation none (weightFamily S) hB hbound).exists
  let r (p : S) := (x p.val.val)⁻¹ * v p
  let y p := x p * primeRatio S r p
  refine ⟨ofPrimeValues y, ?_, ?_⟩
  · intro p
    rw [ofPrimeValues_apply_prime _ _ p.val.property]
    simp [y, primeRatio_at, r]
  · apply iidMarked_from_cancellation none y ShiftLimits.ProcessSpec.circleHaar
    · intro H a he q c _ l u lc uc
      exact overwriteCancellation S r x hx H a he q c l u lc uc
    · intro a
      by_cases ha : a = 0
      · simp [ha, Exceptional]
      · simpa [Exceptional, ha] using haarMoment ha
    · exact monomial_of_nonexceptional_haar (ofPrimeValues y)

end
end ComplexShiftLimits.HaarPrescribed
