import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPrimeIdeals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticPrimeIdeals

open LocalUniformity.Eisenstein
open scoped BigOperators

noncomputable section

open private idealFinset mem_idealFinset idealFinset_linear_bound idealMul idealNorm_mul
  normCard normCard_pow norm_product prime_norm_at_least_two from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private abbrev q (I : NonzeroIdeal) : ℝ := idealNorm I

private theorem q_pos (I : NonzeroIdeal) : 0 < q I := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem q_one_le (I : NonzeroIdeal) : 1 ≤ q I := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem q_two_le {P : NonzeroIdeal} (hP : P.val.IsPrime) : 2 ≤ q P := by
  exact_mod_cast prime_norm_at_least_two (Ideal.prime_of_isPrime P.property hP)

private theorem idealFinset_card (x : ℝ) : (idealFinset x).card = Nat.card (idealsUpTo x) := by
  let := (ZCount.ideals_up_to_finite x).fintype
  rw [Nat.card_eq_fintype_card]
  exact Set.Finite.card_toFinset (ZCount.ideals_up_to_finite x)

private def c : ℝ := Real.pi / (3 * Real.sqrt 3)

private theorem c_pos : 0 < c := by unfold c; positivity

private theorem count_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |((idealFinset x).card : ℝ) - c * x| ≤ C * Real.sqrt x := by
  obtain ⟨C, hC, h⟩ := SexticIdealSizes.ideal_count
  exact ⟨C, hC, fun x hx => by rw [idealFinset_card]; exact h x hx⟩

/-- A linear counting bound gives a square-root bound after reweighting by inverse
square root. Splitting at `x / 4` makes the inductive contribution contract by one half. -/
private theorem sqrt_weight_bound {ι : Type*} (v w : ι → ℝ)
    (s : ℝ → Finset ι) (p : ι → Prop) (hs : ∀ x i, i ∈ s x ↔ p i ∧ 1 ≤ v i ∧ v i ≤ x)
    (hw : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 ≤ C)
    (hlin : ∀ x, 1 ≤ x → (∑ i ∈ s x, w i) ≤ C * x)
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ s x, w i / Real.sqrt (v i)) ≤ 4 * C * Real.sqrt x := by
  classical
  suffices h : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ = n →
      (∑ i ∈ s x, w i / Real.sqrt (v i)) ≤ 4 * C * Real.sqrt x by
    exact h _ _ hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hn
    by_cases hx1 : 1 ≤ x
    · have hx0 : 0 < x := by linarith
      have hn' : 1 ≤ n := by rw [← hn]; exact Nat.le_floor (by simpa using hx1)
      have hlt : ⌊x / 4⌋₊ < n := by
        apply Nat.floor_lt (by positivity : 0 ≤ x / 4) |>.2
        have hb := Nat.lt_floor_add_one x
        rw [hn] at hb
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn'
        linarith
      have hsmall := ih _ hlt (x / 4) (by positivity) rfl
      have hsub : s (x / 4) ⊆ s x := by
        intro i hi
        obtain ⟨hip, hi1, hi2⟩ := (hs _ _).1 hi
        exact (hs _ _).2 ⟨hip, hi1, hi2.trans (by linarith)⟩
      have hsr : Real.sqrt (x / 4) = Real.sqrt x / 2 := by
        rw [Real.sqrt_div hx, show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hbig :
          (∑ i ∈ s x \ s (x / 4), w i / Real.sqrt (v i)) ≤ 2 * C * Real.sqrt x := by
        calc
          _ ≤ ∑ i ∈ s x \ s (x / 4), w i / (Real.sqrt x / 2) := by
            apply Finset.sum_le_sum
            intro i hi
            obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp hi
            obtain ⟨hp, hv, _⟩ := (hs _ _).mp hi
            have hv' : x / 4 ≤ v i := le_of_lt (lt_of_not_ge fun h => hi' ((hs _ _).mpr ⟨hp, hv, h⟩))
            exact div_le_div_of_nonneg_left (hw i) (by positivity)
              (hsr ▸ Real.sqrt_le_sqrt hv')
          _ = (∑ i ∈ s x \ s (x / 4), w i) / (Real.sqrt x / 2) := by
            rw [Finset.sum_div]
          _ ≤ (C * x) / (Real.sqrt x / 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun i _ _ => hw i)).trans (hlin _ hx1)
          _ = _ := by
            field_simp [ne_of_gt (Real.sqrt_pos.2 hx0)]
            nlinarith [Real.sq_sqrt hx]
      rw [hsr] at hsmall
      have hadd := Finset.sum_sdiff hsub (f := fun i => w i / Real.sqrt (v i))
      linarith
    · have hempty : s x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        hx1 (((hs x i).mp hi).2.1.trans ((hs x i).mp hi).2.2)
      rw [hempty, Finset.sum_empty]
      positivity

private def primes (x : ℝ) : Finset NonzeroIdeal :=
  open Classical in (idealFinset x).filter fun P => P.val.IsPrime

private theorem mem_primes {x : ℝ} {P : NonzeroIdeal} :
    P ∈ primes x ↔ q P ≤ x ∧ P.val.IsPrime := by
  classical
  exact Finset.mem_filter.trans (and_congr_left' mem_idealFinset)

private theorem rational_fiber (p : ℕ) (hp : p.Prime) :
    ∃ s : Finset NonzeroIdeal, s.card ≤ 2 ∧
      ∀ P : NonzeroIdeal, P.val.IsPrime → (p : Integer) ∈ P.val →
        P ∈ s ∧ p ≤ idealNorm P ∧ idealNorm P ≤ p ^ 2 := by
  classical
  have hpp : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  rcases SexticIdealSizes.rational_prime_cases p hp with rfl | h | h
  · obtain ⟨P, _, _, _, hn, _, hu⟩ := SexticIdealSizes.primes_over_three
    refine ⟨{P}, by simp, fun Q hQ hm => ?_⟩
    have he : Q = P := Subtype.ext (hu Q.val hQ (by exact_mod_cast hm))
    subst Q
    simp [hn]
  · obtain ⟨a, b, hab, ha, hb, hc, P, Q, hPQ, hP, hQ, he, hnP, hnQ, hu, _⟩ :=
      SexticIdealSizes.split_primes p hp h
    refine ⟨{P, Q}, by simp [hPQ], fun R hR hm => ?_⟩
    rcases hu R.val hR hm with e | e
    · have : R = P := Subtype.ext e
      subst R
      simp [hnP, hpp]
    · have : R = Q := Subtype.ext e
      subst R
      simp [hnQ, hpp]
  · obtain ⟨_, P, he, hP, hn, hu, _⟩ := SexticIdealSizes.inert_primes p hp h
    refine ⟨{P}, by simp, fun Q hQ hm => ?_⟩
    have : Q = P := Subtype.ext (hu Q.val hQ hm)
    subst Q
    simp [hn, hpp]

private def below (P : NonzeroIdeal) : ℕ :=
  open Classical in
  if h : P.val.IsPrime then Classical.choose (SexticIdealSizes.rational_prime_below P h) else 0

private theorem below_spec {P : NonzeroIdeal} (hP : P.val.IsPrime) :
    (below P).Prime ∧ (below P : Integer) ∈ P.val := by
  unfold below
  rw [dite_eq_left hP]
  exact (Classical.choose_spec (SexticIdealSizes.rational_prime_below P hP)).1


private abbrev Power := NonzeroIdeal × ℕ

private abbrev size (a : Power) : ℝ := q a.1 ^ a.2

private def weight (a : Power) : ℝ := Real.log (q a.1)

private theorem weight_nonneg (a : Power) : 0 ≤ weight a :=
  Real.log_nonneg (q_one_le a.1)

private def powers (x : ℝ) : Finset Power :=
  open Classical in
  ((primes x) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter fun a => size a ≤ x

private theorem mem_powers {x : ℝ} {a : Power} :
    a ∈ powers x ↔ a.1.val.IsPrime ∧ 1 ≤ a.2 ∧ size a ≤ x := by
  classical
  constructor
  · intro h
    obtain ⟨h, hx⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, hk⟩ := Finset.mem_product.mp h
    exact ⟨(mem_primes.mp hp).2, (Finset.mem_Icc.mp hk).1, hx⟩
  · rintro ⟨hP, hk, hx⟩
    have hq : q a.1 ≤ size a := by
      simpa using pow_le_pow_right₀ (q_one_le a.1) hk
    have hkn : a.2 ≤ idealNorm a.1 ^ a.2 :=
      (Nat.lt_two_pow_self (n := a.2)).le.trans (Nat.pow_le_pow_left (by exact_mod_cast q_two_le hP) _)
    have hkx : (a.2 : ℝ) ≤ size a := by exact_mod_cast hkn
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_primes.mpr ⟨hq.trans hx, hP⟩, Finset.mem_Icc.mpr
        ⟨hk, Nat.le_floor (hkx.trans hx)⟩⟩, hx⟩

private theorem size_one_le (a : Power) : 1 ≤ size a := one_le_pow₀ (q_one_le a.1)

private def rationalPower (a : Power) : ℕ := below a.1 ^ a.2

private theorem psi_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (∑ a ∈ powers x, weight a) ≤ C * x := by
  classical
  obtain ⟨C, hC, hψ⟩ := PrimeCounts.psiBound
  refine ⟨4 * C, by positivity, fun x hx => ?_⟩
  by_cases hx2 : 2 ≤ x
  · let u := Finset.Ioc 0 ⌊x⌋₊
    have hmaps : ∀ a ∈ powers x, rationalPower a ∈ u := by
      intro a ha
      obtain ⟨hP, hk, hax⟩ := mem_powers.mp ha
      obtain ⟨hp, hm⟩ := below_spec hP
      obtain ⟨_, _, hv⟩ := rational_fiber (below a.1) hp
      have hle : rationalPower a ≤ idealNorm a.1 ^ a.2 :=
        Nat.pow_le_pow_left (hv a.1 hP hm).2.1 _
      exact Finset.mem_Ioc.mpr ⟨pow_pos hp.pos _, Nat.le_floor
        ((show (rationalPower a : ℝ) ≤ size a by exact_mod_cast hle).trans hax)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps weight]
    calc
      _ ≤ ∑ n ∈ u, 4 * ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n hn
        let fiber := (powers x).filter fun a => rationalPower a = n
        change (∑ a ∈ fiber, weight a) ≤ _
        by_cases he : fiber.Nonempty
        · obtain ⟨b, hb⟩ := he
          obtain ⟨hb', hbn⟩ := Finset.mem_filter.mp hb
          obtain ⟨hbP, hbk, _⟩ := mem_powers.mp hb'
          have hp := (below_spec hbP).1
          obtain ⟨s, hs, hs'⟩ := rational_fiber (below b.1) hp
          have hf : ∀ a ∈ fiber, below a.1 = below b.1 ∧ a.2 = b.2 ∧
              a.1 ∈ s ∧ q a.1 ≤ (below b.1 : ℝ) ^ 2 := by
            intro a ha
            obtain ⟨ha', han⟩ := Finset.mem_filter.mp ha
            obtain ⟨haP, hak, _⟩ := mem_powers.mp ha'
            obtain ⟨hap, ham⟩ := below_spec haP
            obtain ⟨hep, hek⟩ := hap.pow_inj' hp (by omega : a.2 ≠ 0)
              (by omega : b.2 ≠ 0) (han.trans hbn.symm)
            have H := hs' a.1 haP (by simpa [hep] using ham)
            exact ⟨hep, hek, H.1, by exact_mod_cast H.2.2⟩
          have hcard : fiber.card ≤ 2 := by
            calc
              fiber.card = (fiber.image Prod.fst).card := by
                symm
                apply Finset.card_image_of_injOn
                intro a ha d hd e
                exact Prod.ext e (((hf a ha).2.1).trans ((hf d hd).2.1).symm)
              _ ≤ s.card := Finset.card_le_card (by
                intro P hP
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hP
                exact (hf a ha).2.2.1)
              _ ≤ 2 := hs
          have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (below b.1 : ℝ) := by
            rw [← hbn, rationalPower, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hp]
          rw [hΛ]
          have hlog : 0 ≤ Real.log (below b.1 : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
          calc
            _ ≤ ∑ _ ∈ fiber, 2 * Real.log (below b.1 : ℝ) := by
              apply Finset.sum_le_sum
              intro a ha
              simpa [weight, Real.log_pow] using Real.log_le_log (q_pos a.1) (hf a ha).2.2.2
            _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard' : (fiber.card : ℝ) ≤ 2 := by exact_mod_cast hcard
              nlinarith [mul_le_mul_of_nonneg_right hcard' hlog]
        · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
          exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      _ = 4 * Chebyshev.psi x := by rw [Chebyshev.psi, Finset.mul_sum]
      _ ≤ _ := by linarith [hψ x hx2]
  · have hempty : powers x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
      obtain ⟨haP, hk, hax⟩ := mem_powers.mp ha
      have hq : q a.1 ≤ size a := by simpa using pow_le_pow_right₀ (q_one_le a.1) hk
      exact hx2 ((q_two_le haP).trans (hq.trans hax))
    rw [hempty, Finset.sum_empty]
    positivity


private def powerIdeal (a : Power) : NonzeroIdeal :=
  ⟨a.1.val ^ a.2, pow_ne_zero _ a.1.property⟩

private theorem q_powerIdeal (a : Power) : q (powerIdeal a) = size a := by
  have h := normCard_pow a.1.property a.2
  exact_mod_cast h

private theorem q_mul (I J : NonzeroIdeal) : q (idealMul (I, J)) = q I * q J := by
  exact_mod_cast idealNorm_mul (I, J)

private theorem size_pos (a : Power) : 0 < size a := pow_pos (q_pos a.1) _

private theorem powerFactor (a : Power) (I : NonzeroIdeal)
    (h : I.val ≤ (powerIdeal a).val) : ∃ J : NonzeroIdeal, idealMul (powerIdeal a, J) = I := by
  rcases Ideal.dvd_iff_le.mpr h with ⟨J, hJ⟩
  have hJ0 : J ≠ 0 := fun he => I.property (by rw [hJ, he, mul_zero]; rfl)
  exact ⟨⟨J, hJ0⟩, Subtype.ext hJ.symm⟩

private theorem size_le_of_dvd (a : Power) (I : NonzeroIdeal)
    (h : I.val ≤ (powerIdeal a).val) : size a ≤ q I := by
  obtain ⟨J, hJ⟩ := powerFactor a I h
  have hq : q I = size a * q J := by
    rw [← hJ, q_mul, q_powerIdeal]
  rw [hq]
  exact le_mul_of_one_le_right (by positivity : 0 ≤ size a) (q_one_le J)

open UniqueFactorizationMonoid
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

/-- Unique factorization counts one copy of `log q_P` for each positive
exponent whose power of `P` divides the ideal. -/
private theorem log_eq_sum_dividing_powers (x : ℝ) (I : NonzeroIdeal)
    (hI : I ∈ idealFinset x) :
    open Classical in
    Real.log (q I) = ∑ a ∈ (powers x).filter (fun a => I.val ≤ (powerIdeal a).val), weight a := by
  classical
  let m := normalizedFactors I.val
  let t := m.toFinset.sigma fun P => Finset.Icc 1 (m.count P)
  have hprime (P : Ideal Integer) (h : P ∈ m.toFinset) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)
  let f : Sigma (fun _ : Ideal Integer => ℕ) → ℝ :=
    fun a => Real.log (normCard a.1 : ℝ)
  calc
    _ = ∑ P ∈ m.toFinset, (m.count P : ℝ) * Real.log (normCard P : ℝ) := by
      have hn := norm_product I
      change idealNorm I = ∏ P ∈ m.toFinset, normCard P ^ m.count P at hn
      rw [show q I = ∏ P ∈ m.toFinset, (normCard P : ℝ) ^ m.count P by exact_mod_cast hn]
      rw [Real.log_prod]
      · simp_rw [Real.log_pow]
      · intro P hP
        have hp : 2 ≤ normCard P := prime_norm_at_least_two (hprime P hP)
        positivity
    _ = ∑ a ∈ t, f a := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro P hP
      simp [f, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = _ := by
      let g (a : Sigma (fun _ : Ideal Integer => ℕ)) (ha : a ∈ t) : Power :=
        (⟨a.1, (hprime a.1 (Finset.mem_sigma.mp ha).1).ne_zero⟩, a.2)
      apply Finset.sum_bij g
      · intro a ha
        obtain ⟨haP, hak⟩ := Finset.mem_sigma.mp ha
        obtain ⟨hk, hk'⟩ := Finset.mem_Icc.mp hak
        have hp := hprime _ haP
        have hd : I.val ≤ (powerIdeal (g a ha)).val :=
          (Eis.valuation_le_iff _ I (Ideal.isPrime_of_prime hp) hp.ne_zero _).mp
            (by change a.2 ≤ Eis.idealValuation a.1 I
                rw [valuation_eq_count]
                exact hk')
        exact Finset.mem_filter.mpr ⟨mem_powers.mpr ⟨Ideal.isPrime_of_prime hp, hk,
          (size_le_of_dvd _ I hd).trans (mem_idealFinset.mp hI)⟩, hd⟩
      · intro a ha b hb h
        obtain ⟨a, k⟩ := a
        obtain ⟨b, l⟩ := b
        have h1 : a = b := congrArg (fun p : Power => p.1.val) h
        have h2 : k = l := congrArg Prod.snd h
        subst b
        subst l
        rfl
      · intro a ha
        obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
        obtain ⟨hP, hk, _⟩ := mem_powers.mp ha
        have hcount := (Eis.valuation_le_iff _ I hP a.1.property _).mpr hd
        change a.2 ≤ Eis.idealValuation a.1.val I at hcount
        rw [valuation_eq_count] at hcount
        have hm : a.1.val ∈ m.toFinset := Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (lt_of_lt_of_le (by omega) hcount))
        exact ⟨⟨a.1.val, a.2⟩, Finset.mem_sigma.mpr
          ⟨hm, Finset.mem_Icc.mpr ⟨hk, hcount⟩⟩, rfl⟩
      · intro a ha
        rfl

private theorem count_multiples (a : Power) (x : ℝ) :
    open Classical in
    ((idealFinset x).filter (fun I => I.val ≤ (powerIdeal a).val)).card =
      (idealFinset (x / size a)).card := by
  classical
  symm
  apply Finset.card_bij (fun J _ => idealMul (powerIdeal a, J))
  · intro J hJ
    have hJ' := mem_idealFinset.mp hJ
    have hs := size_pos a
    apply Finset.mem_filter.mpr
    refine ⟨mem_idealFinset.mpr ?_, Ideal.mul_le_left⟩
    change q (idealMul (powerIdeal a, J)) ≤ x
    rw [q_mul, q_powerIdeal]
    exact mul_comm (size a) (q J) ▸ (le_div_iff₀ hs).mp hJ'
  · intro J hJ K hK he
    apply Subtype.ext
    have h := congrArg Subtype.val he
    exact mul_left_cancel₀ (powerIdeal a).property h
  · intro I hI
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hI
    obtain ⟨J, hJ⟩ := powerFactor a I hd
    refine ⟨J, mem_idealFinset.mpr ((le_div_iff₀ (size_pos a)).mpr ?_), hJ⟩
    have h := mem_idealFinset.mp hm
    change q I ≤ x at h
    rw [← hJ, q_mul, q_powerIdeal, mul_comm] at h
    exact h

private theorem log_sum_convolution (x : ℝ) :
    ∑ I ∈ idealFinset x, Real.log (q I) =
      ∑ a ∈ powers x, weight a * ((idealFinset (x / size a)).card : ℝ) := by
  classical
  calc
    _ = ∑ I ∈ idealFinset x, ∑ a ∈ powers x,
        if I.val ≤ (powerIdeal a).val then weight a else 0 := by
      exact Finset.sum_congr rfl fun I hI => by
        rw [log_eq_sum_dividing_powers x I hI, Finset.sum_filter]
    _ = ∑ a ∈ powers x, ∑ I ∈ idealFinset x,
        if I.val ≤ (powerIdeal a).val then weight a else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count_multiples, mul_comm]


private theorem log_le_two_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h
  linarith

private theorem log_sum_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ I ∈ idealFinset x, Real.log (q I)) - c * x * Real.log x| ≤ C * x := by
  classical
  obtain ⟨C, hC, h⟩ := count_error
  obtain ⟨B, hB, hb⟩ := idealFinset_linear_bound
  refine ⟨8 * B + 2 * C, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hweight := sqrt_weight_bound q (fun _ => 1) idealFinset (fun _ => True)
    (fun y I => ⟨fun hI => ⟨trivial, q_one_le I, mem_idealFinset.mp hI⟩,
      fun hI => mem_idealFinset.mpr hI.2.2⟩)
    (fun _ => zero_le_one) B hB.le (by simpa [nsmul_eq_mul] using hb) x hx0.le
  have hgap : (∑ I ∈ idealFinset x, (Real.log x - Real.log (q I))) ≤ 8 * B * x := by
    calc
      _ ≤ ∑ I ∈ idealFinset x, (2 * Real.sqrt x) * (1 / Real.sqrt (q I)) := by
        apply Finset.sum_le_sum
        intro I hI
        rw [← Real.log_div hx0.ne' (q_pos I).ne']
        have h := log_le_two_sqrt (div_pos hx0 (q_pos I))
        rw [Real.sqrt_div hx0.le] at h
        simpa [div_eq_mul_inv, mul_assoc] using h
      _ = (2 * Real.sqrt x) * (∑ I ∈ idealFinset x, 1 / Real.sqrt (q I)) :=
        (Finset.mul_sum ..).symm
      _ ≤ (2 * Real.sqrt x) * (4 * B * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by nlinarith [Real.mul_self_sqrt hx0.le]
  have hgap0 : 0 ≤ ∑ I ∈ idealFinset x, (Real.log x - Real.log (q I)) :=
    Finset.sum_nonneg fun I hI =>
      sub_nonneg.mpr (Real.log_le_log (q_pos I) (mem_idealFinset.mp hI))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hgap hgap0
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have he :
      |((idealFinset x).card : ℝ) * Real.log x - c * x * Real.log x| ≤ 2 * C * x := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hxlog]
    calc
      _ ≤ (C * Real.sqrt x) * Real.log x := mul_le_mul_of_nonneg_right (h x hx) hxlog
      _ ≤ (C * Real.sqrt x) * (2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt hx0) (by positivity)
      _ = _ := by nlinarith [Real.mul_self_sqrt hx0.le]
  have he' := abs_le.mp he
  exact abs_le.mpr ⟨by linarith [he'.1], by linarith [he'.2]⟩

private def powerReciprocal (x : ℝ) : ℝ :=
  ∑ a ∈ powers x, weight a / size a

private theorem power_reciprocal_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |powerReciprocal x - Real.log x| ≤ C := by
  classical
  obtain ⟨B, hB, hlin⟩ := psi_linear
  obtain ⟨D, hD, hcount⟩ := count_error
  obtain ⟨E, hE, hlog⟩ := log_sum_error
  refine ⟨(4 * B * D + E) / c, div_pos (by positivity) c_pos, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hweight := sqrt_weight_bound size weight powers
    (fun a => a.1.val.IsPrime ∧ 1 ≤ a.2)
    (fun y a => ⟨fun h => by
      obtain ⟨hp, hk, hl⟩ := mem_powers.mp h
      exact ⟨⟨hp, hk⟩, size_one_le a, hl⟩,
      fun h => mem_powers.mpr ⟨h.1.1, h.1.2, h.2.2⟩⟩)
    weight_nonneg B hB.le hlin x hx0.le
  have he :
      |(∑ I ∈ idealFinset x, Real.log (q I)) - c * x * powerReciprocal x| ≤ 4 * B * D * x := by
    rw [log_sum_convolution, powerReciprocal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ powers x, |weight a * ((idealFinset (x / size a)).card : ℝ) -
          c * x * (weight a / size a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ powers x, (D * Real.sqrt x) * (weight a / Real.sqrt (size a)) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha1 : 1 ≤ x / size a := (le_div_iff₀ (size_pos a)).mpr
          (by simpa using (mem_powers.mp ha).2.2)
        have h := hcount (x / size a) ha1
        have heq : weight a * ((idealFinset (x / size a)).card : ℝ) -
            c * x * (weight a / size a) =
            weight a * (((idealFinset (x / size a)).card : ℝ) - c * (x / size a)) := by ring
        rw [heq, abs_mul, abs_of_nonneg (weight_nonneg a)]
        refine (mul_le_mul_of_nonneg_left h (weight_nonneg a)).trans_eq ?_
        rw [Real.sqrt_div hx0.le]
        ring
      _ = (D * Real.sqrt x) * (∑ a ∈ powers x, weight a / Real.sqrt (size a)) :=
        (Finset.mul_sum ..).symm
      _ ≤ (D * Real.sqrt x) * (4 * B * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by
        calc
          _ = 4 * B * D * (Real.sqrt x * Real.sqrt x) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hx0.le]
  have hb :
      |c * x * (powerReciprocal x - Real.log x)| ≤ (4 * B * D + E) * x := by
    have hh := abs_sub_le (c * x * powerReciprocal x)
      (∑ I ∈ idealFinset x, Real.log (q I)) (c * x * Real.log x)
    rw [abs_sub_comm (c * x * powerReciprocal x) (∑ I ∈ idealFinset x, Real.log (q I))] at hh
    rw [mul_sub]
    linarith [hlog x hx]
  rw [abs_mul, abs_of_pos (mul_pos c_pos hx0)] at hb
  apply (le_div_iff₀ c_pos).mpr
  apply le_of_mul_le_mul_right _ hx0
  nlinarith only [hb]


private theorem higher_power_term (a : Power) (hp : a.1.val.IsPrime) (hk : 2 ≤ a.2) :
    weight a / size a ≤ 8 * q a.1 ^ (-(3 / 2) : ℝ) * (1 / 2 : ℝ) ^ a.2 := by
  obtain ⟨P, k⟩ := a
  have hq := q_pos P
  have hq2 := q_two_le hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  change Real.log (q P) / q P ^ (2 + j) ≤ _
  have hden : q P ^ 2 * (2 : ℝ) ^ j ≤ q P ^ (2 + j) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq2 _) (by positivity)
  calc
    _ ≤ Real.log (q P) / (q P ^ 2 * (2 : ℝ) ^ j) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (q_one_le P)) (by positivity) hden
    _ ≤ (2 * Real.sqrt (q P)) / (q P ^ 2 * (2 : ℝ) ^ j) :=
      div_le_div_of_nonneg_right (log_le_two_sqrt hq) (by positivity)
    _ = _ := by
      change 2 * Real.sqrt (q P) / (q P ^ 2 * (2 : ℝ) ^ j) =
        8 * q P ^ (-(3 / 2) : ℝ) * (1 / 2 : ℝ) ^ (2 + j)
      have hqR : Real.sqrt (q P) / q P ^ 2 = q P ^ (-(3 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
        norm_num
      rw [← hqR, pow_add]
      norm_num
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]
      ring

private theorem higher_power_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      (∑ a ∈ (powers x).filter (fun a => 2 ≤ a.2), weight a / size a) ≤ C := by
  classical
  let g (I : NonzeroIdeal) : ℝ := q I ^ (-(3 / 2) : ℝ)
  let G := ∑' I, g I
  have hg : ∀ I, 0 ≤ g I := fun I => Real.rpow_nonneg (q_pos I).le _
  have hG : 0 ≤ G := tsum_nonneg hg
  refine ⟨16 * G, by positivity, fun x => ?_⟩
  let s := (primes x) ×ˢ Finset.Icc 1 ⌊x⌋₊
  let f (a : Power) := 8 * g a.1 * (1 / 2 : ℝ) ^ a.2
  have hf : ∀ a, 0 ≤ f a := by intro a; dsimp [f]; positivity
  have hsub : (powers x).filter (fun a => 2 ≤ a.2) ⊆ s := by
    intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  calc
    _ ≤ ∑ a ∈ (powers x).filter (fun a => 2 ≤ a.2), f a := by
      exact Finset.sum_le_sum fun a ha => higher_power_term a
        (mem_powers.mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ s, f a := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hf a
    _ = (8 * ∑ I ∈ primes x, g I) * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ k) := by
      change (∑ a ∈ (primes x) ×ˢ Finset.Icc 1 ⌊x⌋₊, (8 * g a.1) * (1 / 2 : ℝ) ^ a.2) = _
      rw [Finset.sum_product, Finset.mul_sum (primes x) g 8,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ ≤ (8 * G) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (SexticIdealSizes.norm_series.sum_le_tsum _ fun I _ => hg I) (by norm_num)
      · have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hh := hs.sum_le_tsum (Finset.Icc 1 ⌊x⌋₊) (fun k _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
        convert hh using 1
        norm_num
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · positivity
    _ = _ := by ring

private def primeReciprocal (x : ℝ) : ℝ :=
  ∑ P ∈ primes x, Real.log (q P) / q P

private theorem prime_reciprocal_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |primeReciprocal x - Real.log x| ≤ C := by
  classical
  obtain ⟨C, hC, h⟩ := power_reciprocal_error
  obtain ⟨D, hD, hd⟩ := higher_power_bound
  refine ⟨C + D, by positivity, fun x hx => ?_⟩
  have hs : (∑ a ∈ (powers x).filter (fun a => ¬ 2 ≤ a.2), weight a / size a) =
      primeReciprocal x := by
    unfold primeReciprocal
    symm
    apply Finset.sum_bij (fun P _ => (P, 1))
    · intro P hP
      obtain ⟨hPx, hp⟩ := mem_primes.mp hP
      exact Finset.mem_filter.mpr ⟨mem_powers.mpr ⟨hp, by norm_num, by simpa only [size, pow_one] using hPx⟩, by norm_num⟩
    · intro P _ Q _ he
      exact congrArg Prod.fst he
    · intro a ha
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
      obtain ⟨hp, hk, hax⟩ := mem_powers.mp ha
      have he : a.2 = 1 := by omega
      refine ⟨a.1, mem_primes.mpr ⟨?_, hp⟩, Prod.ext rfl he.symm⟩
      simpa only [size, he, pow_one] using hax
    · intro P hP
      simp [weight, size]
  have hsplit := Finset.sum_filter_add_sum_filter_not (powers x) (fun a => 2 ≤ a.2)
    (fun a => weight a / size a)
  rw [hs, ← powerReciprocal] at hsplit
  have h0 : 0 ≤ ∑ a ∈ (powers x).filter (fun a => 2 ≤ a.2), weight a / size a :=
    Finset.sum_nonneg fun a _ => div_nonneg (weight_nonneg a) (size_pos a).le
  obtain ⟨hL, hU⟩ := abs_le.mp (h x hx)
  exact abs_le.mpr ⟨by linarith [hd x], by linarith⟩


/-- Lemma B.5. After increasing the threshold, the excluded ideals do not
occur in the band, so the band ratio and lower-bound constant can be absolute. -/
theorem prime_band_lower_bound : Spec.primeBandLowerBound := by
  classical
  intro moduli S hS
  obtain ⟨C, hC, h⟩ := prime_reciprocal_error
  let δ : ℝ := Real.exp (-(2 * C + 1))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let excluded : Set NonzeroIdeal := Subtype.val ⁻¹' S
  have hexf : excluded.Finite := hS.2.1.preimage Subtype.val_injective.injOn
  let N : ℕ := hexf.toFinset.sup idealNorm
  refine ⟨δ, δ, max 2 (((N : ℝ) + 1) / δ), hδ, hδ1, hδ, le_max_left _ _, ?_⟩
  intro T hT
  have hT2 := (le_max_left (2 : ℝ) _).trans hT
  have hT0 : 0 < T := by linarith
  have hsmall : δ * T ≤ T := mul_le_of_le_one_left hT0.le hδ1.le
  have hlarge : (N : ℝ) + 1 ≤ δ * T := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hT)
  have hδT1 : 1 ≤ δ * T := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  let band := primes T \ primes (δ * T)
  have hband (P : NonzeroIdeal) :
      P ∈ band ↔ P.val.IsPrime ∧ δ * T < q P ∧ q P ≤ T := by
    constructor
    · intro hm
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hq, hp⟩ := mem_primes.mp hm
      exact ⟨hp, lt_of_not_ge (fun he => hn (mem_primes.mpr ⟨he, hp⟩)), hq⟩
    · rintro ⟨hp, hlo, hhi⟩
      exact Finset.mem_sdiff.mpr ⟨mem_primes.mpr ⟨hhi, hp⟩,
        fun he => (not_le_of_gt hlo) (mem_primes.mp he).1⟩
  have hgood (P : NonzeroIdeal) (hP : P ∈ band) : IsGood S P.val := by
    obtain ⟨hp, hlo, _⟩ := (hband P).mp hP
    intro Q hQ hle
    have hQp := (hS.2.2.1 Q hQ).2
    have hPm := (Residue.prime_residue P hp).1
    have heq : P.val = Q := hPm.eq_of_le hQp.ne_top hle
    have hm : P ∈ excluded := by change P.val ∈ S; simpa [heq] using hQ
    have hleN : (idealNorm P : ℝ) ≤ N := by
      exact_mod_cast (Finset.le_sup (f := idealNorm) (hexf.mem_toFinset.mpr hm))
    linarith
  have hband_set : (↑band : Set NonzeroIdeal) = Spec.goodPrimeBand S δ T := by
    ext P
    change P ∈ band ↔ _
    constructor
    · intro hP
      obtain ⟨hp, hlo, hhi⟩ := (hband P).mp hP
      exact ⟨hp, hgood P hP, hlo, hhi⟩
    · rintro ⟨hp, _, hlo, hhi⟩
      exact (hband P).mpr ⟨hp, hlo, hhi⟩
  have hcard : Nat.card (Spec.goodPrimeBand S δ T) = band.card := by
    rw [← hband_set, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdiff :
      (∑ P ∈ band, Real.log (q P) / q P) =
        primeReciprocal T - primeReciprocal (δ * T) := by
    have hsub : primes (δ * T) ⊆ primes T := by
      intro P hP
      obtain ⟨hq, hp⟩ := mem_primes.mp hP
      exact mem_primes.mpr ⟨hq.trans hsmall, hp⟩
    unfold primeReciprocal
    have he := Finset.sum_sdiff hsub (f := fun P => Real.log (q P) / q P)
    change (∑ P ∈ band, Real.log (q P) / q P) + _ = _ at he
    linarith
  have hmass : 1 ≤ ∑ P ∈ band, Real.log (q P) / q P := by
    rw [hdiff]
    have hlo := (abs_le.mp (h T (by linarith))).1
    have hhi := (abs_le.mp (h (δ * T) hδT1)).2
    rw [Real.log_mul hδ.ne' hT0.ne', show Real.log δ = -(2 * C + 1) by exact Real.log_exp _] at hhi
    linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hδT : 0 < δ * T := mul_pos hδ hT0
  have hub :
      (∑ P ∈ band, Real.log (q P) / q P) ≤ (band.card : ℝ) * (Real.log T / (δ * T)) := by
    calc
      _ ≤ ∑ _ ∈ band, Real.log T / (δ * T) := by
        apply Finset.sum_le_sum
        intro P hP
        obtain ⟨_, hlo, hhi⟩ := (hband P).mp hP
        exact (div_le_div_of_nonneg_right (Real.log_le_log (q_pos P) hhi) (q_pos P).le).trans
          (div_le_div_of_nonneg_left hlogT.le hδT hlo.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, ← mul_div_assoc]
  apply (div_le_iff₀ hlogT).mpr
  have H := (le_div_iff₀ hδT).mp (show (1 : ℝ) ≤ (band.card : ℝ) * Real.log T / (δ * T) by
    rw [mul_div_assoc]
    exact hmass.trans hub)
  simpa using H

end
end OrdinaryV89.SexticPrimeIdeals
