import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveMass
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeSieveDensity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrimeRanges
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators
open Finset
open LocalUniformity (primesUpTo mem_primesUpTo)

namespace ComplexShiftLimits.Companion.CubeSieveMass

open CubeSieveDensitySpec

noncomputable section

private def odds (g : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  ∏ p ∈ t, g p / (1 - g p)

private def euler (g : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - g p)⁻¹

private theorem powerset_mass_moment (g v : ℕ → ℝ) (S : Finset ℕ)
    (hg : ∀ p ∈ S, g p < 1) :
    (∑ t ∈ S.powerset, odds g t) = euler g S ∧
    (∑ t ∈ S.powerset, odds g t * ∑ p ∈ t, v p) =
      euler g S * ∑ p ∈ S, g p * v p := by
  induction S using Finset.induction_on with
  | empty => simp [odds, euler]
  | @insert a S ha ih =>
    obtain ⟨hm, hv⟩ := ih fun p hp => hg p (mem_insert_of_mem hp)
    have hna : 1 - g a ≠ 0 := (sub_pos.mpr (hg a (mem_insert_self _ _))).ne'
    have hin (t : Finset ℕ) (ht : t ∈ S.powerset) : a ∉ t :=
      fun hat => ha (mem_powerset.mp ht hat)
    have ho (t : Finset ℕ) (ht : t ∈ S.powerset) :
        odds g (insert a t) = (g a / (1 - g a)) * odds g t :=
      prod_insert (hin t ht)
    constructor
    · rw [sum_powerset_insert ha]
      rw [sum_congr rfl ho, ← mul_sum, hm]
      simp only [euler, prod_insert ha]
      field_simp
      ring
    · rw [sum_powerset_insert ha, hv]
      have hs :
          (∑ t ∈ S.powerset, odds g (insert a t) * ∑ p ∈ insert a t, v p) =
            (g a / (1 - g a)) * (euler g S * v a +
              euler g S * ∑ p ∈ S, g p * v p) := by
        calc
          _ = ∑ t ∈ S.powerset, (g a / (1 - g a)) *
                (odds g t * v a + odds g t * ∑ p ∈ t, v p) := by
                apply sum_congr rfl
                intro t ht
                rw [ho t ht, sum_insert (hin t ht)]
                ring
          _ = _ := by rw [← mul_sum, sum_add_distrib, ← sum_mul, hm, hv]
      rw [hs]
      simp only [euler, prod_insert ha, sum_insert ha]
      field_simp
      ring

private theorem retain_half (g : ℕ → ℝ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1)
    {L : ℝ} (hL : 1 < L)
    (hm : (∑ p ∈ S, g p * Real.log (p : ℝ)) ≤ Real.log L / 2) :
    euler g S / 2 ≤
      ∑ t ∈ S.powerset.filter (fun t => ((∏ p ∈ t, p : ℕ) : ℝ) ≤ L), odds g t := by
  let keep (t : Finset ℕ) : Prop := ((∏ p ∈ t, p : ℕ) : ℝ) ≤ L
  change euler g S / 2 ≤ ∑ t ∈ S.powerset.filter keep, odds g t
  classical
  obtain ⟨hmass, hmoment⟩ := powerset_mass_moment g (fun p => Real.log (p : ℝ)) S
    (fun p hp => (hg p hp).2)
  have hweight (t : Finset ℕ) (ht : t ∈ S.powerset) : 0 ≤ odds g t :=
    prod_nonneg fun p hpt => div_nonneg (hg p (mem_powerset.mp ht hpt)).1
      (sub_pos.mpr (hg p (mem_powerset.mp ht hpt)).2).le
  have he : 0 ≤ euler g S :=
    prod_nonneg fun p hp => inv_nonneg.mpr (sub_pos.mpr (hg p hp).2).le
  have hlog (t : Finset ℕ) (ht : t ∈ S.powerset) (hlt : ¬ keep t) :
      Real.log L ≤ ∑ p ∈ t, Real.log (p : ℝ) := by
    have hlt' : L < ((∏ p ∈ t, p : ℕ) : ℝ) := lt_of_not_ge hlt
    have hh := Real.log_le_log (zero_lt_one.trans hL) hlt'.le
    rw [Nat.cast_prod, Real.log_prod (fun p hpt =>
      Nat.cast_ne_zero.mpr (hp p (mem_powerset.mp ht hpt)).ne_zero)] at hh
    exact hh
  have htail : (∑ t ∈ S.powerset.filter (fun t => ¬ keep t), odds g t) ≤ euler g S / 2 := by
    apply (le_of_mul_le_mul_right ?_ (Real.log_pos hL))
    calc
      _ = ∑ t ∈ S.powerset.filter (fun t => ¬ keep t), odds g t * Real.log L := sum_mul ..
      _ ≤ ∑ t ∈ S.powerset.filter (fun t => ¬ keep t),
          odds g t * ∑ p ∈ t, Real.log (p : ℝ) := by
          exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (hlog t (mem_filter.mp ht).1 (mem_filter.mp ht).2) (hweight t (mem_filter.mp ht).1)
      _ ≤ ∑ t ∈ S.powerset, odds g t * ∑ p ∈ t, Real.log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          exact fun t ht _ => mul_nonneg (hweight t ht) (sum_nonneg fun p _ => Real.log_natCast_nonneg p)
      _ ≤ _ := by
        rw [hmoment]
        calc
          _ ≤ euler g S * (Real.log L / 2) := mul_le_mul_of_nonneg_left hm he
          _ = _ := by ring
  have hsplit := sum_filter_add_sum_filter_not S.powerset keep (odds g)
  rw [hmass] at hsplit
  linarith

private def smallPrimes (s : ℕ) (x : ℝ) : Finset ℕ :=
  primesUpTo x \ primesUpTo (2 * ((2 ^ s : ℕ) : ℝ))

private theorem mem_smallPrimes {s p : ℕ} {x : ℝ} :
    p ∈ smallPrimes s x ↔ p.Prime ∧ 2 * (2 ^ s : ℕ) < p ∧ (p : ℝ) ≤ x := by
  rw [smallPrimes, PrimeRanges.mem_primeInterval]
  norm_cast

private theorem cube_density_bounds {s p : ℕ} (hp : p.Prime)
    (hlarge : 2 * (2 ^ s : ℕ) < p) :
    0 ≤ residueValue s p ∧ residueValue s p ≤ ((2 ^ s : ℕ) : ℝ) / p ∧
      ((2 ^ s : ℕ) : ℝ) / p < 1 / 2 := by
  let d : ℕ := 2 ^ s
  have hd : 0 < (d : ℝ) := by positivity
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlarge' : 2 * (d : ℝ) < p := by exact_mod_cast hlarge
  have hhalf : (d : ℝ) / p < 1 / 2 := (div_lt_iff₀ hp').2 (by linarith)
  have hchoose : ((d.choose 2 : ℕ) : ℝ) ≤ (d : ℝ)^2 := by
    exact_mod_cast Nat.choose_le_pow d 2
  obtain ⟨hlo, hhi⟩ := CubeSieveDensity.prime_bounds s p hp
  have hlo' : (d : ℝ) / p - (d.choose 2 : ℝ) / (p : ℝ)^2 ≤ residueValue s p := by
    simpa only [d, Nat.cast_pow, Nat.cast_ofNat] using hlo
  have hsq : ((d : ℝ) / p)^2 ≤ (d : ℝ) / p := by
    have hh : 0 ≤ (d : ℝ) / p := by positivity
    nlinarith [mul_nonneg hh (show 0 ≤ 1 - (d : ℝ) / p by linarith)]
  rw [div_pow] at hsq
  have hb := div_le_div_of_nonneg_right hchoose (sq_nonneg (p : ℝ))
  exact ⟨by linarith, by simpa only [d, Nat.cast_pow, Nat.cast_ofNat] using hhi, hhalf⟩

private theorem euler_growth (s : ℕ) (hs : 2 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 * ((2 ^ s : ℕ) : ℝ) ≤ x →
      c * (Real.log x) ^ (2 ^ s : ℕ) ≤ euler (residueValue s) (smallPrimes s x) ∧
      euler (residueValue s) (smallPrimes s x) ≤ C * (Real.log x) ^ (2 ^ s : ℕ) := by
  let d : ℕ := 2 ^ s
  let b : ℝ := 2 * (d : ℝ)
  have hb : 3 ≤ b := by
    have hd : (2 : ℕ)^2 ≤ d := Nat.pow_le_pow_right (by decide) hs
    dsimp [b]
    norm_num at hd
    exact (by norm_num : (3 : ℝ) ≤ 2 * 4).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨A, _, hA⟩ := PrimeRanges.reciprocalPrimeInterval
  let B := ∑' n : ℕ, 1 / (n : ℝ)^2
  let K : ℝ := (d : ℝ) * (Real.log (Real.log b) + A / Real.log b) +
    2 * (d : ℝ)^2 * B
  let J : ℝ := (d : ℝ) * (A / Real.log b - Real.log (Real.log b)) +
    2 * (d : ℝ)^2 * B
  refine ⟨Real.exp (-K), Real.exp J, Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro x hx
  change b ≤ x at hx
  have hlogx : 0 < Real.log x := Real.log_pos (hb1.trans_le hx)
  let S := smallPrimes s x
  let g := residueValue s
  have hr := abs_le.mp (hA b x hb hx)
  change -(A / Real.log b) ≤
    (∑ p ∈ S, (p : ℝ)⁻¹) - Real.log (Real.log x / Real.log b) ∧
    (∑ p ∈ S, (p : ℝ)⁻¹) - Real.log (Real.log x / Real.log b) ≤ A / Real.log b at hr
  rw [Real.log_div hlogx.ne' (Real.log_pos hb1).ne'] at hr
  have hsquares : (∑ p ∈ S, 1 / (p : ℝ)^2) ≤ B :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum S
      (fun _ _ => by positivity)
  have hfacts (p : ℕ) (hp : p ∈ S) :
      0 ≤ g p ∧ g p ≤ (d : ℝ) / p ∧ (d : ℝ) / p < 1 / 2 :=
    cube_density_bounds (mem_smallPrimes.mp hp).1 (mem_smallPrimes.mp hp).2.1
  have hfacpos (p : ℕ) (hp : p ∈ S) : 0 < 1 - g p := by
    linarith [(hfacts p hp).2.1, (hfacts p hp).2.2]
  have hprod : 0 < euler g S := prod_pos fun p hp => inv_pos.mpr (hfacpos p hp)
  have hlogprod : Real.log (euler g S) = ∑ p ∈ S, Real.log (1 - g p)⁻¹ :=
    Real.log_prod fun p hp => (inv_pos.mpr (hfacpos p hp)).ne'
  have hpoint (p : ℕ) (hp : p ∈ S) :
      ((d : ℝ) * (p : ℝ)⁻¹ - (2 * (d : ℝ)^2) * (1 / (p : ℝ)^2)
        ≤ Real.log (1 - g p)⁻¹) ∧
      (Real.log (1 - g p)⁻¹ ≤ (d : ℝ) * (p : ℝ)⁻¹ +
        (2 * (d : ℝ)^2) * (1 / (p : ℝ)^2)) := by
    obtain ⟨hg0, hg, hhalf⟩ := hfacts p hp
    obtain ⟨hlo, _⟩ := CubeSieveDensity.prime_bounds s p (mem_smallPrimes.mp hp).1
    have hlo' : (d : ℝ) / p - (d.choose 2 : ℝ) / (p : ℝ)^2 ≤ g p := by
      simpa only [g, d, Nat.cast_pow, Nat.cast_ofNat] using hlo
    have hchoose : ((d.choose 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ)^2 := by
      have hh : ((d.choose 2 : ℕ) : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow d 2
      nlinarith [sq_nonneg (d : ℝ)]
    constructor
    · have hlog := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr (hfacpos p hp))
      rw [inv_inv] at hlog
      have hh := div_le_div_of_nonneg_right hchoose (sq_nonneg (p : ℝ))
      simp only [div_eq_mul_inv, one_mul] at hlo' hh ⊢
      linarith
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hfacpos p hp))
      refine hlog.trans ?_
      let z : ℝ := (d : ℝ) / p
      have hgz : g p ≤ z := hg
      have hz : 0 ≤ z := hg0.trans hgz
      have hh : (1 - g p)⁻¹ - 1 ≤ z + 2 * z^2 := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (hfacpos p hp)]
        have heq : (z + 2 * z^2 + 1) * (1 - z) = 1 + z^2 * (1 - 2*z) := by ring
        calc
          1 ≤ (z + 2 * z^2 + 1) * (1 - z) := by
            rw [heq]
            have hz' : z < 1 / 2 := hhalf
            linarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2*z by linarith)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        _ ≤ z + 2 * z^2 := hh
        _ = _ := by simp only [z, div_eq_mul_inv, one_mul]; ring
  have hlow := sum_le_sum (s := S) fun p hp => (hpoint p hp).1
  have hupp := sum_le_sum (s := S) fun p hp => (hpoint p hp).2
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hlogprod] at hlow
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hlogprod] at hupp
  have hsq := mul_le_mul_of_nonneg_left hsquares (show 0 ≤ 2 * (d : ℝ)^2 by positivity)
  have hl := mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hu := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  change _ ≤ euler g S ∧ euler g S ≤ _
  constructor
  · apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (pow_pos hlogx _)) hprod).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hlogx _).ne', Real.log_exp, Real.log_pow]
    dsimp [K]
    linarith
  · apply (Real.log_le_log_iff hprod (mul_pos (Real.exp_pos _) (pow_pos hlogx _))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hlogx _).ne', Real.log_exp, Real.log_pow]
    dsimp [J]
    linarith

private theorem logarithmic_moment (s : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 3 ≤ x →
      (∑ p ∈ smallPrimes s x, residueValue s p * Real.log (p : ℝ)) ≤
        ((2 ^ s : ℕ) : ℝ) * (Real.log x + A) := by
  obtain ⟨A, hA, h⟩ := PrimeRanges.weightedMertens
  refine ⟨A, hA, fun x hx => ?_⟩
  have hupper := (abs_le.mp (h x hx)).2
  calc
    _ ≤ ∑ p ∈ smallPrimes s x, ((2 ^ s : ℕ) : ℝ) *
        (Real.log (p : ℝ) / p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpp, hlarge, _⟩ := mem_smallPrimes.mp hp
        calc
          _ ≤ (((2 ^ s : ℕ) : ℝ) / p) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (cube_density_bounds hpp hlarge).2.1
              (Real.log_natCast_nonneg p)
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ ≤ ∑ p ∈ primesUpTo x, ((2 ^ s : ℕ) : ℝ) * (Real.log (p : ℝ) / p) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem subset_mass_le_truncated (s P : ℕ) (x : ℝ) :
    (∑ t ∈ (smallPrimes s x).powerset.filter (fun t =>
          ((∏ p ∈ t, p : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / 10 : ℝ)),
      odds (residueValue s) t) ≤ truncatedValue s P := by
  let S := smallPrimes s x
  let L := (P : ℝ) ^ (1 / 10 : ℝ)
  let T := S.powerset.filter (fun t => ((∏ p ∈ t, p : ℕ) : ℝ) ≤ L)
  let f (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
  let w (n : ℕ) : ℝ := odds (residueValue s) n.primeFactors
  have hprime (t : Finset ℕ) (ht : t ∈ T) (p : ℕ) (hp : p ∈ t) :
      p.Prime ∧ 2 * (2 ^ s : ℕ) < p :=
    let h := mem_smallPrimes.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)
    ⟨h.1, h.2.1⟩
  have hfac (t : Finset ℕ) (ht : t ∈ T) : (f t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => (hprime t ht p hp).1
  have hf : Set.InjOn f ↑T := by
    intro t ht u hu he
    rw [← hfac t ht, he, hfac u hu]
  have hsub : T.image f ⊆ moduliValue s P := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    apply (CubeSieveDensity.mem_moduli s P (f t)).2
    refine ⟨?_, Nat.le_floor (mem_filter.mp ht).2, ?_⟩
    · apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hne
        exact Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hprime t ht p hp).1 (hprime t ht q hq).1).mpr hne)
      · exact fun p hp => (hprime t ht p hp).1.squarefree
    · rw [hfac t ht]
      exact fun p hp => (hprime t ht p hp).2
  change (∑ t ∈ T, odds (residueValue s) t) ≤ ∑ n ∈ moduliValue s P, w n
  calc
    _ = ∑ n ∈ T.image f, w n := by
      rw [sum_image hf]
      exact sum_congr rfl fun t ht => by simp only [w, hfac t ht]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      refine prod_nonneg fun p hp => ?_
      have hlarge := (CubeSieveDensity.mem_moduli s P n).mp hn |>.2.2 p hp
      obtain ⟨h0, h1, h2⟩ := cube_density_bounds (Nat.prime_of_mem_primeFactors hp) hlarge
      exact div_nonneg h0 (by linarith)

open Filter in
theorem truncated_mass : CubeSieveMassSpec.truncatedMassStatement := by
  intro s hs
  let d : ℕ := 2 ^ s
  let a : ℝ := 1 / (4 * (d : ℝ))
  have hd : 0 < (d : ℝ) := by positivity
  have ha : 0 < a := by positivity
  have hac : (d : ℝ) * a = 1 / 4 := by dsimp [a]; field_simp
  have hb : 3 ≤ 2 * (d : ℝ) := by
    have hh : (2 : ℕ)^2 ≤ d := Nat.pow_le_pow_right (by decide) hs
    have h' : (4 : ℝ) ≤ d := by exact_mod_cast hh
    linarith
  obtain ⟨c, C, hc, _, heuler⟩ := euler_growth s hs
  obtain ⟨A, hA, hmoment⟩ := logarithmic_moment s
  refine ⟨c * a^d / 2, by positivity, ?_⟩
  let L (P : ℕ) : ℝ := (P : ℝ) ^ (1 / 10 : ℝ)
  have hL : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun P => L P ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hL
  have hlog : Tendsto (fun P => Real.log (L P)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  apply eventually_atTop.mp
  filter_upwards [hL.eventually (eventually_gt_atTop 1),
    hx.eventually (eventually_ge_atTop (2 * (d : ℝ))),
    hlog.eventually (eventually_ge_atTop (4 * (d : ℝ) * A))] with P hLP hXP hAP
  let x := L P ^ a
  have hlogx : Real.log x = a * Real.log (L P) :=
    Real.log_rpow (zero_lt_one.trans hLP) _
  have hfirst :
      (∑ p ∈ smallPrimes s x, residueValue s p * Real.log (p : ℝ)) ≤
        Real.log (L P) / 2 := by
    refine (hmoment x (hb.trans hXP)).trans ?_
    change (d : ℝ) * (Real.log x + A) ≤ _
    rw [hlogx, mul_add, ← mul_assoc, hac]
    linarith
  have hretain := retain_half (residueValue s) (smallPrimes s x)
    (fun p hp => (mem_smallPrimes.mp hp).1)
    (fun p hp => by
      obtain ⟨hp', hl, _⟩ := mem_smallPrimes.mp hp
      obtain ⟨h0, h1, h2⟩ := cube_density_bounds hp' hl
      exact ⟨h0, by linarith⟩) hLP hfirst
  have hmain := (heuler x hXP).1
  change c * (Real.log x)^d ≤ _ at hmain
  rw [hlogx, mul_pow] at hmain
  calc
    _ = (c * (a^d * (Real.log (L P))^d)) / 2 := by ring
    _ ≤ euler (residueValue s) (smallPrimes s x) / 2 :=
      div_le_div_of_nonneg_right hmain (by norm_num)
    _ ≤ _ := hretain.trans (subset_mass_le_truncated s P x)

end

end ComplexShiftLimits.Companion.CubeSieveMass
