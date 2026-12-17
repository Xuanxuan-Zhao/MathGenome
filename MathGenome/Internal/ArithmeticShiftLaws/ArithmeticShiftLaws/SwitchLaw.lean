import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchLaw
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.SwitchLaw

open SwitchLawSpec
open Classical
noncomputable section

abbrev HasLargePrime := SwitchLawSpec.HasLargePrime
abbrev IsPrimeSplit := @SwitchLawSpec.IsPrimeSplit
abbrev switchInteger := @SwitchLawSpec.switchInteger
abbrev switchMass := @SwitchLawSpec.switchMass
abbrev switchBinMass := @SwitchLawSpec.switchBinMass
abbrev switchDoubleMass := @SwitchLawSpec.switchDoubleMass

open private tsum_coordinate_product binMass_mul_conditional from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment

private theorem colour_prime {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) (i : Fin k) : IsPrimeSet (Q i) :=
  fun p hp => hs.1 p ((hs.2.1 p).2 ⟨i, hp⟩)

private theorem split_prod {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) (n : ℕ) :
    (∏ i, primePart (Q i) n) = primePart P n := by
  have he : Finset.univ.biUnion Q = P := by
    ext p
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using (hs.2.1 p).symm
  simp only [primePart, CoreSpec.primePart]
  rw [← he, Finset.prod_biUnion]
  exact fun i _ j _ hij => hs.2.2 hij

private def canonicalSample {k : ℕ} (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (n : ℕ) (b : Fin k → ℤ) : SwitchSample k :=
  (primeFreePart P n, b, fun i => primePart (Q i) n)

private theorem canonical_integer {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) {n : ℕ} (hn : 0 < n) (b : Fin k → ℤ) :
    switchInteger (canonicalSample P Q n b) = n := by
  change primeFreePart P n * (∏ i, primePart (Q i) n) = n
  rw [split_prod hs, mul_comm]
  exact (primeParts_spec P n hs.1 hn).2.2.2.2.2

private theorem sample_unique {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) {r : ℕ} {b : Fin k → ℤ} {m : Fin k → ℕ}
    (hr : 0 < r) (ha : Avoids r P) (hm : ∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)) :
    (r, b, m) = canonicalSample P Q (switchInteger (r, b, m)) b := by
  let n := r * ∏ i, m i
  have hn : 0 < n := mul_pos hr (Finset.prod_pos fun i _ => (hm i).1)
  have hp : SupportedOnPrimes (∏ i, m i) P := by
    intro p hprime hd
    obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff m).mp hd
    exact (hs.2.1 p).2 ⟨i, (hm i).2 p hprime hi⟩
  have hrf := (primeParts_unique P n _ r hs.1 hn (mul_comm _ _) hp ha).2
  have hmf (i : Fin k) : m i = primePart (Q i) n := by
    let rest := r * ∏ j ∈ Finset.univ.erase i, m j
    have hmul : m i * rest = n := by
      dsimp [rest, n]
      rw [mul_left_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply (primeParts_unique (Q i) n (m i) rest (colour_prime hs i) hn hmul (hm i).2 ?_).1
    intro p hp hd
    have hprime := colour_prime hs i p hp
    rcases hprime.dvd_mul.mp hd with hd | hd
    · exact ha p ((hs.2.1 p).2 ⟨i, hp⟩) hd
    · obtain ⟨j, hj, hdj⟩ := (hprime.prime.dvd_finsetProd_iff m).mp hd
      exact Finset.disjoint_left.mp (hs.2.2 (Finset.ne_of_mem_erase hj).symm)
        hp ((hm j).2 p hprime hdj)
  exact Prod.ext hrf (Prod.ext rfl (funext hmf))

private theorem tsum_bin_vectors {k : ℕ} (f : Fin k → ℤ → ℝ≥0∞) :
    (∑' b : Fin k → ℤ, ∏ i, f i (b i)) = ∏ i, ∑' z, f i z := by
  let e := Equiv.intEquivNat.symm
  let ep := Equiv.arrowCongr (Equiv.refl (Fin k)) e
  rw [← ep.tsum_eq]
  change (∑' b : Fin k → ℕ, ∏ i, f i (e (b i))) = _
  rw [tsum_coordinate_product (fun i z => f i (e z))]
  exact Finset.prod_congr rfl fun i _ => e.tsum_eq (f i)

private theorem conditional_vectors_tsum {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) {w : ℝ → ℝ} (hw : IsBinWindow w) (b : Fin k → ℤ) :
    (∑' m : Fin k → ℕ, ∏ i, binConditional (Q i) w (b i) (m i)) = 1 := by
  rw [tsum_coordinate_product]
  simp_rw [(binLaw (Q _) w (colour_prime hs _) hw).2.1, Finset.prod_const_one]

private theorem switchMass_factor {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) {w : ℝ → ℝ} (hw : IsBinWindow w) (N : ℕ) (β : ℝ)
    (r : ℕ) (b : Fin k → ℤ) :
    ∃ a : ℝ≥0∞, ∀ m : Fin k → ℕ, switchMass N β P Q w (r, b, m) =
      a * ∏ i, binConditional (Q i) w (b i) (m i) := by
  by_cases hr : 0 < r ∧ Avoids r P ∧ HasLargePrime ((N : ℝ) ^ β) r ∧
      (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) ≤ Real.exp k * N
  · let c (i : Fin k) : ℝ≥0∞ := ∏ p ∈ Q i, (1 - (p : ℝ≥0∞)⁻¹)
    have hc (i) : c i ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hp' : (1 : ℝ≥0∞) < p := by exact_mod_cast (colour_prime hs i p hp).one_lt
      exact ne_of_gt (tsub_pos_of_lt (by simpa using ENNReal.inv_lt_inv.mpr hp'))
    have hct (i) : c i ≠ ∞ := by
      apply ENNReal.prod_ne_top
      exact fun _ _ => ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
    let d (i : Fin k) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (b i)) * (c i)⁻¹
    refine ⟨∏ i, d i * binMass (Q i) w (b i), fun m => ?_⟩
    have hcoord (i) :
        d i * (colourMass (Q i) (m i) * binWeight w (m i) (b i)) =
          if 0 < m i ∧ SupportedOnPrimes (m i) (Q i) then
            (ENNReal.ofReal (Real.exp (b i)) / (m i : ℝ≥0∞)) * binWeight w (m i) (b i)
          else 0 := by
      by_cases hi : 0 < m i ∧ SupportedOnPrimes (m i) (Q i)
      · simp only [colourMass, BinExperimentSpec.colourMass, ite_eq_left hi]
        change d i * (c i / _ * _) = _
        simp only [d, div_eq_mul_inv]
        calc
          _ = (ENNReal.ofReal (Real.exp (b i)) * ((c i)⁻¹ * c i)) *
              ((m i : ℝ≥0∞)⁻¹ * binWeight w (m i) (b i)) := by ac_rfl
          _ = _ := by rw [ENNReal.inv_mul_cancel (hc i) (hct i), mul_one, mul_assoc]
      · simp [colourMass, BinExperimentSpec.colourMass, hi]
    rw [← Finset.prod_mul_distrib]
    simp_rw [mul_assoc, binMass_mul_conditional (Q _) (colour_prime hs _) hw, hcoord]
    by_cases hm : ∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)
    · simp [switchMass, SwitchLawSpec.switchMass, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hm]
    · obtain ⟨i, hi⟩ := not_forall.mp hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      simp [switchMass, SwitchLawSpec.switchMass, hm]
  · exact ⟨0, fun m => by
      simp only [switchMass, SwitchLawSpec.switchMass, zero_mul]
      exact ite_eq_right (fun h => hr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩

theorem switchConditionals : switchConditionalsStatement := by
  intro k N β P Q w hs hw r b m m'
  obtain ⟨a, ha⟩ := switchMass_factor hs hw N β r b
  have hb : SwitchLawSpec.switchBinMass N β P Q w r b = a := by
    change (∑' m, switchMass N β P Q w (r, b, m)) = a
    simp_rw [ha, ENNReal.tsum_mul_left, conditional_vectors_tsum hs hw b, mul_one]
  refine ⟨(ha m).trans ?_, ?_⟩
  · rw [hb]
  · change switchMass N β P Q w (r, b, m) * _ = _
    rw [ha, hb, mul_assoc]

private theorem eligible_of_mass_ne_zero {k N : ℕ} {β : ℝ} {P : Finset ℕ}
    {Q : Fin k → Finset ℕ} {w : ℝ → ℝ} {r : ℕ} {b : Fin k → ℤ} {m : Fin k → ℕ}
    (h : switchMass N β P Q w (r, b, m) ≠ 0) :
    0 < r ∧ Avoids r P ∧ HasLargePrime ((N : ℝ) ^ β) r ∧
      (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) ≤ Real.exp k * N ∧
      (∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)) := by
  by_contra he
  exact h (by simp [switchMass, SwitchLawSpec.switchMass, he])

private theorem tsum_switch_by_integer {k N : ℕ} {β : ℝ} {P : Finset ℕ}
    {Q : Fin k → Finset ℕ} {w : ℝ → ℝ} (hs : IsPrimeSplit P Q) (A : ℕ → Prop) [DecidablePred A] :
    (∑' x, if A (switchInteger x) then switchMass N β P Q w x else 0) =
      ∑' (n : ℕ) (b : Fin k → ℤ), if 0 < n ∧ A n then
        switchMass N β P Q w (canonicalSample P Q n b) else 0 := by
  let g (x : SwitchSample k) := (switchInteger x, x.2.1)
  let f (x : SwitchSample k) := if A (switchInteger x) then switchMass N β P Q w x else 0
  change (∑' x, f x) = _
  rw [← ENNReal.tsum_fiberwise f g, ENNReal.tsum_prod']
  refine tsum_congr fun n => tsum_congr fun b => ?_
  have hcanonical (x : g ⁻¹' {(n, b)}) (hx : f x ≠ 0) :
      (x : SwitchSample k) = canonicalSample P Q n b ∧ 0 < n ∧ A n := by
    obtain ⟨⟨r, c, m⟩, hxg⟩ := x
    change (switchInteger (r, c, m), c) = (n, b) at hxg
    obtain ⟨hn, rfl⟩ := Prod.mk.inj hxg
    have ha : A n := by by_contra hh; exact hx (by simp [f, hn, hh])
    have hmass : switchMass N β P Q w (r, c, m) ≠ 0 := by
      simpa [f, hn, ha] using hx
    obtain ⟨hr, hav, _, _, hm⟩ := eligible_of_mass_ne_zero hmass
    exact ⟨hn ▸ sample_unique hs hr hav hm,
      hn ▸ mul_pos hr (Finset.prod_pos fun i _ => (hm i).1), ha⟩
  by_cases hn : 0 < n ∧ A n
  · let x₀ : g ⁻¹' {(n, b)} :=
      ⟨canonicalSample P Q n b, Prod.ext (canonical_integer hs hn.1 b) rfl⟩
    rw [ite_eq_left hn, tsum_eq_single x₀]
    · simp [f, x₀, canonical_integer hs hn.1, hn.2]
    · intro x hx
      by_contra hf
      exact hx (Subtype.ext (hcanonical x hf).1)
  · rw [ite_eq_right hn, ENNReal.tsum_eq_zero]
    exact fun x => by by_contra hf; exact hn (hcanonical x hf).2

private theorem ratio_bounds {k : ℕ} {w : ℝ → ℝ} (hw : IsBinWindow w)
    (m : Fin k → ℕ) (b : Fin k → ℤ) (hm : ∀ i, 0 < m i)
    (hb : (∏ i, binWeight w (m i) (b i)) ≠ 0) :
    let ratio := Real.exp (∑ i, (b i : ℝ)) / ∏ i, (m i : ℝ)
    Real.exp (-(k : ℝ)) ≤ ratio ∧ ratio ≤ Real.exp k := by
  have hlog (i) : Real.exp (Real.log (m i : ℝ)) = (m i : ℝ) :=
    Real.exp_log (by exact_mod_cast hm i)
  have he : Real.exp (∑ i, ((b i : ℝ) - Real.log (m i : ℝ))) =
      Real.exp (∑ i, (b i : ℝ)) / ∏ i, (m i : ℝ) := by
    rw [Finset.sum_sub_distrib, Real.exp_sub]
    simp only [Real.exp_sum, hlog]
  have hi (i) : -1 ≤ (b i : ℝ) - Real.log (m i : ℝ) ∧
      (b i : ℝ) - Real.log (m i : ℝ) ≤ 1 := by
    have hz := Finset.prod_ne_zero_iff.mp hb i (Finset.mem_univ i)
    have hs : Real.log (m i : ℝ) - (b i : ℝ) ∈ Function.support w := by
      intro h
      exact hz (by simp [binWeight, BinExperimentSpec.binWeight, h])
    have ht := hw.2.2.1 hs
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only
  rw [← he]
  constructor
  · apply Real.exp_le_exp.mpr
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hi i).1)
  · apply Real.exp_le_exp.mpr
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hi i).2)

private theorem weight_product {k : ℕ} (w : ℝ → ℝ) (m : Fin k → ℕ) (b : Fin k → ℤ)
    (hm : ∀ i, 0 < m i) :
    (∏ i, (ENNReal.ofReal (Real.exp (b i)) / (m i : ℝ≥0∞)) * binWeight w (m i) (b i)) =
      ENNReal.ofReal (Real.exp (∑ i, (b i : ℝ)) / ∏ i, (m i : ℝ)) *
        ∏ i, binWeight w (m i) (b i) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  trans ∏ i, ENNReal.ofReal (Real.exp (b i) / (m i : ℝ))
  · apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_div_of_pos (show 0 < (m i : ℝ) by exact_mod_cast hm i),
      ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
    Finset.prod_div_distrib, Real.exp_sum]

private theorem ratio_mul_integer {k : ℕ} (r : ℕ) (m : Fin k → ℕ) (b : Fin k → ℤ)
    (hm : ∀ i, 0 < m i) :
    (Real.exp (∑ i, (b i : ℝ)) / ∏ i, (m i : ℝ)) * (switchInteger (r, b, m) : ℝ) =
      (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) := by
  change _ * ((r * ∏ i, m i : ℕ) : ℝ) = _
  push_cast
  have hp : 0 < ∏ i, (m i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast hm i
  field_simp [hp.ne']

private theorem mass_upper_at {k N : ℕ} {β : ℝ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    {w : ℝ → ℝ} (hw : IsBinWindow w) (r : ℕ) (b : Fin k → ℤ) (m : Fin k → ℕ) :
    switchMass N β P Q w (r, b, m) ≤
      if switchInteger (r, b, m) ∈ Finset.Icc 1 ⌊Real.exp (2 * k) * N⌋₊ then
        ENNReal.ofReal (Real.exp k) * ∏ i, binWeight w (m i) (b i) else 0 := by
  by_cases h : switchMass N β P Q w (r, b, m) = 0
  · rw [h]; exact zero_le
  obtain ⟨hr, hav, hp, hcut, hm⟩ := eligible_of_mass_ne_zero h
  have he : switchMass N β P Q w (r, b, m) =
      ∏ i, (ENNReal.ofReal (Real.exp (b i)) / (m i : ℝ≥0∞)) * binWeight w (m i) (b i) := by
    simp [switchMass, SwitchLawSpec.switchMass, hr, hav, hp, hcut, hm]
  rw [he, weight_product w m b (fun i => (hm i).1)] at h ⊢
  have hrange := ratio_bounds hw m b (fun i => (hm i).1) (right_ne_zero_of_mul h)
  have hsize : (switchInteger (r, b, m) : ℝ) ≤ Real.exp (2 * k) * N := by
    have hmul := mul_le_mul_of_nonneg_right hrange.1
      (Nat.cast_nonneg (switchInteger (r, b, m)) : 0 ≤ (_ : ℝ))
    rw [ratio_mul_integer r m b (fun i => (hm i).1)] at hmul
    have hl := hmul.trans hcut
    have ht : (switchInteger (r, b, m) : ℝ) ≤
        (Real.exp k * N) / Real.exp (-(k : ℝ)) :=
      (le_div_iff₀ (Real.exp_pos _)).2 (by rwa [mul_comm])
    convert ht using 1
    rw [mul_comm (Real.exp (k : ℝ)), mul_div_assoc, ← Real.exp_sub, mul_comm]
    congr 2
    ring
  have hn : 0 < switchInteger (r, b, m) := mul_pos hr (Finset.prod_pos fun i _ => (hm i).1)
  rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hn, (Nat.le_floor_iff (by positivity)).2 hsize⟩)]
  gcongr
  exact hrange.2

theorem switchMass_upper : switchMass_upperStatement := by
  intro k N β P Q w hs hw
  have h := tsum_switch_by_integer (N := N) (β := β) (w := w) hs (fun _ => True)
  simp only [ite_true, and_true] at h
  rw [h]
  let I := Finset.Icc 1 ⌊Real.exp (2 * k) * N⌋₊
  calc
    _ ≤ ∑' n : ℕ, ∑' b : Fin k → ℤ, if n ∈ I then
        ENNReal.ofReal (Real.exp k) * ∏ i, binWeight w (primePart (Q i) n) (b i) else 0 := by
      refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun b => ?_
      by_cases hn : 0 < n
      · rw [ite_eq_left hn]
        have hh := mass_upper_at (N := N) (β := β) (P := P) (Q := Q) hw
          (primeFreePart P n) b (fun i => primePart (Q i) n)
        have hni := canonical_integer hs hn b
        change switchInteger (primeFreePart P n, b, fun i => primePart (Q i) n) = n at hni
        rw [hni] at hh
        exact hh
      · simp [hn]
    _ = ∑' n : ℕ, if n ∈ I then ENNReal.ofReal (Real.exp k) else 0 := by
      refine tsum_congr fun n => ?_
      split_ifs with hn
      · rw [ENNReal.tsum_mul_left, tsum_bin_vectors]
        simp [binWeight_tsum hw]
      · simp
    _ = ENNReal.ofReal (Real.exp k * (I.card : ℝ)) := by
      trans ∑' n : ℕ, (I : Set ℕ).indicator (fun _ => ENNReal.ofReal (Real.exp k)) n
      · exact tsum_congr fun n => by simp [Set.indicator_apply]
      rw [← sum_eq_tsum_indicator]
      simp [nsmul_eq_mul, ← ENNReal.ofReal_natCast, mul_comm]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc : (I.card : ℝ) ≤ Real.exp (2 * k) * N := by
        have hi : I.card = ⌊Real.exp (2 * k) * N⌋₊ := by simp [I, Nat.card_Icc]
        rw [hi]
        exact Nat.floor_le (by positivity)
      refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem mass_lower_at {k N : ℕ} {α β : ℝ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    {w : ℝ → ℝ} (hαβ : α < β) (hP : ∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α)
    (hs : IsPrimeSplit P Q) (hw : IsBinWindow w) {n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hp : HasLargePrime ((N : ℝ) ^ β) n) (b : Fin k → ℤ) :
    ENNReal.ofReal (Real.exp (-(k : ℝ))) * ∏ i, binWeight w (primePart (Q i) n) (b i) ≤
      switchMass N β P Q w (canonicalSample P Q n b) := by
  let m (i : Fin k) := primePart (Q i) n
  let r := primeFreePart P n
  change ENNReal.ofReal (Real.exp (-(k : ℝ))) * (∏ i, binWeight w (m i) (b i)) ≤
    switchMass N β P Q w (r, b, m)
  by_cases hz : (∏ i, binWeight w (m i) (b i)) = 0
  · rw [hz, mul_zero]; exact zero_le
  obtain ⟨hn₀, hnN⟩ := Finset.mem_Icc.mp hn
  obtain ⟨_, hr, hsup, ha, _, hfac⟩ := primeParts_spec P n hs.1 hn₀
  have hrp : HasLargePrime ((N : ℝ) ^ β) r := by
    obtain ⟨p, hpr, hd, hlt⟩ := hp
    rw [← hfac] at hd
    refine ⟨p, hpr, ?_, hlt⟩
    apply (hpr.dvd_mul.mp hd).resolve_left
    intro hdp
    have hpp := hP p (hsup p hpr hdp)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (hn₀.trans hnN)
    exact (not_le_of_gt hlt) (hpp.trans (Real.rpow_le_rpow_of_exponent_le hN hαβ.le))
  have hm (i) : 0 < m i ∧ SupportedOnPrimes (m i) (Q i) := by
    have h := primeParts_spec (Q i) n (colour_prime hs i) hn₀
    exact ⟨h.1, h.2.2.1⟩
  have hratio := ratio_bounds hw m b (fun i => (hm i).1) hz
  have hcut : (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) ≤ Real.exp k * N := by
    have hni : switchInteger (r, b, m) = n := canonical_integer hs hn₀ b
    rw [← ratio_mul_integer r m b (fun i => (hm i).1), hni]
    exact mul_le_mul hratio.2 (by exact_mod_cast hnN) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have he : switchMass N β P Q w (r, b, m) =
      ∏ i, (ENNReal.ofReal (Real.exp (b i)) / (m i : ℝ≥0∞)) * binWeight w (m i) (b i) := by
    have helig : 0 < r ∧ CoreSpec.Avoids r P ∧ HasLargePrime ((N : ℝ) ^ β) r ∧
        (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) ≤ Real.exp k * N ∧
        (∀ i, 0 < m i ∧ CoreSpec.SupportedOnPrimes (m i) (Q i)) := ⟨hr, ha, hrp, hcut, hm⟩
    exact ite_eq_left helig
  rw [he, weight_product w m b (fun i => (hm i).1)]
  gcongr
  exact hratio.1

theorem switchMass_lower : switchMass_lowerStatement := by
  intro k N α β ε P Q w hε hαβ hP hs hw hbad E hE hcard
  change _ ≤ ∑' x, if switchInteger x ∈ E then switchMass N β P Q w x else 0
  rw [tsum_switch_by_integer (N := N) (β := β) (w := w) hs (fun n => n ∈ E)]
  let G := E.filter (HasLargePrime ((N : ℝ) ^ β))
  let Bad := (Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n
  have hG : ε * N / 2 ≤ (G.card : ℝ) := by
    have hpart : G.card + (E.filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card = E.card :=
      Finset.card_filter_add_card_filter_not _
    have hsub : (E.filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n) ⊆ Bad := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨hE (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
    have hc : ((E.filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ) ≤ Bad.card :=
      by exact_mod_cast Finset.card_le_card hsub
    have heq : (G.card : ℝ) + ((E.filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ) =
        E.card := by exact_mod_cast hpart
    change (Bad.card : ℝ) ≤ ε * N / 2 at hbad
    linarith
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ)) * (G.card : ℝ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)
    _ = ∑' n : ℕ, (G : Set ℕ).indicator (fun _ => ENNReal.ofReal (Real.exp (-(k : ℝ)))) n := by
      rw [← sum_eq_tsum_indicator]
      simp [nsmul_eq_mul, ← ENNReal.ofReal_natCast, mul_comm]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      by_cases hn : n ∈ G
      · obtain ⟨hne, hnp⟩ := Finset.mem_filter.mp hn
        have hni := hE hne
        have hn₀ := (Finset.mem_Icc.mp hni).1
        rw [Set.indicator_of_mem (show n ∈ (G : Set ℕ) from hn)]
        have ht : (∑' b : Fin k → ℤ, ENNReal.ofReal (Real.exp (-(k : ℝ))) *
            ∏ i, binWeight w (primePart (Q i) n) (b i)) = ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
          rw [ENNReal.tsum_mul_left, tsum_bin_vectors]
          simp [binWeight_tsum hw]
        rw [← ht]
        apply ENNReal.tsum_le_tsum
        intro b
        rw [ite_eq_left ⟨hn₀, hne⟩]
        exact mass_lower_at hαβ hP hs hw hni hnp b
      · rw [Set.indicator_of_notMem (show n ∉ (G : Set ℕ) from hn)]
        exact zero_le

theorem switchLaws : switchLawsStatement := by
  intro k N β P Q w hs hw T hT
  let f (x : SwitchSample k) := switchMass N β P Q w x / T
  let d (y : SwitchSample k × (Fin k → ℕ)) := switchDoubleMass N β P Q w y.1 y.2 / T
  have hfinite : T ≠ ∞ := ne_of_lt
    ((switchMass_upper N β P Q w hs hw).trans_lt ENNReal.ofReal_lt_top)
  have hf : (∑' x, f x) = 1 := by
    simp only [f, div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel hT.ne' hfinite
  have hd (x) : (∑' m', d (x, m')) = f x := by
    change (∑' m', switchDoubleMass N β P Q w x m' / T) = _
    simp only [switchDoubleMass, SwitchLawSpec.switchDoubleMass, div_eq_mul_inv,
      ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, conditional_vectors_tsum hs hw, mul_one, f]
  have hd' : (∑' y, d y) = 1 := by rw [ENNReal.tsum_prod']; simp_rw [hd, hf]
  exact ⟨⟨f, ENNReal.summable.hasSum_iff.mpr hf⟩, ⟨d, ENNReal.summable.hasSum_iff.mpr hd'⟩,
    fun _ => rfl, fun _ _ => rfl, hd⟩

theorem switchEvent : switchEventStatement := by
  intro k N α β ε P Q w hN hε hαβ hP hs hw hbad E hE hcard T
  let S := ∑' x, if switchInteger x ∈ E then switchMass N β P Q w x else 0
  change 0 < T ∧ ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2) ≤ S / T
  have hl : ENNReal.ofReal (Real.exp (-(k : ℝ)) * (ε * N / 2)) ≤ S :=
    switchMass_lower N α β ε P Q w hε hαβ hP hs hw hbad E hE hcard
  have hu : T ≤ ENNReal.ofReal (Real.exp (3 * k) * N) := switchMass_upper N β P Q w hs hw
  have hst : S ≤ T := ENNReal.tsum_le_tsum fun x => by split_ifs <;> simp
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : 0 < T :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.exp (-(k : ℝ)) * (ε * N / 2))).trans_le
      (hl.trans hst)
  refine ⟨ht, (ENNReal.le_div_iff_mul_le (.inl ht.ne') (.inl
    (ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)))).2 ?_⟩
  refine (by gcongr : ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2) * T ≤
    ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2) *
      ENNReal.ofReal (Real.exp (3 * k) * N)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  convert hl using 2
  calc
    _ = (Real.exp (-4 * (k : ℝ)) * Real.exp (3 * k)) * (ε * N / 2) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

open LocalUniformity (primesUpTo mem_primesUpTo)

private theorem log_eq_sum_of_smooth {x : ℝ} {n : ℕ} (hn : 0 < n) (hs : ¬ HasLargePrime x n) :
    Real.log (n : ℝ) = ∑ p ∈ primesUpTo x, (n.factorization p : ℝ) * Real.log p := by
  have hsub : n.primeFactors ⊆ primesUpTo x := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (mem_primesUpTo x p).2 ⟨hpp, le_of_not_gt (fun h => hs ⟨p, hpp, hpd, h⟩)⟩
  calc
    Real.log (n : ℝ) = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) := by
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne')
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      simp only [Real.log_pow]
    _ = _ := Finset.sum_subset hsub fun p _ hp => by
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

private theorem sum_log_smooth_le {C x : ℝ} (N : ℕ)
    (hC : (∑ p ∈ primesUpTo x, Real.log (p : ℝ) / p) ≤ Real.log x + C)
    (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hs : ∀ n ∈ S, ¬ HasLargePrime x (n + 1)) :
    (∑ n ∈ S, Real.log ((n + 1 : ℕ) : ℝ)) ≤ 2 * N * (Real.log x + C) := by
  have hlog (p : ℕ) (hp : p ∈ primesUpTo x) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast ((mem_primesUpTo x p).1 hp).1.one_lt.le)
  have hsum (p : ℕ) : (∑ n ∈ Finset.range N, (n + 1).factorization p) =
      N.factorial.factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply]
    exact fun _ _ => Nat.succ_ne_zero _
  have hfac (p : ℕ) (hp : p ∈ primesUpTo x) :
      (N.factorial.factorization p : ℝ) ≤ 2 * N / p := by
    have hpr := ((mem_primesUpTo x p).1 hp).1
    have hnat := Nat.factorization_factorial_le_div_pred hpr N
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_nat := hpr.two_le
    have hp1 : 0 < (p - 1 : ℕ) := by omega
    have hf : (N.factorial.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Nat.le_div_iff_mul_le hp1).mp hnat
    have hp2 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hp_nat
      linarith
    apply (le_div_iff₀ hp0).2
    have hmul := mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg (N.factorial.factorization p) :
      0 ≤ (_ : ℝ))
    linarith
  calc
    (∑ n ∈ S, Real.log ((n + 1 : ℕ) : ℝ)) =
        ∑ n ∈ S, ∑ p ∈ primesUpTo x, ((n + 1).factorization p : ℝ) * Real.log p :=
      Finset.sum_congr rfl fun n hn => log_eq_sum_of_smooth (Nat.succ_pos _) (hs n hn)
    _ ≤ ∑ n ∈ Finset.range N, ∑ p ∈ primesUpTo x, ((n + 1).factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun n _ _ =>
        Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (hlog p hp)
    _ = ∑ p ∈ primesUpTo x, (N.factorial.factorization p : ℝ) * Real.log p := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
    _ ≤ ∑ p ∈ primesUpTo x, (2 * N / (p : ℝ)) * Real.log p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hfac p hp) (hlog p hp)
    _ ≤ 2 * N * (Real.log x + C) := by
      trans 2 * (N : ℝ) * ∑ p ∈ primesUpTo x, Real.log (p : ℝ) / p
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p _
        ring_nf
        exact le_rfl
      · exact mul_le_mul_of_nonneg_left hC (by positivity)

open Filter in
theorem fewSmooth : fewSmoothStatement := by
  intro ε hε hε'
  obtain ⟨C, hC, hM⟩ := PrimeEstimates.weightedMertens
  let β := ε / 32
  refine ⟨β / 2, β, by dsimp [β]; positivity, by dsimp [β]; linarith,
    by dsimp [β]; linarith, ?_⟩
  have hβ : 0 < β := by dsimp [β]; positivity
  have htN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, 1 < N ∧ 3 ≤ (N : ℝ) ^ β ∧
      4 / ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧ 32 * C / ε ≤ Real.log (N : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ),
      ((tendsto_rpow_atTop hβ).comp htN).eventually_ge_atTop 3,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htN).eventually_ge_atTop (4 / ε),
      (Real.tendsto_log_atTop.comp htN).eventually_ge_atTop (32 * C / ε)] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, hx, hy, hlogN⟩ := hN₀ N hN
  let x := (N : ℝ) ^ β
  let y := (N : ℝ) ^ (1 / 2 : ℝ)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast h1
  have hNpos : 0 < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNreal
  have hyy : y * y = N := by
    dsimp [y]
    rw [← Real.rpow_add hNpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hsmall : y ≤ ε * N / 4 := by
    have hb : 4 ≤ y * ε := (div_le_iff₀ hε).1 hy
    have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ y by positivity)
    rw [show y * ε * y = ε * (y * y) by ring, hyy] at hmul
    linarith
  let B := (Finset.Icc 1 N).filter fun n => ¬ HasLargePrime x n
  let L := B.filter (fun n : ℕ => (n : ℝ) < y)
  let H := B.filter (fun n : ℕ => y ≤ (n : ℝ))
  change (B.card : ℝ) ≤ ε * N / 2
  have hl : (L.card : ℝ) ≤ y := by
    have hsub : L ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro n hn
      obtain ⟨hnB, hny⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hnB).1).1,
        Nat.le_floor hny.le⟩
    have hc : (L.card : ℝ) ≤ (⌊y⌋₊ : ℕ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans_eq (by simp))
    exact hc.trans (Nat.floor_le (by positivity))
  have hh : (H.card : ℝ) ≤ ε * N / 4 := by
    let S := (Finset.range N).filter fun n => n + 1 ∈ H
    have hhS : H = S.map ⟨fun n : ℕ => n + 1, fun _ _ h => Nat.add_right_cancel h⟩ := by
      ext n
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hn
        have hni := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have he : n - 1 + 1 = n := by omega
        exact ⟨n - 1, ⟨by omega, by rwa [he]⟩, he⟩
      · rintro ⟨j, ⟨_, hj⟩, rfl⟩
        exact hj
    have hs : ∀ n ∈ S, ¬ HasLargePrime x (n + 1) := by
      intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).2).1).2
    have hsum : (∑ n ∈ H, Real.log (n : ℝ)) ≤ 2 * N * (Real.log x + C) := by
      rw [hhS, Finset.sum_map]
      exact sum_log_smooth_le N (by linarith [(abs_le.mp (hM x hx)).2])
        S (Finset.filter_subset _ _) hs
    have hlow : (H.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ ∑ n ∈ H, Real.log (n : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro n hn
      have hyp := (Finset.mem_filter.mp hn).2
      have hyy' : 0 < y := by positivity
      have hmono := Real.log_le_log hyy' hyp
      rwa [show Real.log y = Real.log (N : ℝ) / 2 by
        rw [Real.log_rpow hNpos]; ring] at hmono
    have hCe : C ≤ ε * Real.log (N : ℝ) / 32 := by
      have h := (div_le_iff₀ hε).1 hlogN
      linarith
    have hxx : Real.log x = β * Real.log (N : ℝ) := Real.log_rpow hNpos β
    apply (le_of_mul_le_mul_right · (show 0 < Real.log (N : ℝ) / 2 by positivity))
    refine hlow.trans (hsum.trans ?_)
    rw [hxx]
    have hh := mul_le_mul_of_nonneg_left hCe (show 0 ≤ 2 * (N : ℝ) by positivity)
    calc
      2 * (N : ℝ) * (β * Real.log (N : ℝ) + C) ≤
          2 * (N : ℝ) * (β * Real.log (N : ℝ) + ε * Real.log (N : ℝ) / 32) := by
        gcongr
      _ = _ := by dsimp [β]; ring
  have hp : (L.card : ℝ) + (H.card : ℝ) = B.card := by
    exact_mod_cast (by
      simpa only [L, H, not_lt] using
        (Finset.card_filter_add_card_filter_not (s := B) (fun n : ℕ => (n : ℝ) < y)) :
        L.card + H.card = B.card)
  linarith

end
end ArithmeticShiftLaws.SwitchLaw
