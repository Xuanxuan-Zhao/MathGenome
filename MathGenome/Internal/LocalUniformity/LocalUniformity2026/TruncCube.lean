import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TruncCube
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Periodic

open Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal

namespace LocalUniformity.TruncCube

open TruncCubeSpec
open private smooth_eq_factored cutoff_ge_two loglog_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail
open private valuation_measurable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
open private twist_norm twist_mul twist_pow twist_cancel valuation_nat
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic

noncomputable section

variable (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
  (f : ArithmeticSequence) (τ : ℝ)

private theorem local_model_one : localModel R ξ f τ 1 = 1 := by
  simp [localModel, LocalUniformity.modelSequence, archimedeanTwist]

private theorem local_model_mul : CoprimeMultiplicative (localModel R ξ f τ) := by
  intro m n hm hn hmn
  simp only [localModel, ModelData.model_multiplicative R f ξ τ m n hm hn hmn,
    twist_mul (-τ) hm hn]
  ring

private theorem local_model_norm (hf : OneBounded f) :
    OneBounded (localModel R ξ f τ) := by
  intro n hn
  simpa [localModel, norm_mul, twist_norm] using ModelData.model_one_bounded R f ξ τ hf n hn

private theorem coefficient_one : coefficient R ξ f τ 1 = 1 := by
  simp [coefficient, ModelData.one_smooth]

private theorem coefficient_mul : CoprimeMultiplicative (coefficient R ξ f τ) := by
  intro m n hm hn hmn
  have hs : m * n ∈ smoothNumbers R ↔ m ∈ smoothNumbers R ∧ n ∈ smoothNumbers R := by
    simp only [smoothNumbers, Set.mem_ofPred_eq, hm, hn, Nat.mul_pos hm hn, true_and,
      Nat.primeFactors_mul hm.ne' hn.ne', Finset.mem_union, or_imp, forall_and]
  rw [coefficient, coefficient, coefficient, hs]
  by_cases h₁ : m ∈ smoothNumbers R <;> by_cases h₂ : n ∈ smoothNumbers R <;>
    simp only [h₁, h₂, and_self, and_false, false_and, ite_true, ite_false, zero_mul, mul_zero]
  let value (p a : ℕ) :=
    localModel R ξ f τ (p ^ a) - characterSequence ξ p * localModel R ξ f τ (p ^ (a-1))
  change (m*n).factorization.prod value = m.factorization.prod value * n.factorization.prod value
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors value

private theorem coefficient_norm (hf : OneBounded f) (d : ℕ) :
    ‖coefficient R ξ f τ d‖ ≤ (2 : ℝ) ^ d.primeFactors.card := by
  unfold coefficient
  split_ifs
  · rw [← Finset.prod_const]
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hχ := ξ.norm_le_one (p : ZMod q)
    change ‖characterSequence ξ p‖ ≤ 1 at hχ
    calc
      _ ≤ 1 + 1 * 1 := add_le_add (local_model_norm R ξ f τ hf _ (pow_pos hpp _))
        (mul_le_mul hχ (local_model_norm R ξ f τ hf _ (pow_pos hpp _)) (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  · simp

private theorem coefficient_prime_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    coefficient R ξ f τ (p ^ (a+1)) = localModel R ξ f τ (p ^ (a+1)) -
      characterSequence ξ p * localModel R ξ f τ (p ^ a) := by
  have hs : (p ^ (a+1)) ∈ smoothNumbers R ↔ (p : ℝ) ≤ R := by
    simp only [smoothNumbers, Set.mem_ofPred_eq, pow_pos hp.pos, true_and,
      Nat.primeFactors_pow_succ, hp.primeFactors, Finset.mem_singleton, forall_eq]
  by_cases h : (p : ℝ) ≤ R
  · rw [coefficient, ite_eq_left (hs.mpr h), Nat.primeFactors_pow_succ, hp.primeFactors,
      Finset.prod_singleton, hp.factorization_pow]
    simp
  · have large (b : ℕ) : localModel R ξ f τ (p ^ b) = characterSequence ξ p ^ b := by
      cases b with
      | zero => simpa using local_model_one R ξ f τ
      | succ b =>
        have hmodel : modelSequence R f ξ τ (p ^ (b+1)) = characterTwist ξ τ p ^ (b+1) :=
          (ModelData.model_prime_pow R f ξ τ p (b+1) hp (Nat.succ_pos b)).trans (ite_eq_right h)
        rw [localModel, hmodel, twist_pow (-τ) hp.pos, ← mul_pow]
        congr 1
        rw [characterTwist, mul_assoc, twist_cancel, mul_one]
    rw [coefficient, ite_eq_right (not_congr hs |>.mpr h), large, large, pow_succ']
    simp

private def arithmetic (g : ArithmeticSequence) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else g n, by simp⟩

private theorem arithmetic_apply {g : ArithmeticSequence} {n : ℕ} (hn : n ≠ 0) :
    arithmetic g n = g n := ite_eq_right hn

private theorem arithmetic_multiplicative {g : ArithmeticSequence} (hg : g 1 = 1)
    (hmul : CoprimeMultiplicative g) : (arithmetic g).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simpa [arithmetic_apply Nat.one_ne_zero] using hg, fun {m n} hm hn h =>
      by simpa only [arithmetic_apply hm, arithmetic_apply hn, arithmetic_apply (mul_ne_zero hm hn)]
        using hmul m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h⟩

private theorem convolution_apply (g h : ArithmeticSequence) (n : ℕ) :
    (arithmetic g * arithmetic h) n = ∑ d ∈ n.divisors, g d * h (n/d) := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos := Nat.pos_of_mem_divisors hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hn := Nat.ne_zero_of_mem_divisors hd
  have hquot : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv) hpos).ne'
  exact congrArg₂ (· * ·) (arithmetic_apply hpos.ne') (arithmetic_apply hquot)

private theorem character_mul (m n : ℕ) :
    characterSequence ξ (m*n) = characterSequence ξ m * characterSequence ξ n := by
  simp [characterSequence]

private theorem convolution_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (arithmetic (coefficient R ξ f τ) * arithmetic (characterSequence ξ)) (p ^ a) =
      localModel R ξ f τ (p ^ a) := by
  rw [convolution_apply, Nat.sum_divisors_prime_pow hp]
  have quotient (b) (i) (hi : i ≤ b) : p ^ b / p ^ i = p ^ (b-i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi, pow_add]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
  induction a with
  | zero => simp [local_model_one, coefficient_one, characterSequence]
  | succ a ih =>
    rw [Finset.sum_range_succ, quotient _ _ le_rfl, Nat.sub_self, pow_zero,
      show characterSequence ξ 1 = 1 by simp [characterSequence], mul_one, coefficient_prime_succ R ξ f τ hp]
    have hrs : (∑ i ∈ Finset.range (a+1),
        coefficient R ξ f τ (p^i) * characterSequence ξ (p^(a+1) / p^i)) =
        characterSequence ξ p * ∑ i ∈ Finset.range (a+1),
          coefficient R ξ f τ (p^i) * characterSequence ξ (p^a / p^i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≤ a := by simpa using hi
      rw [quotient _ _ (by omega), quotient _ _ hia,
        show a+1-i = (a-i)+1 by omega, pow_succ, character_mul]
      ring
    rw [hrs, ih]
    ring

theorem integer_conv : integerConvStatement := by
  intro R q _ ξ f hf τ
  refine ⟨coefficient_one R ξ f τ, coefficient_mul R ξ f τ,
    fun d hd => ite_eq_right hd, coefficient_norm R ξ f τ hf, ?_⟩
  intro n hn
  have hχ : (arithmetic (characterSequence ξ)).IsMultiplicative :=
    arithmetic_multiplicative (by simp [characterSequence]) fun m n _ _ _ => character_mul ξ m n
  have hu := arithmetic_multiplicative (coefficient_one R ξ f τ) (coefficient_mul R ξ f τ)
  have hB := arithmetic_multiplicative (local_model_one R ξ f τ) (local_model_mul R ξ f τ)
  have h := (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hu.mul hχ) _ hB).mpr
    fun p a hp => (convolution_prime_pow R ξ f τ hp a).trans (arithmetic_apply (pow_ne_zero _ hp.ne_zero)).symm
  have he := congrArg (fun g : ArithmeticFunction ℂ => g n) h
  rwa [convolution_apply, arithmetic_apply hn.ne', eq_comm] at he

theorem term_periodic : periodicStatement := by
  intro q _ ξ d n
  by_cases hd : d = 0
  · simp [hd]
  have hiff : d ∣ n+d*q ↔ d ∣ n := (Nat.dvd_add_iff_left (dvd_mul_right d q)).symm
  by_cases hn : d ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [term, ite_eq_left (hiff.mpr (dvd_mul_right d k)), term, ite_eq_left (dvd_mul_right d k),
      ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    simp [characterSequence, Nat.cast_add]
  · simp only [term, ite_eq_right hn, ite_eq_right (fun h => hn (hiff.mp h))]


private theorem cutoff_mem {R : ℝ} {p : {p : ℕ // p.Prime}} :
    p ∈ PadicSpec.cutoffPrimes R ↔ (p.val : ℝ) ≤ R := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨u, _, rfl⟩
    exact (mem_primesUpTo R u.val |>.mp u.property).2
  · intro h
    exact Finset.mem_map.mpr
      ⟨⟨p.val, (mem_primesUpTo R p.val).mpr ⟨p.property, h⟩⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩

-- Use the same finite residue data to evaluate the local factors and the divisor terms.
private theorem positive_lift {R : ℝ} (x : PrimeCoordinates R)
    (a : PadicSpec.cutoffPrimes R → ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : PadicSpec.cutoffPrimes R,
      letI : Fact p.val.val.Prime := ⟨p.val.property⟩
      Compatible.residue p.val.val (a p) (x p) = (n : ZMod (p.val.val ^ a p)) := by
  let s (p : PadicSpec.cutoffPrimes R) := p.val.val ^ a p
  let r (p : PadicSpec.cutoffPrimes R) : ZMod (s p) :=
    @Compatible.residue p.val.val ⟨p.val.property⟩ (a p) (x p)
  have hs (p) : s p ≠ 0 := pow_ne_zero _ p.val.property.ne_zero
  let n := Nat.chineseRemainderOfFinset (fun p => (r p).val) s Finset.univ
    (fun p _ => hs p) (by
      intro p _ t _ hpt
      exact ((Nat.coprime_primes p.val.property t.val.property).mpr
        (fun h => hpt (Subtype.ext (Subtype.ext h)))).pow _ _)
  let P := ∏ p, s p
  refine ⟨n.val + P, Nat.add_pos_right _ (Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (hs p)), ?_⟩
  intro p
  have : NeZero (s p) := ⟨hs p⟩
  have hm : n.val ≡ n.val + P [MOD s p] :=
    Nat.modEq_of_dvd' (Nat.le_add_right _ _)
      (by
        rcases Finset.dvd_prod_of_mem s (Finset.mem_univ p) with ⟨k,hk⟩
        exact ⟨k, by simpa only [Nat.add_sub_cancel_left] using hk⟩)
  change r p = ((n.val + P : ℕ) : ZMod (s p))
  rw [← ZMod.natCast_zmod_val (r p), ZMod.natCast_eq_natCast_iff]
  exact (n.property p (Finset.mem_univ p)).symm.trans hm

private theorem congruent_unique_mod {R : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hR : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ R) {x : PrimeCoordinates R} {n t : ℕ}
    (hn : congruent m x n) (ht : congruent m x t) : n ≡ t [MOD m] := by
  rw [Nat.modEq_iff_dvd]
  have hdiv : m ∣ (↑t - ↑n : ℤ).natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp ha
    by_cases hzero : a = 0
    · simp [hzero]
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p hzero).trans ha, hm⟩
    let i : PadicSpec.cutoffPrimes R := ⟨⟨p,hp⟩, cutoff_mem.mpr (hR p hmem)⟩
    have hmod : n ≡ t [MOD p ^ m.factorization p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((hn i).symm.trans (ht i))
    have hpow := pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm).mp ha)
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (hmod.of_dvd hpow))
  exact Int.natCast_dvd.mpr hdiv

theorem padic_term_eq {R : ℝ} (ξ : DirichletCharacter ℂ q) {d : ℕ} (hd : d ≠ 0)
    (hR : ∀ p ∈ (d*q).primeFactors, (p : ℝ) ≤ R) {x : PrimeCoordinates R} {n : ℕ}
    (hn : congruent (d*q) x n) : padicTerm ξ d x = term ξ d n := by
  have hex : ∃ t, congruent (d*q) x t := ⟨n, hn⟩
  have hr : congruent (d*q) x (representative (d*q) x) := by
    rw [representative, dite_eq_left hex]
    exact Nat.find_spec hex
  have hm := congruent_unique_mod (mul_ne_zero hd (NeZero.ne q)) hR hr hn
  unfold padicTerm
  rw [← (term_periodic ξ d).map_mod_nat (representative (d*q) x),
    ← (term_periodic ξ d).map_mod_nat n, hm]

private theorem residue_lower (p : ℕ) [Fact p.Prime] {a b : ℕ} (hab : a ≤ b)
    {x y : ℤ_[p]} (h : Compatible.residue p b x = Compatible.residue p b y) :
    Compatible.residue p a x = Compatible.residue p a y := by
  rw [← Compatible.Results.residueCompatible p a b hab x, ← Compatible.Results.residueCompatible p a b hab y, h]

private theorem residue_valuation (p : ℕ) [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) (a : ℕ) :
    Compatible.residue p a x = 0 ↔ a ≤ x.valuation := by
  rw [← Compatible.Results.valuationResidue p x a]
  have hx' : (x : ℚ_[p]) ≠ 0 := by simpa using hx
  rw [Compatible.valuation, _root_.Padic.addValuation.apply hx', PadicInt.valuation_coe]
  exact_mod_cast (Iff.rfl : a ≤ x.valuation ↔ a ≤ x.valuation)

private theorem same_valuation (p : ℕ) [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    {b : ℕ} (hb : x.valuation + 1 ≤ b)
    (h : Compatible.residue p b x = Compatible.residue p b y) :
    x.valuation = y.valuation := by
  apply Nat.le_antisymm
  · apply (residue_valuation p hy _).mp
    rw [← residue_lower p (by omega : x.valuation ≤ b) h]
    exact (residue_valuation p hx _).mpr le_rfl
  · apply Nat.lt_succ_iff.mp
    by_contra! hbad
    have hz := (residue_valuation p hy _).mpr hbad
    rw [← residue_lower p hb h] at hz
    have hh := (residue_valuation p hx _).mp hz
    omega

private theorem same_unit_residue (p : ℕ) [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : x.valuation = y.valuation) (e : ℕ)
    (h : Compatible.residue p (x.valuation+e) x = Compatible.residue p (x.valuation+e) y) :
    Compatible.residue p e (PadicInt.unitCoeff hx) =
      Compatible.residue p e (PadicInt.unitCoeff hy) := by
  have res_dvd (a : ℕ) (u : ℤ_[p]) :
      Compatible.residue p a u = 0 ↔ (p : ℤ_[p]) ^ a ∣ u := by
    change u ∈ RingHom.ker (PadicInt.toZModPow a) ↔ _
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  apply sub_eq_zero.mp
  rw [← map_sub, res_dvd]
  have hz : Compatible.residue p (x.valuation+e) (x-y) = 0 := by
    rw [map_sub, h, sub_self]
  rw [res_dvd, pow_add] at hz
  have hmul : x-y = (p : ℤ_[p]) ^ x.valuation *
      ((PadicInt.unitCoeff hx : ℤ_[p]) - (PadicInt.unitCoeff hy : ℤ_[p])) := by
    rw [mul_sub]
    exact congrArg₂ (· - ·)
      (by simpa only [mul_comm] using PadicInt.unitCoeff_spec hx)
      (by simpa only [mul_comm, hv] using PadicInt.unitCoeff_spec hy)
  rw [hmul] at hz
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne (p : ℤ_[p])))).mp hz

private theorem cutoff_smooth_part {R : ℝ} (x : PrimeCoordinates R) :
    (padicSmoothPart x) ≠ 0 ∧ ∀ (r : ℕ) (hr : r.Prime),
      (padicSmoothPart x).factorization r =
        if h : (r : ℝ) ≤ R then
          let p : PadicSpec.cutoffPrimes R :=
            ⟨⟨r, hr⟩, cutoff_mem.mpr h⟩
          @PadicInt.valuation r ⟨hr⟩ (x p)
        else 0 := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ p.val.property.ne_zero), ?_⟩
  intro r hr
  unfold padicSmoothPart
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ p.val.property.ne_zero)]
  by_cases h : (r : ℝ) ≤ R
  · let p : PadicSpec.cutoffPrimes R := ⟨⟨r,hr⟩, cutoff_mem.mpr h⟩
    rw [dite_eq_left h, Finset.sum_eq_single p]
    · simp [p, hr.factorization_pow]
    · intro t _ ht
      have hne : r ≠ t.val.val := fun he => ht (Subtype.ext (Subtype.ext he.symm))
      simp [t.val.property.factorization_pow, hne]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    have hne : r ≠ t.val.val := fun he => h (he ▸ cutoff_mem.mp t.property)
    simp [t.val.property.factorization_pow, hne]

private theorem smooth_divisors_lift {R : ℝ} {x : PrimeCoordinates R} {n : ℕ} (hn : n ≠ 0)
    (hv : ∀ p : PadicSpec.cutoffPrimes R,
      @PadicInt.valuation p.val.val ⟨p.val.property⟩ (x p) = n.factorization p.val.val) :
    (padicSmoothPart x).divisors = n.divisors.filter (· ∈ smoothNumbers R) := by
  obtain ⟨hs, hfac⟩ := cutoff_smooth_part x
  ext d
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, _⟩
    have hd0 : d ≠ 0 := fun h => hs (zero_dvd_iff.mp (h ▸ hd))
    have hle := (Nat.factorization_prime_le_iff_dvd hd0 hs).mpr hd
    refine ⟨⟨(Nat.factorization_prime_le_iff_dvd hd0 hn).mp (fun r hr => ?_), hn⟩, ?_⟩
    · specialize hle r hr
      rw [hfac r hr] at hle
      split_ifs at hle with hp
      · exact hle.trans_eq (hv ⟨⟨r, hr⟩, cutoff_mem.mpr hp⟩)
      · omega
    · refine ⟨Nat.pos_of_ne_zero hd0, fun r hr => ?_⟩
      have hpos := Nat.pos_of_ne_zero ((Finsupp.mem_support_iff.mp (show r ∈ d.factorization.support from hr)))
      by_contra! hR
      have hh := hle r (Nat.prime_of_mem_primeFactors hr)
      rw [hfac r (Nat.prime_of_mem_primeFactors hr), dite_eq_right (not_le.mpr hR)] at hh
      omega
  · rintro ⟨⟨hd, _⟩, hdR⟩
    obtain ⟨hd0, hR⟩ := hdR
    refine ⟨(Nat.factorization_prime_le_iff_dvd hd0.ne' hs).mp (fun r hr => ?_), hs⟩
    rw [hfac r hr]
    split_ifs with hp
    · rw [hv ⟨⟨r, hr⟩, cutoff_mem.mpr hp⟩]
      exact (Nat.factorization_prime_le_iff_dvd hd0.ne' hn).mpr hd r hr
    · by_contra! hpos
      exact hp (hR r (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos)))

private theorem coordinates_ae_ne_zero (R : ℝ) :
    ∀ᵐ x : PrimeCoordinates R ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R), ∀ p, x p ≠ 0 := by
  rw [ae_all_iff]
  intro p
  let μ (t : PadicSpec.cutoffPrimes R) := @Compatible.haar t.val.val ⟨t.val.property⟩
  have (t : PadicSpec.cutoffPrimes R) : IsProbabilityMeasure (μ t) :=
    @Compatible.Results.haarProbability t.val.val ⟨t.val.property⟩
  have hp : ∀ᵐ y ∂μ p, y ≠ 0 := by
    rw [ae_iff]
    simp [μ, Compatible.Results.singletonNull]
  exact (Measure.quasiMeasurePreserving_eval μ p).ae hp

theorem padic_conv : padicConvStatement := by
  intro R q _ ξ hprim hq f hf hmult hnon τ z hz
  filter_upwards [coordinates_ae_ne_zero R] with x hx
  let v (p : PadicSpec.cutoffPrimes R) := @PadicInt.valuation p.val.val ⟨p.val.property⟩ (x p)
  let a (p : PadicSpec.cutoffPrimes R) := v p + q.factorization p.val.val + 1
  obtain ⟨n, hn, hres⟩ := positive_lift x a
  have hv (p : PadicSpec.cutoffPrimes R) : v p = n.factorization p.val.val := by
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    have hn0 : (n : ℤ_[p.val.val]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq := same_valuation p.val.val (hx p) hn0
      (show v p + 1 ≤ a p by dsimp [a]; omega)
      (by simpa only [map_natCast] using hres p)
    exact heq.trans ((valuation_nat p.val.val n).trans (Nat.factorization_def n p.val.property).symm)
  have hmodel : localProduct ξ f τ z x = localModel R ξ f τ n := by
    rw [localModel, Padic.local_decomposition R ξ hprim hq f hf hmult hnon τ z hz n hn,
      localProduct]
    let g (p : {p : ℕ // p.Prime}) : ℂ :=
      @PadicSpec.localFactor q ξ f τ p.val ⟨p.property⟩ (z p.val)
        (n : @PadicInt p.val ⟨p.property⟩)
    change _ = ∏ p ∈ PadicSpec.cutoffPrimes R, g p
    rw [← Finset.prod_coe_sort (PadicSpec.cutoffPrimes R) g]
    apply Finset.prod_congr rfl
    intro t _
    letI : Fact t.val.val.Prime := ⟨t.val.property⟩
    have hn0 : (n : ℤ_[t.val.val]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : (x t).valuation = (n : ℤ_[t.val.val]).valuation := by
      rw [valuation_nat, ← Nat.factorization_def n t.val.property]
      exact hv t
    have hu := same_unit_residue t.val.val (hx t) hn0 heq (q.factorization t.val.val)
      (residue_lower t.val.val (Nat.le_succ _) (by simpa only [map_natCast] using hres t))
    simp only [g, PadicSpec.localFactor, dite_eq_right (hx t), dite_eq_right hn0, hu]
    rw [heq]
  rw [hmodel, (integer_conv R ξ f hf τ).2.2.2.2 n hn, smooth_divisors_lift hn.ne' hv]
  calc
    _ = ∑ d ∈ n.divisors.filter (· ∈ smoothNumbers R),
        coefficient R ξ f τ d * characterSequence ξ (n/d) := by
      symm
      apply Finset.sum_filter_of_ne
      intro d _ hd
      by_contra! hh
      exact hd (by simp [coefficient, hh])
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hd, hdR⟩ := Finset.mem_filter.mp hd
      have hd0 := (Nat.pos_of_mem_divisors hd).ne'
      have hm (p : PadicSpec.cutoffPrimes R) : (d*q).factorization p.val.val ≤ a p := by
        rw [Nat.factorization_mul hd0 (NeZero.ne q), Finsupp.add_apply]
        have hle := (Nat.factorization_prime_le_iff_dvd hd0 hn.ne').mpr
          (Nat.dvd_of_mem_divisors hd) p.val.val p.val.property
        rw [← hv p] at hle
        dsimp only [a]
        omega
      have hx' : congruent (d*q) x n := by
        intro p
        letI : Fact p.val.val.Prime := ⟨p.val.property⟩
        simpa only [map_natCast] using residue_lower p.val.val (hm p)
          (x := x p) (y := (n : ℤ_[p.val.val])) (by simpa only [map_natCast] using hres p)
      have hR : ∀ p ∈ (d*q).primeFactors, (p : ℝ) ≤ R := by
        rw [Nat.primeFactors_mul hd0 (NeZero.ne q)]
        intro p hp
        exact (Finset.mem_union.mp hp).elim (hdR.2 p) (hq p)
      rw [padic_term_eq ξ hd0 hR hx', term, ite_eq_left (Nat.dvd_of_mem_divisors hd)]


private theorem prod_cutoff_factorization {R : ℝ} {d : ℕ} (hd : d ∈ smoothNumbers R) :
    (∏ p : PadicSpec.cutoffPrimes R, p.val.val ^ d.factorization p.val.val) = d := by
  let g (p : {p : ℕ // p.Prime}) := p.val ^ d.factorization p.val
  change (∏ p : PadicSpec.cutoffPrimes R, g p.val) = d
  rw [Finset.prod_coe_sort (PadicSpec.cutoffPrimes R) g]
  simp only [PadicSpec.cutoffPrimes, Finset.prod_map]
  change (∏ p ∈ (primesUpTo R).attach, p.val ^ d.factorization p.val) = d
  rw [Finset.prod_attach (primesUpTo R) (fun p : ℕ => p ^ d.factorization p)]
  calc
    _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := ?_
    _ = d := (Nat.prod_primeFactors_pow_factorization hd.1.ne').symm
  symm
  apply Finset.prod_subset
  · intro p hp
    exact (mem_primesUpTo R p).mpr ⟨Nat.prime_of_mem_primeFactors hp, hd.2 p hp⟩
  · intro p _ hp
    have h : d.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (show p ∉ d.factorization.support from hp)
    simp [h]

private theorem padic_dvd_iff {R : ℝ} {d : ℕ} (hd : d ∈ smoothNumbers R)
    {x : PrimeCoordinates R} (hx : ∀ p, x p ≠ 0) :
    d ∣ padicSmoothPart x ↔ congruent d x 0 := by
  obtain ⟨hs,hfac⟩ := cutoff_smooth_part x
  rw [← Nat.factorization_prime_le_iff_dvd hd.1.ne' hs]
  constructor
  · intro h p
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    have hh := h p.val.val p.val.property
    rw [hfac _ p.val.property, dite_eq_left (cutoff_mem.mp p.property)] at hh
    simpa only [Nat.cast_zero] using (residue_valuation p.val.val (hx p) _).mpr hh
  · intro h p hp
    rw [hfac p hp]
    split_ifs with hpR
    · let t : PadicSpec.cutoffPrimes R := ⟨⟨p,hp⟩, cutoff_mem.mpr hpR⟩
      letI : Fact p.Prime := ⟨hp⟩
      exact (residue_valuation p (hx t) _).mp (by simpa only [Nat.cast_zero] using h t)
    · simpa only [Nat.le_zero] using Finsupp.notMem_support_iff.mp
        (show p ∉ d.primeFactors from fun hm => hpR (hd.2 p hm))

private theorem measurable_congruent {R : ℝ} (m n : ℕ) :
    MeasurableSet {x : PrimeCoordinates R | congruent m x n} := by
  have he : {x : PrimeCoordinates R | congruent m x n} =
      ⋂ p : PadicSpec.cutoffPrimes R, {x | @Compatible.residue p.val.val ⟨p.val.property⟩
        (m.factorization p.val.val) (x p) = (n : ZMod (p.val.val ^ m.factorization p.val.val))} :=
    by ext x; simp [congruent]
  rw [he]
  refine MeasurableSet.iInter fun p => ?_
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  exact (((Compatible.Results.residue_continuous p.val.val _).measurable).comp
    (measurable_pi_apply p)) (measurableSet_singleton _)

private theorem congruent_shift_measure {R : ℝ} {d : ℕ} (hd : d ∈ smoothNumbers R) (a : ℕ) :
    Compatible.primeLaw (PadicSpec.cutoffPrimes R) {x | congruent d (shift x a) 0} =
      (d : ℝ≥0∞)⁻¹ := by
  let e (p : PadicSpec.cutoffPrimes R) := d.factorization p.val.val
  let r (p : PadicSpec.cutoffPrimes R) : ZMod (p.val.val ^ e p) := -(a : ZMod _)
  have hset : {x : PrimeCoordinates R | congruent d (shift x a) 0} =
      {x | ∀ p : PadicSpec.cutoffPrimes R,
        @Compatible.residue p.val.val ⟨p.val.property⟩ (e p) (x p) = r p} := by
    ext x
    change congruent d (shift x a) 0 ↔ _
    apply forall_congr'
    intro p
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    simp only [shift, diagonal, Nat.cast_zero]
    change Compatible.residue p.val.val (e p) (x p + (a : ℤ_[p.val.val])) = 0 ↔ _
    rw [map_add, map_natCast, add_eq_zero_iff_eq_neg]
  rw [hset, Compatible.Results.primeCylinders (PadicSpec.cutoffPrimes R) e r,
    ← ENNReal.prod_inv_distrib (fun i j _ _ _ => Or.inr (by finiteness))]
  congr 1
  exact_mod_cast prod_cutoff_factorization hd

private theorem count_shift_divisible {X : ℝ} (hX : 1 ≤ X) {a : ℕ} (ha : 1 ≤ a)
    (haX : (a : ℝ) ≤ X+1) (d : ℕ) (hd : d ≠ 0) :
    ((centers X).filter (fun n => d ∣ n+a)).card / (X : ℝ) ≤ 4 / (d : ℝ) := by
  let T := ⌊3*X+1⌋₊
  have hsub : ((centers X).filter (fun n => d ∣ n+a)).image (· + a) ⊆
      (Finset.Ioc 0 T).filter (d ∣ ·) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hn, hnd⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, hnd⟩
    apply (Nat.le_floor_iff (by linarith : 0 ≤ 3*X+1)).mpr
    push_cast
    have hnX : (n : ℝ) ≤ 2*X :=
      (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2
    linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h), Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hT : (T : ℝ) ≤ 4 * X := (Nat.floor_le (by linarith)).trans (by linarith)
  have hcalc : ((T / d : ℕ) : ℝ) * d ≤ 4 * X := by
    have h := Nat.div_mul_le_self T d
    exact (by exact_mod_cast h : ((T / d : ℕ) : ℝ) * d ≤ T).trans hT
  apply (div_le_iff₀ (by linarith : 0 < X)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hdR).mpr
  have hreal : (((centers X).filter (fun n => d ∣ n+a)).card : ℝ) ≤ (T / d : ℕ) :=
    by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hreal hdR.le).trans hcalc


private theorem integer_divisor_average {X : ℝ} (hX : 1 ≤ X) {a : ℕ}
    (ha : 1 ≤ a) (haX : (a : ℝ) ≤ X+1) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (hs : Summable (fun d : ℕ => w d / d)) :
    (∑ n ∈ centers X, ∑ d ∈ (n+a).divisors, w d) / X ≤
      4 * ∑' d : ℕ, w d / d := by
  let T := ⌊3*X+1⌋₊
  have hsubset (n : ℕ) (hn : n ∈ centers X) :
      (n+a).divisors ⊆ Finset.Ioc 0 T := by
    intro d hd
    apply Finset.mem_Ioc.mpr
    refine ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans ?_⟩
    apply (Nat.le_floor_iff (by linarith)).mpr
    push_cast
    have hnX : (n : ℝ) ≤ 2*X :=
      (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2
    linarith
  have heq : (∑ n ∈ centers X, ∑ d ∈ (n+a).divisors, w d) =
      ∑ n ∈ centers X, ∑ d ∈ Finset.Ioc 0 T, if d ∣ n+a then w d else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨hh, _⟩ => ⟨hsubset n hn (Nat.mem_divisors.mpr ⟨hh, by omega⟩), hh⟩,
      fun ⟨_,hh⟩ => ⟨hh, by omega⟩⟩
  rw [heq, Finset.sum_comm, Finset.sum_div]
  calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 T, 4 * (w d / d) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
      rw [show 4 * (w d / d) = w d * (4 / d) by ring]
      exact mul_le_mul_of_nonneg_left
        (count_shift_divisible hX ha haX d (Finset.mem_Ioc.mp hd).1.ne') (hw d)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun d _ => div_nonneg (hw d) (Nat.cast_nonneg _))) (by norm_num)

private theorem shift_measurable {R : ℝ} (a : ℕ) :
    Measurable (fun x : PrimeCoordinates R => shift x a) := by
  apply Measurable.of_eval
  intro p
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  change Measurable (fun x : PrimeCoordinates R => x p + (a : ℤ_[p.val.val]))
  exact (measurable_pi_apply p).add_const _

private theorem shifted_coordinates_ae_ne_zero (R : ℝ) (a : ℕ) :
    ∀ᵐ x : PrimeCoordinates R ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R),
      ∀ p, shift x a p ≠ 0 := by
  rw [ae_all_iff]
  intro p
  let μ (t : PadicSpec.cutoffPrimes R) := @Compatible.haar t.val.val ⟨t.val.property⟩
  have (t : PadicSpec.cutoffPrimes R) : IsProbabilityMeasure (μ t) :=
    @Compatible.Results.haarProbability t.val.val ⟨t.val.property⟩
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  have hp : ∀ᵐ y ∂μ p, y + (a : ℤ_[p.val.val]) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, add_eq_zero_iff_eq_neg, Set.ofPred_eq_eq_singleton] using
      @Compatible.Results.singletonNull p.val.val ⟨p.val.property⟩ (-(a : ℤ_[p.val.val]))
  exact (Measure.quasiMeasurePreserving_eval μ p).ae hp

private theorem haar_divisor_average {R : ℝ} (a : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hz : ∀ d ∉ smoothNumbers R, w d = 0)
    (hs : Summable (fun d : ℕ => w d / d))
    (F : PrimeCoordinates R → ℝ) (hm : Measurable F) (hF : ∀ x, 0 ≤ F x)
    (hbound : ∀ᵐ x : PrimeCoordinates R ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R),
      F x ≤ ∑ d ∈ (padicSmoothPart (shift x a)).divisors, w d) :
    Integrable F (Compatible.primeLaw (PadicSpec.cutoffPrimes R)) ∧
    (∫ x, F x ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R)) ≤ ∑' d : ℕ, w d / d := by
  let μ := Compatible.primeLaw (PadicSpec.cutoffPrimes R)
  let S (d : ℕ) := {x : PrimeCoordinates R | congruent d (shift x a) 0}
  have hS (d : ℕ) : MeasurableSet (S d) := (measurable_congruent d 0).preimage (shift_measurable a)
  let G (d : ℕ) := (S d).indicator fun _ => ENNReal.ofReal (w d)
  have hG (d : ℕ) : Measurable (G d) := measurable_const.indicator (hS d)
  have hle : ∀ᵐ x ∂μ, ENNReal.ofReal (F x) ≤ ∑' d : ℕ, G d x := by
    filter_upwards [hbound, shifted_coordinates_ae_ne_zero R a] with x hbx hx
    apply (ENNReal.ofReal_le_ofReal hbx).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => hw d)]
    refine le_trans (Finset.sum_le_sum (fun d hd => ?_))
      (ENNReal.sum_le_tsum (s := (padicSmoothPart (shift x a)).divisors))
    by_cases hsmooth : d ∈ smoothNumbers R
    · have hmS : x ∈ S d :=
        (padic_dvd_iff hsmooth hx).mp (Nat.dvd_of_mem_divisors hd)
      simp [G, hmS]
    · simp [hz d hsmooth]
  have hlin : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (∑' d : ℕ, w d / d) := by
    apply (lintegral_mono_ae hle).trans
    rw [lintegral_tsum (fun d => (hG d).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun d => div_nonneg (hw d) (Nat.cast_nonneg _)) hs]
    apply le_of_eq
    congr 1
    funext d
    change (∫⁻ x, (S d).indicator (fun _ => ENNReal.ofReal (w d)) x ∂μ) = _
    rw [lintegral_indicator_const (hS d)]
    by_cases hd : d ∈ smoothNumbers R
    · rw [show μ (S d) = (d : ℝ≥0∞)⁻¹ from congruent_shift_measure hd a,
        div_eq_mul_inv, ENNReal.ofReal_mul (hw d)]
      congr 1
      simp [ENNReal.ofReal_inv_of_pos (show 0 < (d : ℝ) by exact_mod_cast hd.1)]
    · simp [hz d hd]
  have hi : Integrable F μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun d => div_nonneg (hw d) (Nat.cast_nonneg _))),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hF)]
  exact hlin

-- The summand at the smooth part already equals the desired moment.
-- Summing this nonnegative weight over all smooth divisors gives an Euler product upper bound.
private def momentWeight (m d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (1 + 2 * (d.factorization p : ℝ)) ^ m

private def momentSeriesTerm (m d : ℕ) : ℝ := momentWeight m d / d

private theorem moment_weight_nonneg (m d : ℕ) : 0 ≤ momentWeight m d := by
  unfold momentWeight
  positivity

private theorem moment_series_mul (m : ℕ) {d t : ℕ} (h : d.Coprime t) :
    momentSeriesTerm m (d*t) = momentSeriesTerm m d * momentSeriesTerm m t := by
  by_cases hd : d = 0
  · subst d
    have : t = 1 := by simpa using h
    subst t
    simp [momentSeriesTerm]
  by_cases ht : t = 0
  · subst t
    have : d = 1 := by simpa using h
    subst d
    simp [momentSeriesTerm]
  have hp : momentWeight m (d*t) = momentWeight m d * momentWeight m t := by
    let g (_ : ℕ) (a : ℕ) := (1+2*(a : ℝ))^m
    change (d*t).factorization.prod g = d.factorization.prod g * t.factorization.prod g
    rw [Nat.factorization_mul_of_coprime h]
    exact Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors g
  simp [momentSeriesTerm, hp, mul_div_mul_comm]

private theorem moment_prime_pow (m k : ℕ) {p : ℕ} (hp : p.Prime) :
    momentSeriesTerm m (p ^ (k+1)) = (1+2*(↑(k+1) : ℝ))^m * ((p : ℝ)⁻¹)^(k+1) := by
  simp [momentSeriesTerm, momentWeight, Nat.primeFactors_pow_succ, hp.primeFactors,
    hp.factorization_pow, div_eq_mul_inv, inv_pow]

private theorem local_moment_series (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖momentSeriesTerm m (p^k)‖) ∧
      (∑' k : ℕ, momentSeriesTerm m (p^k)) ≤ 1+A*(p : ℝ)⁻¹ := by
  let b (k : ℕ) := (3 : ℝ)^m * (k+1 : ℝ)^m * (1/2 : ℝ)^k
  have hb (k) : 0 ≤ b k := by dsimp [b]; positivity
  have hbs : Summable b := by
    have h := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one m (r := (1/2 : ℝ)) (by norm_num))
    convert h.mul_left (2*(3 : ℝ)^m) using 1
    ext k
    dsimp [b]
    push_cast
    rw [pow_succ (1/2 : ℝ)]
    ring
  refine ⟨∑' k, b k, tsum_nonneg hb, fun p hp => ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpinv : (p : ℝ)⁻¹ ≤ 1/2 := by simpa [one_div] using inv_anti₀ (by norm_num) hp2
  have hnon (k : ℕ) : 0 ≤ momentSeriesTerm m (p^k) :=
    div_nonneg (moment_weight_nonneg m _) (Nat.cast_nonneg _)
  have hbnd (k : ℕ) : momentSeriesTerm m (p^(k+1)) ≤ (p : ℝ)⁻¹ * b k := by
    rw [moment_prime_pow m k hp, pow_succ' ((p : ℝ)⁻¹)]
    dsimp [b]
    rw [← mul_pow]
    push_cast
    have hpow : (1+2*((k : ℝ)+1)) ^ m ≤ (3*((k : ℝ)+1)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hgeom := pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) hpinv k
    calc
      _ ≤ (3 * ((k : ℝ)+1)) ^ m * ((p : ℝ)⁻¹ * (1/2 : ℝ)^k) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hp0.le))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun k => hnon (k+1)) hbnd (hbs.mul_left (p : ℝ)⁻¹)
  have hfull : Summable (fun k : ℕ => momentSeriesTerm m (p^k)) := (summable_nat_add_iff 1).mp hs
  refine ⟨by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnon _)] using hfull, ?_⟩
  rw [hfull.tsum_eq_zero_add, show momentSeriesTerm m (p^0) = 1 by simp [momentSeriesTerm, momentWeight]]
  have hts := hs.tsum_le_tsum hbnd (hbs.mul_left (p : ℝ)⁻¹)
  rw [hbs.tsum_mul_left] at hts
  linarith

private def momentSmoothWeight (R : ℝ) (m d : ℕ) : ℝ :=
  if d ∈ smoothNumbers R then momentWeight m d else 0

set_option maxHeartbeats 1000000 in
private theorem moment_smooth_series (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ᶠ X : ℝ in atTop,
      Summable (fun d : ℕ => momentSmoothWeight (modelCutoff X) m d / d) ∧
      (∑' d : ℕ, momentSmoothWeight (modelCutoff X) m d / d) ≤
        C * Real.log (modelCutoff X)^K := by
  obtain ⟨A,hA,hlocal⟩ := local_moment_series m
  obtain ⟨c,C,hc,_,hdensity⟩ := Tail.density_scale
  obtain ⟨K,hK⟩ := exists_nat_ge A
  refine ⟨c⁻¹ ^ K, by positivity, K, ?_⟩
  filter_upwards [cutoff_ge_two, hdensity] with X hX hden
  let R := modelCutoff X
  have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := momentSeriesTerm m) (by simp [momentSeriesTerm, momentWeight]) (moment_series_mul m)
    (fun hp => (hlocal _ hp).1) (primesUpTo R)).2
  rw [Finset.filter_true_of_mem (fun p hp => (mem_primesUpTo R p |>.mp hp).1),
    ← smooth_eq_factored R] at hEuler
  have hHas : HasSum (fun d : ℕ => momentSmoothWeight R m d / d)
      (∏ p ∈ primesUpTo R, ∑' k : ℕ, momentSeriesTerm m (p^k)) := by
    have hi : HasSum ((smoothNumbers R).indicator (momentSeriesTerm m))
        (∏ p ∈ primesUpTo R, ∑' k : ℕ, momentSeriesTerm m (p^k)) :=
      (hasSum_subtype_iff_indicator (s := smoothNumbers R) (f := momentSeriesTerm m)).mp hEuler
    convert hi using 1
    ext d
    simp [momentSmoothWeight, Set.indicator, momentSeriesTerm, apply_ite (· / (d : ℝ))]
  refine ⟨hHas.summable, ?_⟩
  change (∑' d : ℕ, momentSmoothWeight R m d / d) ≤ _
  rw [hHas.tsum_eq]
  have hbound {p : ℕ} (hp : p ∈ primesUpTo R) :
      (∑' k : ℕ, momentSeriesTerm m (p^k)) ≤ ((1-(p : ℝ)⁻¹)⁻¹)^K := by
    have pp := ((mem_primesUpTo R p).mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
    have hi : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hi2 : (p : ℝ)⁻¹ ≤ 1/2 := by simpa [one_div] using inv_anti₀ (by norm_num) hp2
    have hbase : 1 + (p : ℝ)⁻¹ ≤ (1-(p : ℝ)⁻¹)⁻¹ := by
      rw [← one_div (1-(p : ℝ)⁻¹)]
      apply (le_div_iff₀ (show 0 < 1-(p : ℝ)⁻¹ by linarith)).mpr
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
    calc
      _ ≤ 1 + A * (p : ℝ)⁻¹ := (hlocal p pp).2
      _ ≤ 1 + K * (p : ℝ)⁻¹ := by gcongr
      _ ≤ (1 + (p : ℝ)⁻¹)^K := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _
  calc
    _ ≤ ∏ p ∈ primesUpTo R, ((1-(p : ℝ)⁻¹)⁻¹)^K := by
      exact Finset.prod_le_prod₀
        (fun p _ => tsum_nonneg (fun _ => div_nonneg (moment_weight_nonneg m _) (Nat.cast_nonneg _)))
        (fun _ hp => hbound hp)
    _ = ((roughDensity R)⁻¹)^K := by
      rw [Finset.prod_pow (primesUpTo R) K (fun p : ℕ => (1-(p : ℝ)⁻¹)⁻¹)]
      simp only [roughDensity, one_div, Finset.prod_inv_distrib]
    _ ≤ (c⁻¹ ^ K) * Real.log (modelCutoff X)^K := by
      rw [← mul_pow]
      have hlog : 0 < Real.log R := Real.log_pos (by change 1 < modelCutoff X; linarith)
      have hpos : 0 < c / Real.log R := div_pos hc hlog
      apply pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hden.1))
      have hi := inv_anti₀ hpos hden.1
      simpa [R, inv_div, div_eq_mul_inv, mul_comm] using hi


private theorem cutoff_prod_values {M : Type*} [CommMonoid M] (R : ℝ) (g : ℕ → M) :
    (∏ p : PadicSpec.cutoffPrimes R, g p.val.val) = ∏ p ∈ primesUpTo R, g p := by
  rw [Finset.prod_coe_sort (PadicSpec.cutoffPrimes R) (fun p => g p.val)]
  simp only [PadicSpec.cutoffPrimes, Finset.prod_map]
  exact Finset.prod_attach _ g

private theorem diagonal_majorant (R : ℝ) (n : ℕ) :
    padicMajorant (diagonal R n) = integerMajorant R n := by
  unfold padicMajorant integerMajorant
  rw [← cutoff_prod_values]
  apply Finset.prod_congr rfl
  intro p _
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  have hv : (diagonal R n p).valuation = n.factorization p.val.val :=
    (valuation_nat p.val.val n).trans (Nat.factorization_def n p.val.property).symm
  rw [hv]

private theorem smooth_part_mem {R : ℝ} (x : PrimeCoordinates R) :
    padicSmoothPart x ∈ smoothNumbers R := by
  obtain ⟨hs,hfac⟩ := cutoff_smooth_part x
  refine ⟨Nat.pos_of_ne_zero hs, ?_⟩
  intro p hp
  by_contra h
  have he := hfac p (Nat.prime_of_mem_primeFactors hp)
  rw [dite_eq_right h] at he
  exact (Finsupp.mem_support_iff.mp (show p ∈ (padicSmoothPart x).factorization.support from hp)) he

private theorem majorant_moment_eq {R : ℝ} (x : PrimeCoordinates R) (m : ℕ) :
    padicMajorant x ^ m = momentSmoothWeight R m (padicSmoothPart x) := by
  rw [momentSmoothWeight, ite_eq_left (smooth_part_mem x), padicMajorant, ← Finset.prod_pow, momentWeight]
  let g (p : ℕ) := (1 + 2 * ((padicSmoothPart x).factorization p : ℝ)) ^ m
  change _ = ∏ p ∈ (padicSmoothPart x).primeFactors, g p
  rw [Finset.prod_subset (s₂ := primesUpTo R) (f := g)
    (fun p hp => (mem_primesUpTo R p).mpr ⟨Nat.prime_of_mem_primeFactors hp, (smooth_part_mem x).2 p hp⟩)
    (fun p _ hp => by simp [g, Finsupp.notMem_support_iff.mp
      (show p ∉ (padicSmoothPart x).factorization.support from hp)])]
  -- The preceding product can be indexed by the cutoff prime coordinates.
  rw [← cutoff_prod_values R g]
  apply Finset.prod_congr rfl
  intro p _
  have hv := (cutoff_smooth_part x).2 p.val.val p.val.property
  rw [dite_eq_left (cutoff_mem.mp p.property)] at hv
  simp only [g, hv]

private theorem smooth_part_diagonal_dvd (R : ℝ) {n : ℕ} (hn : n ≠ 0) :
    padicSmoothPart (diagonal R n) ∣ n := by
  obtain ⟨hs,hfac⟩ := cutoff_smooth_part (diagonal R n)
  apply (Nat.factorization_prime_le_iff_dvd hs hn).mp
  intro p hp
  rw [hfac p hp]
  split_ifs
  · letI : Fact p.Prime := ⟨hp⟩
    exact le_of_eq ((valuation_nat p n).trans (Nat.factorization_def n hp).symm)
  · exact Nat.zero_le _

private theorem padic_majorant_measurable {R : ℝ} : Measurable (@padicMajorant R) := by
  unfold padicMajorant
  apply Finset.measurable_prod
  intro p _
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  have h₀ : Measurable (fun x : PrimeCoordinates R => x p) := measurable_pi_apply p
  have h := (valuation_measurable p.val.val).comp h₀
  exact measurable_const.add (measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp h))

private theorem moment_smooth_nonneg (R : ℝ) (m d : ℕ) :
    0 ≤ momentSmoothWeight R m d := by
  unfold momentSmoothWeight
  split_ifs
  · exact moment_weight_nonneg m d
  · exact le_rfl

theorem moments : momentsStatement := by
  intro m
  obtain ⟨C,hC,K,h⟩ := moment_smooth_series m
  refine ⟨4*C, by positivity, K, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), cutoff_ge_two] with X hX hX1 hR
  intro a ha haX
  let R := modelCutoff X
  let w := momentSmoothWeight R m
  have hw := moment_smooth_nonneg R m
  have hpow : 0 ≤ Real.log R ^ K := pow_nonneg (Real.log_nonneg (by change 1 ≤ modelCutoff X; linarith)) _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (∑ n ∈ centers X, ∑ d ∈ (n+a).divisors, w d) / X := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply Finset.sum_le_sum
        intro n _
        rw [← diagonal_majorant, majorant_moment_eq]
        apply Finset.single_le_sum (f := w) (fun d _ => hw d)
        exact Nat.mem_divisors.mpr ⟨smooth_part_diagonal_dvd R (by omega), by omega⟩
      _ ≤ 4 * ∑' d : ℕ, w d / d := integer_divisor_average hX1 ha haX w hw hX.1
      _ ≤ _ := by linarith [hX.2]
  · have hh := haar_divisor_average a w hw (fun d hd => ite_eq_right hd) hX.1
      (fun x => padicMajorant (shift x a)^m)
      ((padic_majorant_measurable.comp (shift_measurable a)).pow_const m)
      (fun x => by unfold padicMajorant; positivity)
      (ae_of_all _ fun x => by
        rw [majorant_moment_eq]
        exact Finset.single_le_sum (f := w) (fun d _ => hw d)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, (cutoff_smooth_part (shift x a)).1⟩))
    exact ⟨hh.1, hh.2.trans (hX.2.trans (by nlinarith))⟩


private def countWeight (d : ℕ) : ℝ := 2 ^ d.primeFactors.card

private def weightAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else countWeight n, by simp⟩

private theorem weightAF_mul : weightAF.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [weightAF, countWeight], ?_⟩
  intro d t hd ht h
  simp only [weightAF, ArithmeticFunction.coe_mk, ite_eq_right hd, ite_eq_right ht,
    ite_eq_right (mul_ne_zero hd ht), countWeight, Nat.primeFactors_mul hd ht,
    Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]

private theorem countWeight_divisor_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, countWeight d) =
      ∏ p ∈ n.primeFactors, (1 + 2 * (n.factorization p : ℝ)) := by
  let Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  have hZ : Z.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast
  have eval (t : ℕ) : (weightAF * Z) t = ∑ d ∈ t.divisors, countWeight d := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    exact ite_eq_right (Nat.pos_of_mem_divisors hd).ne'
  rw [← eval, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (weightAF_mul.mul hZ) hn]
  change (∏ p ∈ n.primeFactors, (weightAF * Z) (p ^ n.factorization p)) = _
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [eval, Nat.sum_divisors_prime_pow hpp, Finset.sum_range_succ']
  simp [countWeight, Nat.primeFactors_pow_succ, hpp.primeFactors]
  ring

private theorem padic_majorant_divisor_sum {R : ℝ} (x : PrimeCoordinates R) :
    (∑ d ∈ (padicSmoothPart x).divisors, countWeight d) = padicMajorant x := by
  rw [countWeight_divisor_sum (cutoff_smooth_part x).1]
  simpa [momentSmoothWeight, smooth_part_mem x, momentWeight] using (majorant_moment_eq x 1).symm

private theorem padic_norm_term {R : ℝ} (ξ : DirichletCharacter ℂ q) (d : ℕ)
    (x : PrimeCoordinates R) : ‖padicTerm ξ d x‖ ≤ 1 := by
  unfold padicTerm term
  split_ifs
  · exact ξ.norm_le_one _
  · simp

private theorem padic_term_eq_zero {R : ℝ} (ξ : DirichletCharacter ℂ q)
    {x : PrimeCoordinates R} (hx : ∀ p, x p ≠ 0) {d : ℕ} (hd : d ∈ smoothNumbers R)
    (h : ¬ d ∣ padicSmoothPart x) : padicTerm ξ d x = 0 := by
  obtain ⟨t, _, ht⟩ := positive_lift x (fun p => (d*q).factorization p.val.val)
  have hex : ∃ t, congruent (d*q) x t := ⟨t, ht⟩
  let n := representative (d*q) x
  have hn : congruent (d*q) x n := by
    change congruent (d*q) x (representative (d*q) x)
    rw [representative, dite_eq_left hex]
    exact Nat.find_spec hex
  change term ξ d n = 0
  rw [term]
  apply ite_eq_right
  intro hnd
  apply h
  apply (padic_dvd_iff hd hx).mpr
  intro p
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  have hh : d.factorization p.val.val ≤ (d*q).factorization p.val.val := by
    rw [Nat.factorization_mul hd.1.ne' (NeZero.ne q), Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have he := residue_lower p.val.val hh (y := (n : ℤ_[p.val.val]))
    (by simpa only [map_natCast] using hn p)
  rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.ordProj_dvd d _).trans hnd)] at he
  simpa only [Nat.cast_zero] using he

private theorem padic_trunc_as_divisors {X : ℝ} (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (τ : ℝ) {x : PrimeCoordinates (modelCutoff X)}
    (hx : ∀ p, x p ≠ 0) :
    padicTruncated X ξ f τ x =
      ∑ d ∈ (padicSmoothPart x).divisors.filter (fun d : ℕ => (d : ℝ) ≤ modelDivisorCutoff X),
        coefficient (modelCutoff X) ξ f τ d * padicTerm ξ d x := by
  unfold padicTruncated
  let R := modelCutoff X
  let D := modelDivisorCutoff X
  have hD : 0 ≤ D := (Real.exp_pos _).le
  let u (d : ℕ) := coefficient R ξ f τ d * padicTerm ξ d x
  symm
  apply Finset.sum_subset

  · intro d hd
    obtain ⟨hd, hdD⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_floor_iff hD).mpr hdD⟩, ?_⟩
    exact ⟨Nat.pos_of_mem_divisors hd, fun p hp =>
      (smooth_part_mem x).2 p (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd)
        (cutoff_smooth_part x).1 hp)⟩
  · intro d hd hd'
    obtain ⟨hd, hdR⟩ := Finset.mem_filter.mp hd
    have hn : ¬ d ∣ padicSmoothPart x := fun hv =>
      hd' (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv, (cutoff_smooth_part x).1⟩,
        (Nat.le_floor_iff hD).mp (Finset.mem_Icc.mp hd).2⟩)
    simp [padic_term_eq_zero ξ hx hdR hn]


private def tailWeight (X : ℝ) (d : ℕ) : ℝ :=
  if d ∈ smoothNumbers (modelCutoff X) ∧ modelDivisorCutoff X < (d : ℝ)
    then countWeight d else 0

private theorem tailWeight_nonneg (X : ℝ) (d : ℕ) : 0 ≤ tailWeight X d := by
  simp only [tailWeight, countWeight]
  split_ifs <;> positivity

private theorem tailWeight_div (X : ℝ) (d : ℕ) : tailWeight X d / d = TailSpec.smoothTailTerm X d := by
  simp only [tailWeight, countWeight, TailSpec.smoothTailTerm]
  split_ifs <;> simp

private theorem local_product_measurable {R : ℝ} (z : ℕ → ℂ) :
    Measurable (fun x : PrimeCoordinates R => localProduct ξ f τ z x) := by
  apply Finset.measurable_prod
  intro p _
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  exact (Padic.local_factor_measurable ξ f τ p.val.val (z p.val.val)).comp
    (show Measurable (fun x : PrimeCoordinates R => x p) from measurable_pi_apply p)

private theorem padic_trunc_measurable (X : ℝ) :
    Measurable (padicTruncated X ξ f τ) := by
  apply Finset.measurable_sum
  intro d _
  have he (x : PrimeCoordinates (modelCutoff X)) : ∃ n, congruent (d*q) x n := by
    obtain ⟨n, _, hn⟩ := positive_lift x (fun p => (d*q).factorization p.val.val)
    exact ⟨n,hn⟩
  have hr : Measurable (fun x : PrimeCoordinates (modelCutoff X) => representative (d*q) x) := by
    simp only [representative, dite_eq_left (he _)]
    exact measurable_find he (measurable_congruent (d*q))
  exact measurable_const.mul ((measurable_of_countable (term ξ d)).comp hr)

private theorem local_product_norm {R : ℝ} (hf : OneBounded f) (z : ℕ → ℂ)
    (hz : ∀ p ∈ primesUpTo R, ‖z p‖ ≤ 1) (x : PrimeCoordinates R) :
    ‖localProduct ξ f τ z x‖ ≤ 1 := by
  rw [localProduct, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p _
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  exact Padic.local_factor_bound ξ f hf τ p.val.val _ (hz _ ((mem_primesUpTo R _).mpr
    ⟨p.val.property, cutoff_mem.mp p.property⟩)) (x p)

private theorem padic_trunc_bounds {X : ℝ} (hf : OneBounded f)
    {x : PrimeCoordinates (modelCutoff X)} (hx : ∀ p, x p ≠ 0) :
    ‖padicTruncated X ξ f τ x‖ ≤ padicMajorant x := by
  rw [padic_trunc_as_divisors ξ f τ hx, ← padic_majorant_divisor_sum x]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun d _ => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => by dsimp [countWeight]; positivity))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (padic_norm_term ξ d x)).trans
    (coefficient_norm _ ξ f τ hf d)

private theorem padic_trunc_error {X : ℝ} (hf : OneBounded f)
    {z : ℕ → ℂ} {x : PrimeCoordinates (modelCutoff X)} (hx : ∀ p, x p ≠ 0)
    (hconv : localProduct ξ f τ z x =
      ∑ d ∈ (padicSmoothPart x).divisors, coefficient (modelCutoff X) ξ f τ d * padicTerm ξ d x) :
    ‖localProduct ξ f τ z x - padicTruncated X ξ f τ x‖ ≤
      ∑ d ∈ (padicSmoothPart x).divisors, tailWeight X d := by
  rw [hconv, padic_trunc_as_divisors ξ f τ hx]
  let s := (padicSmoothPart x).divisors
  let u (d : ℕ) := coefficient (modelCutoff X) ξ f τ d * padicTerm ξ d x
  let P (d : ℕ) := (d : ℝ) ≤ modelDivisorCutoff X
  change ‖(∑ d ∈ s, u d) - ∑ d ∈ s.filter P, u d‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s P u, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun d hd => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => tailWeight_nonneg X d))
  obtain ⟨hd, hdD⟩ := Finset.mem_filter.mp hd
  have hdR : d ∈ smoothNumbers (modelCutoff X) :=
      ⟨Nat.pos_of_mem_divisors hd, fun p hp => (smooth_part_mem x).2 p
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (cutoff_smooth_part x).1 hp)⟩
  rw [tailWeight, ite_eq_left ⟨hdR, lt_of_not_ge hdD⟩, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (padic_norm_term ξ d x)).trans
    (coefficient_norm _ ξ f τ hf d)

private theorem trunc_diagonal (X : ℝ)
    (hq : ∀ p ∈ q.primeFactors, (p : ℝ) ≤ modelCutoff X) (n : ℕ) :
    padicTruncated X ξ f τ (diagonal (modelCutoff X) n) = truncated X ξ f τ n := by
  unfold padicTruncated truncated
  apply Finset.sum_congr rfl
  intro d hd
  have hdR := (Finset.mem_filter.mp hd).2
  congr 1
  apply padic_term_eq ξ hdR.1.ne'
  · rw [Nat.primeFactors_mul hdR.1.ne' (NeZero.ne q)]
    exact fun p hp => (Finset.mem_union.mp hp).elim (hdR.2 p) (hq p)
  · intro p
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    exact map_natCast _ _

private theorem model_diagonal (hprim : ξ.IsPrimitive) (hq : ∀ p ∈ q.primeFactors, (p : ℝ) ≤ R)
    (hf : OneBounded f) (hmul : CoprimeMultiplicative f) (hnon : ∃ n, 0 < n ∧ f n ≠ 0)
    (z : ℕ → ℂ) (hz : ∀ p ∈ primesUpTo R, ‖z p‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    localProduct ξ f τ z (diagonal R n) = localModel R ξ f τ n := by
  rw [localModel, Padic.local_decomposition R ξ hprim hq f hf hmul hnon τ z hz n hn, localProduct]
  let g (p : {p : ℕ // p.Prime}) : ℂ :=
    @PadicSpec.localFactor q ξ f τ p.val ⟨p.property⟩ (z p.val) (n : @PadicInt p.val ⟨p.property⟩)
  change (∏ p : PadicSpec.cutoffPrimes R, g p.val) = ∏ p ∈ PadicSpec.cutoffPrimes R, g p
  exact Finset.prod_coe_sort _ g

private theorem conv_at_diagonal {R : ℝ} (ξ : DirichletCharacter ℂ q)
    (hq : ∀ p ∈ q.primeFactors, (p : ℝ) ≤ R)
    (f : ArithmeticSequence) (τ : ℝ) (hf : OneBounded f) {n : ℕ} (hn : 0 < n) :
    localModel R ξ f τ n =
      ∑ d ∈ (padicSmoothPart (diagonal R n)).divisors,
        coefficient R ξ f τ d * padicTerm ξ d (diagonal R n) := by
  rw [(integer_conv R ξ f hf τ).2.2.2.2 n hn, smooth_divisors_lift hn.ne']
  · calc
      _ = ∑ d ∈ n.divisors.filter (· ∈ smoothNumbers R), coefficient R ξ f τ d *
          characterSequence ξ (n/d) := by
        symm
        apply Finset.sum_filter_of_ne
        intro d _ hd
        by_contra! hh
        exact hd (by simp [coefficient, hh])
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hd, hdR⟩ := Finset.mem_filter.mp hd
        have hR : ∀ p ∈ (d*q).primeFactors, (p : ℝ) ≤ R := by
          rw [Nat.primeFactors_mul hdR.1.ne' (NeZero.ne q)]
          exact fun p hp => (Finset.mem_union.mp hp).elim (hdR.2 p) (hq p)
        have he : congruent (d*q) (diagonal R n) n := fun p => map_natCast _ _
        rw [padic_term_eq ξ hdR.1.ne' hR he, term, ite_eq_left (Nat.dvd_of_mem_divisors hd)]
  · intro p
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    exact (valuation_nat p.val.val n).trans (Nat.factorization_def n p.val.property).symm


private theorem product_difference_bounded {ι : Type*}
    (s : Finset ι) (u v : ι → ℂ) (L : ℝ) (hL : 1 ≤ L)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ L) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ L ^ s.card * ∑ i ∈ s, ‖u i - v i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hv' (j) (hj : j ∈ s) := hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have hvprod : ‖∏ j ∈ s, v j‖ ≤ L ^ s.card := by
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hv'
    have hsplit : u i * (∏ j ∈ s, u j) - v i * ∏ j ∈ s, v j =
        u i * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) + (u i - v i) * ∏ j ∈ s, v j := by ring
    rw [hsplit]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (L ^ s.card * ∑ j ∈ s, ‖u j - v j‖) + ‖u i - v i‖ * L ^ s.card :=
        add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans (ih hv'))
          (mul_le_mul_of_nonneg_left hvprod (norm_nonneg _))
      _ = L ^ s.card * (‖u i - v i‖ + ∑ j ∈ s, ‖u j - v j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_right_mono₀ hL (Nat.le_succ _)) (by positivity)

-- A common bound by L gives the telescoping estimate. If a vertex exceeds L,
-- one additional moment of the largest vertex majorizes the entire product.
private theorem cube_product_bound {k : ℕ} (e : Fin k → Bool) (u v : Fin k → ℂ)
    (M : Fin k → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ M i) :
    ‖productTerm e u - productTerm e v‖ ≤
      L ^ k * (∑ i, ‖u i-v i‖) + 2 / L * ∑ i, M i ^ (k+1) := by
  let U (i : Fin k) := if e i then conjugate (u i) else u i
  let V (i : Fin k) := if e i then conjugate (v i) else v i
  have hU (i) : ‖U i‖ = ‖u i‖ := by
    dsimp only [U]
    split_ifs <;> simp [conjugate]
  have hV (i) : ‖V i‖ = ‖v i‖ := by
    dsimp only [V]
    split_ifs <;> simp [conjugate]
  have hUV (i) : ‖U i - V i‖ = ‖u i-v i‖ := by
    dsimp only [U,V]
    split_ifs
    · change ‖star (u i) - star (v i)‖ = _
      rw [← star_sub, norm_star]
    · rfl
  have hM (i) : 0 ≤ M i := (norm_nonneg _).trans (hv i)
  change ‖(∏ i, U i) - ∏ i, V i‖ ≤ _
  by_cases hm : ∀ i, M i ≤ L
  · have hsmall := product_difference_bounded Finset.univ U V L hL
        (fun i => (hU i).trans_le (hu i)) (fun i _ => (hV i).trans_le ((hv i).trans (hm i)))
    rw [Finset.card_univ, Fintype.card_fin] at hsmall
    simp_rw [hUV] at hsmall
    exact hsmall.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => pow_nonneg (hM i) _)))
  · push Not at hm
    obtain ⟨i,hi⟩ := hm
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ M ⟨i,Finset.mem_univ _⟩
    have hL' : 0 < L := by linarith
    have hjL := hi.trans_le (hmax i (Finset.mem_univ i))
    have hu' : ‖∏ i, U i‖ ≤ M j ^ k := by
      rw [norm_prod, ← show (∏ _ : Fin k, M j) = M j^k by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (hU i).trans_le ((hu i).trans (hL.trans hjL.le)))
    have hv' : ‖∏ i, V i‖ ≤ M j ^ k := by
      rw [norm_prod, ← show (∏ _ : Fin k, M j) = M j^k by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i hi => (hV i).trans_le ((hv i).trans (hmax i hi)))
    apply (norm_sub_le _ _).trans
    calc
      _ ≤ 2 * M j ^ k := by linarith
      _ ≤ 2/L * M j ^ (k+1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hL', pow_succ]
        calc
          _ = (2 * M j ^ k) * L := rfl
          _ ≤ (2 * M j ^ k) * M j := mul_le_mul_of_nonneg_left hjL.le (mul_nonneg (by norm_num) (pow_nonneg (hM j) _))
          _ = _ := by ring
      _ ≤ 2/L * ∑ i, M i ^ (k+1) := by
        gcongr
        exact Finset.single_le_sum (fun i _ => pow_nonneg (hM i) _) hj
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem cutoff_moment_over_log_tends_zero (K : ℕ) :
    Tendsto (fun X : ℝ => Real.log (modelCutoff X)^K / modelLog X) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*K : ℝ) 1 (by norm_num)
  apply (h.comp loglog_tendsto).congr'
  filter_upwards [loglog_tendsto.eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hlog
  change (modelLogLog X) ^ (2 * (K : ℝ)) * Real.exp (-1 * modelLogLog X) = _
  rw [neg_one_mul, modelCutoff, Real.log_exp, ← pow_mul, ← Real.rpow_natCast,
    Nat.cast_mul, Nat.cast_ofNat, Real.exp_neg, modelLogLog,
    Real.exp_log (show 0 < modelLog X from zero_lt_one.trans_le hlog), div_eq_mul_inv]

private theorem tail_over_log_tends_zero (k : ℕ) :
    Tendsto (fun X : ℝ => modelLog X ^ k * modelLog X ^ (-((k : ℝ)+1))) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop : Tendsto modelLog atTop atTop)
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX
  have hpos : 0 < modelLog X := zero_lt_one.trans_le hX
  change (modelLog X)⁻¹ = _
  rw [← Real.rpow_natCast, ← Real.rpow_add hpos, show (k : ℝ) + -((k : ℝ)+1) = -1 by ring,
    Real.rpow_neg_one]


private theorem shift_preserves {R : ℝ} (a : ℕ) :
    MeasurePreserving (fun x : PrimeCoordinates R => shift x a)
      (Compatible.primeLaw (PadicSpec.cutoffPrimes R)) (Compatible.primeLaw (PadicSpec.cutoffPrimes R)) := by
  let μ (p : PadicSpec.cutoffPrimes R) := @Compatible.haar p.val.val ⟨p.val.property⟩
  have (p : PadicSpec.cutoffPrimes R) : IsProbabilityMeasure (μ p) :=
    @Compatible.Results.haarProbability p.val.val ⟨p.val.property⟩
  change MeasurePreserving (fun x : PrimeCoordinates R => fun p => x p + diagonal R a p)
    (Measure.pi μ) (Measure.pi μ)
  apply measurePreserving_pi μ μ (f := fun p y => y + diagonal R a p)
  intro p
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  refine ⟨(measurable_id.add_const _), ?_⟩
  simpa only [μ, diagonal, add_comm] using Compatible.Results.haarTranslation p.val.val (a : ℤ_[p.val.val])

private theorem measurable_productTerm {α : Type*} [MeasurableSpace α] {k : ℕ}
    (e : Fin k → Bool) {g : Fin k → α → ℂ} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => productTerm e (fun i => g i x)) := by
  apply Finset.measurable_prod
  intro i _
  by_cases he : e i = true
  · simp only [ite_eq_left he]
    exact Complex.continuous_conj.measurable.comp (hg i)
  · simp only [ite_eq_right he]
    exact hg i

set_option maxHeartbeats 1000000 in
theorem truncation : truncationStatement := by
  intro k ε hε
  obtain ⟨C,hC,K,hm⟩ := moments (k+1)
  obtain ⟨B,hB,ht⟩ := Tail.smooth_tail ((k : ℝ)+1) (by positivity)
  have htend : Tendsto (fun X : ℝ =>
      (4 * B * k) * (modelLog X^k * modelLog X ^ (-((k : ℝ)+1))) +
        (2 * C * k) * (Real.log (modelCutoff X)^K / modelLog X)) atTop (𝓝 0) := by
    simpa using ((tail_over_log_tends_zero k).const_mul (4*B*k)).add
      ((cutoff_moment_over_log_tends_zero K).const_mul (2*C*k))
  filter_upwards [hm, ht, htend.eventually_le_const hε, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hm ht hεX hX hL
  intro q _ ξ hprim hq f hf hmul hnon τ z hz a ha e
  let R := modelCutoff X
  let L := modelLog X
  let μ := Compatible.primeLaw (PadicSpec.cutoffPrimes R)
  let w := tailWeight X
  let T := ∑' d : ℕ, w d / d
  have hw := tailWeight_nonneg X
  have hs : Summable (fun d : ℕ => w d / d) := by simpa only [w, tailWeight_div] using ht.1
  have hT : T ≤ B * L ^ (-((k : ℝ)+1)) := by simpa only [T, w, tailWeight_div] using ht.2
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let M (i : Fin k) (x : PrimeCoordinates R) := padicMajorant (shift x (a i))
  let u (i : Fin k) (x : PrimeCoordinates R) := localProduct ξ f τ z (shift x (a i))
  let v (i : Fin k) (x : PrimeCoordinates R) := padicTruncated X ξ f τ (shift x (a i))
  let E (i : Fin k) (x : PrimeCoordinates R) := ‖u i x - v i x‖
  let P (x : PrimeCoordinates R) := ‖productTerm e (fun i => u i x) - productTerm e (fun i => v i x)‖
  let G (x : PrimeCoordinates R) := L^k * (∑ i, E i x) + 2/L * ∑ i, M i x ^ (k+1)
  have hnorm (i : Fin k) (x : PrimeCoordinates R) : ‖u i x‖ ≤ 1 :=
    local_product_norm ξ f τ hf z hz _
  have hG (x : PrimeCoordinates R) (hx : ∀ i p, shift x (a i) p ≠ 0) : P x ≤ G x :=
    cube_product_bound e _ _ _ L hL (fun i => hnorm i x)
      (fun i => padic_trunc_bounds ξ f τ hf (hx i))
  have hbudget : L^k * (k * (4*T)) + 2/L * (k * (C * Real.log R ^ K)) ≤ ε := by
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hT (by norm_num)) (Nat.cast_nonneg k)) (pow_nonneg hL0 _))
      le_rfl)
    convert hεX using 1
    dsimp [R,L]
    ring
  have hbudgetH : L^k * (k * T) + 2/L * (k * (C * Real.log R ^ K)) ≤ ε := by
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)) (pow_nonneg hL0 _)) le_rfl).trans hbudget
    have hnon : 0 ≤ T := tsum_nonneg fun d => div_nonneg (hw d) (Nat.cast_nonneg _)
    linarith
  constructor
  · have hshift (n : ℕ) (i : Fin k) : shift (diagonal R n) (a i) = diagonal R (n+a i) := by
      funext p
      exact (Nat.cast_add n (a i)).symm
    have hne (n : ℕ) (i : Fin k) (p : PadicSpec.cutoffPrimes R) :
        shift (diagonal R n) (a i) p ≠ 0 := by
      rw [hshift]
      exact Nat.cast_ne_zero.mpr (by have := (ha i).1; omega)
    have hdiag (n : ℕ) : P (diagonal R n) =
        ‖productTerm e (fun i => localModel R ξ f τ (n+a i)) -
          productTerm e (fun i => truncated X ξ f τ (n+a i))‖ := by
      have hu (i) : u i (diagonal R n) = localModel R ξ f τ (n+a i) := by
        dsimp only [u]; rw [hshift]
        exact model_diagonal R ξ f τ hprim hq hf hmul hnon z hz (by have := (ha i).1; omega)
      have hv (i) : v i (diagonal R n) = truncated X ξ f τ (n+a i) := by
        dsimp only [v]; rw [hshift]; exact trunc_diagonal ξ f τ X hq _
      simp only [P, hu, hv]
    have hE (i : Fin k) :
        (∑ n ∈ centers X, E i (diagonal R n)) / X ≤ 4*T := by
      apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _ => ?_)) (by linarith))
        (integer_divisor_average hX (ha i).1 (ha i).2 w hw hs)
      have hn : 0 < n+a i := by have := (ha i).1; omega
      have hconv : u i (diagonal R n) =
          ∑ d ∈ (padicSmoothPart (shift (diagonal R n) (a i))).divisors,
            coefficient R ξ f τ d * padicTerm ξ d (shift (diagonal R n) (a i)) := by
        dsimp only [u]; rw [hshift, model_diagonal R ξ f τ hprim hq hf hmul hnon z hz hn]
        exact conv_at_diagonal ξ hq f τ hf hn
      have hsub : (padicSmoothPart (shift (diagonal R n) (a i))).divisors ⊆ (n+a i).divisors := by
        rw [hshift]
        exact Nat.divisors_subset_of_dvd hn.ne' (smooth_part_diagonal_dvd R hn.ne')
      exact (padic_trunc_error ξ f τ hf (hne n i) hconv).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hw d))
    have hM (i : Fin k) :
        (∑ n ∈ centers X, M i (diagonal R n) ^ (k+1)) / X ≤ C * Real.log R ^ K := by
      simpa only [M,hshift,diagonal_majorant] using (hm (a i) (ha i).1 (ha i).2).1
    change (∑ n ∈ centers X, ‖productTerm e (fun i => localModel R ξ f τ (n+a i)) -
      productTerm e (fun i => truncated X ξ f τ (n+a i))‖) / X ≤ ε
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun n _ => (hdiag n).symm.le.trans (hG _ (hne n)))) (by linarith)).trans ?_
    simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    rw [Finset.sum_comm (s := centers X), Finset.sum_comm (s := centers X), Finset.sum_div, Finset.sum_div]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL0 _))
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2/L))) hbudget
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hE i)
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hM i)
  · have hE (i : Fin k) : Integrable (E i) μ ∧ (∫ x, E i x ∂μ) ≤ T := by
      apply haar_divisor_average (a i) w hw (fun d hd => ite_eq_right (fun h => hd h.1)) hs
      · exact (((local_product_measurable ξ f τ z).comp (shift_measurable (a i))).sub
            ((padic_trunc_measurable ξ f τ X).comp (shift_measurable (a i)))).norm
      · exact fun _ => norm_nonneg _
      filter_upwards [shifted_coordinates_ae_ne_zero R (a i),
        (shift_preserves (R := R) (a i)).quasiMeasurePreserving.ae
          (padic_conv R ξ hprim hq f hf hmul hnon τ z hz)] with x hx hconv
      exact padic_trunc_error ξ f τ hf hx hconv
    have hM (i : Fin k) : Integrable (fun x => M i x ^ (k+1)) μ ∧
        (∫ x, M i x ^ (k+1) ∂μ) ≤ C * Real.log R ^ K :=
      (hm (a i) (ha i).1 (ha i).2).2
    have hGi : Integrable G μ :=
      ((integrable_finsetSum _ (fun i _ => (hE i).1)).const_mul _).add
        ((integrable_finsetSum _ (fun i _ => (hM i).1)).const_mul _)
    have hGa : P ≤ᵐ[μ] G := by
      have he : ∀ᵐ x ∂μ, ∀ i : Fin k, ∀ p, shift x (a i) p ≠ 0 :=
        ae_all_iff.mpr fun i => shifted_coordinates_ae_ne_zero R (a i)
      exact he.mono hG
    have hmP : Measurable P := by
      apply Measurable.norm
      exact (measurable_productTerm e (fun i =>
        (local_product_measurable ξ f τ z).comp (shift_measurable (a i)))).sub
        (measurable_productTerm e (fun i =>
          (padic_trunc_measurable ξ f τ X).comp (shift_measurable (a i))))
    have hPi : Integrable P μ :=
      hGi.mono_nonneg hmP.aestronglyMeasurable (ae_of_all _ fun _ => norm_nonneg _) hGa
    refine (integral_mono_ae hPi hGi hGa).trans ?_
    change (∫ x, G x ∂μ) ≤ ε
    unfold G
    rw [integral_add ((integrable_finsetSum _ (fun i _ => (hE i).1)).const_mul _)
      ((integrable_finsetSum _ (fun i _ => (hM i).1)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => (hE i).1), integral_finsetSum _ (fun i _ => (hM i).1)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL0 _))
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2/L))) hbudgetH
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hE i).2)
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hM i).2)

end
end LocalUniformity.TruncCube
