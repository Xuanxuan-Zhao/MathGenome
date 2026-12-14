import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chars
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData

open scoped BigOperators
open MeasureTheory

namespace LocalUniformity.Padic

noncomputable section

abbrev primeComponents := @PadicSpec.primeComponents
abbrev localCharacter := @PadicSpec.localCharacter
abbrev localCoefficient := @PadicSpec.localCoefficient
abbrev localFactor := @PadicSpec.localFactor
abbrev localCubeIntegrand := @PadicSpec.localCubeIntegrand
abbrev localCubeIntegral := @PadicSpec.localCubeIntegral
abbrev cutoffPrimes := PadicSpec.cutoffPrimes

theorem prime_components : PadicSpec.primeComponentsStatement := by
  intro q _ ξ
  exact Classical.epsilon_spec ((Chars.primePowerFactors q ξ).exists)

private theorem level_one_at_zero_exponent (p e : ℕ)
    (χ : DirichletCharacter ℂ (p ^ e)) (he : e = 0) :
    χ.IsPrimitive ∧ ∀ u, χ u = 1 := by
  subst e
  exact Chars.levelOne χ

private theorem local_character_of_not_mem {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p ∉ q.primeFactors) :
    (localCharacter ξ p).IsPrimitive ∧ ∀ u, localCharacter ξ p u = 1 :=
  level_one_at_zero_exponent p _ _ (by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp)

theorem local_character : PadicSpec.localCharacterStatement := by
  intro q _ ξ hξ p
  refine ⟨?_, fun he => (level_one_at_zero_exponent p _ _ he).2⟩
  by_cases hp : p ∈ q.primeFactors
  · simpa only [PadicSpec.localCharacter, dite_eq_left hp] using
      (prime_components ξ).2.2 hξ ⟨p, hp⟩
  · exact (local_character_of_not_mem ξ hp).1

private theorem value_at_one {f : ArithmeticSequence} (hf : CoprimeMultiplicative f)
    (hnonzero : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) : f 1 = 1 := by
  obtain ⟨n, hn, hne⟩ := hnonzero
  have h := hf n 1 hn Nat.one_pos (Nat.coprime_one_right n)
  rw [mul_one] at h
  exact mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)

private theorem coefficient_zero {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : f 1 = 1) (τ : ℝ) (p : ℕ) :
    PadicSpec.localCoefficient ξ f τ p 0 = 1 := by
  simp [PadicSpec.localCoefficient, hf]

theorem local_coefficient_zero : PadicSpec.localCoefficientZeroStatement := by
  intro q ξ f hf hn
  exact coefficient_zero ξ (value_at_one hf hn)

private theorem twist_norm (τ : ℝ) (n : ℕ) : ‖archimedeanTwist τ n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem coefficient_bound {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : OneBounded f) (τ : ℝ) (p a : ℕ) (hp : p.Prime) :
    ‖localCoefficient ξ f τ p a‖ ≤ 1 := by
  simp only [PadicSpec.localCoefficient, norm_mul, norm_pow, twist_norm, one_pow, mul_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf _ (pow_pos hp.pos _))).trans ?_
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro r hr
  let : NeZero (r ^ q.factorization r) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2).ne_zero⟩
  rw [norm_pow, conjugate, norm_star]
  exact pow_le_one₀ (norm_nonneg _) ((localCharacter ξ r).norm_le_one _)

theorem local_factor_bound : PadicSpec.localFactorBoundStatement := by
  intro q _ ξ f hf τ p hp atZero hz x
  unfold PadicSpec.localFactor
  split_ifs
  · exact hz
  · let : NeZero (p ^ q.factorization p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((localCharacter ξ p).norm_le_one _)).trans
      (coefficient_bound ξ hf τ p _ hp.out)

private theorem valuation_measurable (p : ℕ) [Fact p.Prime] :
    Measurable (fun x : ℤ_[p] => x.valuation) := by
  apply measurable_to_countable'
  intro a
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hEq (x : ℤ_[p]) (hx : x ≠ 0) :
      x.valuation = a ↔ ‖x‖ = (p : ℝ) ^ (-(a : ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hx, zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne', neg_inj, Nat.cast_inj]
  have hset : (fun x : ℤ_[p] => x.valuation) ⁻¹' {a} =
      ({0}ᶜ ∩ (fun x : ℤ_[p] => ‖x‖) ⁻¹' {(p : ℝ) ^ (-(a : ℤ))}) ∪
        (if a = 0 then {0} else ∅) := by
    ext x
    by_cases hx : x = 0
    · subst x
      by_cases ha : a = 0 <;> simp [ha, eq_comm]
    · simp [hx, hEq x hx]
  rw [hset]
  refine ((measurableSet_singleton _).compl.inter
    (continuous_norm.measurable (measurableSet_singleton _))).union ?_
  split_ifs <;> simp

private def unitPart (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] := by
  classical
  exact if hx : x = 0 then 0 else (PadicInt.unitCoeff hx : ℤ_[p])

private theorem unit_part_measurable (p : ℕ) [Fact p.Prime] :
    Measurable (unitPart p) := by
  let : MeasurableSpace ℚ_[p] := borel _
  let : BorelSpace ℚ_[p] := ⟨rfl⟩
  have hval : (fun x : ℤ_[p] => (unitPart p x : ℚ_[p])) =
      fun x : ℤ_[p] => (x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x.valuation : ℤ)) := by
    funext x
    by_cases hx : x = 0
    · simp [unitPart, hx]
    · simp [unitPart, hx]
  have hm : Measurable (fun x : ℤ_[p] => (unitPart p x : ℚ_[p])) := by
    rw [hval]
    have hc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
    exact hc.measurable.mul
      ((measurable_of_countable (fun a : ℕ => (p : ℚ_[p]) ^ (-(a : ℤ)))).comp
        (valuation_measurable p))
  change @Measurable ℤ_[p] ℤ_[p] (borel ℤ_[p]) (borel ℤ_[p]) (unitPart p)
  have h : @Measurable ℤ_[p] ℤ_[p] (borel ℤ_[p])
      ((borel ℚ_[p]).comap Subtype.val) (unitPart p) := hm.subtype_mk
  have hs : (borel ℚ_[p]).comap (fun x : ℤ_[p] => (x : ℚ_[p])) = borel ℤ_[p] :=
    borel_comap.symm
  exact Eq.mp (congrArg (fun m => @Measurable ℤ_[p] ℤ_[p] (borel ℤ_[p]) m
    (unitPart p)) hs) h

theorem local_factor_measurable : PadicSpec.localFactorMeasurableStatement := by
  intro q _ ξ f τ p hp atZero
  classical
  have hchar : Continuous (fun x : ℤ_[p] => localCharacter ξ p
      (Compatible.residue p (q.factorization p) x)) :=
    continuous_of_discreteTopology.comp (Compatible.Results.residue_continuous p _)
  have hCoeff := (measurable_of_countable (localCoefficient ξ f τ p)).comp
    (valuation_measurable p)
  have hProd := hCoeff.mul (hchar.measurable.comp (unit_part_measurable p))
  have hEq : localFactor ξ f τ p atZero = fun x =>
      if x ∈ ({0} : Set ℤ_[p]) then atZero else
        localCoefficient ξ f τ p x.valuation *
          localCharacter ξ p (Compatible.residue p _ (unitPart p x)) := by
    funext x
    by_cases hx : x = 0 <;> simp [PadicSpec.localFactor, unitPart, hx]
  change Measurable (localFactor ξ f τ p atZero)
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton _) measurable_const hProd

theorem local_cube : PadicSpec.localCubeStatement := by
  intro j p hp b hb hbound c
  have hm : Measurable (localCubeIntegrand p b c) := by
    dsimp only [localCubeIntegrand, PadicSpec.localCubeIntegrand]
    apply Finset.measurable_fun_prod
    intro ω _
    have h := hb.comp (measurable_id.add_const ((CubeSpec.position c.1 c.2 ω : ℤ) : ℤ_[p]))
    unfold CubeSpec.conjugateAt
    split_ifs
    · exact h
    · exact continuous_star.measurable.comp h
  have hn (x : ℤ_[p]) : ‖localCubeIntegrand p b c x‖ ≤ 1 := by
    dsimp only [localCubeIntegrand, PadicSpec.localCubeIntegrand]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro ω _
    unfold CubeSpec.conjugateAt
    split_ifs <;> simpa [conjugate] using hbound (x + (CubeSpec.position c.1 c.2 ω : ℤ))
  have hae := ae_of_all (Compatible.haar p) hn
  exact ⟨⟨hm.aestronglyMeasurable, .of_bounded hae⟩,
    by simpa [PadicSpec.localCubeIntegral] using norm_integral_le_of_norm_le_const hae⟩


private theorem twist_mul (τ : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    archimedeanTwist τ (m * n) = archimedeanTwist τ m * archimedeanTwist τ n := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [archimedeanTwist, Nat.cast_mul, Real.log_mul hm' hn', Complex.ofReal_add,
    mul_add, Complex.exp_add]

private theorem twist_pow (τ : ℝ) {p : ℕ} (hp : 0 < p) (a : ℕ) :
    archimedeanTwist τ (p ^ a) = archimedeanTwist τ p ^ a := by
  induction a with
  | zero => simp [archimedeanTwist]
  | succ a ih => rw [pow_succ, twist_mul τ (pow_pos hp _) hp, ih, pow_succ]

private theorem twist_cancel (τ : ℝ) (n : ℕ) :
    archimedeanTwist τ n * archimedeanTwist (-τ) n = 1 := by
  rw [archimedeanTwist, archimedeanTwist, ← Complex.exp_add]
  simp

private theorem valuation_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n : ℤ_[p]).valuation = padicValNat p n := by
  exact_mod_cast (show ((n : ℤ_[p]) : ℚ_[p]).valuation = (padicValNat p n : ℤ) by
    rw [PadicInt.coe_natCast, _root_.Padic.valuation_natCast])

private theorem unit_coeff_mul {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (PadicInt.unitCoeff (mul_ne_zero hx hy) : ℤ_[p]) =
      (PadicInt.unitCoeff hx : ℤ_[p]) * (PadicInt.unitCoeff hy : ℤ_[p]) := by
  apply Subtype.coe_injective
  change (PadicInt.unitCoeff (mul_ne_zero hx hy) : ℚ_[p]) =
    (((PadicInt.unitCoeff hx : ℤ_[p]) * (PadicInt.unitCoeff hy : ℤ_[p]) : ℤ_[p]) : ℚ_[p])
  simp only [PadicInt.coe_mul, PadicInt.unitCoeff_coe, PadicInt.valuation_mul hx hy, Nat.cast_add,
    neg_add, zpow_add₀ (NeZero.ne (p : ℚ_[p]))]
  ring

private theorem local_factor_multiplicative {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : f 1 = 1) (τ : ℝ)
    (r : ℕ) [hr : Fact r.Prime] (v : ℂ) :
    CoprimeMultiplicative (fun n : ℕ => localFactor ξ f τ r v (n : ℤ_[r])) := by
  intro m n hm hn hmn
  have hm0 : (m : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Nat.cast_mul]
  simp only [localFactor, PadicSpec.localFactor, dite_eq_right (mul_ne_zero hm0 hn0),
    dite_eq_right hm0, dite_eq_right hn0, PadicInt.valuation_mul hm0 hn0,
    unit_coeff_mul hm0 hn0, map_mul]
  rw [mul_mul_mul_comm]
  congr 1
  rcases em (r ∣ m) with hd | hd
  · have hnd : ¬ r ∣ n := fun hn' => hr.out.not_dvd_one (by
      have hg := Nat.dvd_gcd hd hn'
      rwa [hmn.gcd_eq_one] at hg)
    rw [valuation_nat r n, padicValNat.eq_zero_of_not_dvd hnd, add_zero,
      coefficient_zero ξ hf, mul_one]
  · rw [valuation_nat r m, padicValNat.eq_zero_of_not_dvd hd, zero_add,
      coefficient_zero ξ hf, one_mul]

private theorem local_factor_prime_power {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : f 1 = 1) (τ : ℝ) (r : ℕ) [Fact r.Prime]
    (v : ℂ) (p a : ℕ) [hp : Fact p.Prime] :
    localFactor ξ f τ r v ((p ^ a : ℕ) : ℤ_[r]) =
      if r = p then localCoefficient ξ f τ p a
      else localCharacter ξ r (p : ZMod (r ^ q.factorization r)) ^ a := by
  classical
  have h0 : ((p ^ a : ℕ) : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)
  simp only [localFactor, PadicSpec.localFactor, dite_eq_right h0]
  split_ifs with h
  · subst r
    have hval : ((p ^ a : ℕ) : ℤ_[p]).valuation = a := by
      rw [valuation_nat, padicValNat.prime_pow]
    have hu : (PadicInt.unitCoeff h0 : ℤ_[p]) = 1 := by
      have hs := PadicInt.unitCoeff_spec h0
      rw [hval] at hs
      have hcast : ((p ^ a : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ a := Nat.cast_pow p a
      exact mul_right_cancel₀ (pow_ne_zero _ (NeZero.ne (p : ℤ_[p])))
        (hs.symm.trans (hcast.trans (one_mul _).symm))
    rw [hval, hu, map_one, map_one, mul_one]
  · have hval : ((p ^ a : ℕ) : ℤ_[r]).valuation = 0 := by
      rw [valuation_nat, padicValNat_prime_prime_pow a h]
    have hu : (PadicInt.unitCoeff h0 : ℤ_[r]) = ((p ^ a : ℕ) : ℤ_[r]) := by
      have hs := PadicInt.unitCoeff_spec h0
      rw [hval, pow_zero, mul_one] at hs
      exact hs.symm
    rw [hval, coefficient_zero ξ hf, one_mul, hu, map_natCast, Nat.cast_pow, map_pow]

private theorem local_factor_one {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {f : ArithmeticSequence} (hf : f 1 = 1) (τ : ℝ) (r : ℕ) [hr : Fact r.Prime]
    (v : ℂ) : localFactor ξ f τ r v (1 : ℤ_[r]) = 1 := by
  simpa [coefficient_zero ξ hf] using
    local_factor_prime_power ξ hf τ r v r 0


private theorem character_product {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n.Coprime q) :
    characterSequence ξ n =
      ∏ r ∈ q.primeFactors, localCharacter ξ r (n : ZMod (r ^ q.factorization r)) := by
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime n hn
  have hu : (u : ZMod q) = (n : ZMod q) := ZMod.coe_unitOfCoprime n hn
  rw [characterSequence, ← hu, (prime_components ξ).1 u]
  calc
    _ = ∏ r : q.primeFactors, localCharacter ξ r.val (n : ZMod (r.val ^ q.factorization r.val)) := by
      apply Finset.prod_congr rfl
      intro r _
      have hr := r.property
      change PadicSpec.primeComponents ξ r _ = PadicSpec.localCharacter ξ r.val _
      rw [PadicSpec.localCharacter, dite_eq_left hr, ZMod.unitsMap_val, hu,
        ZMod.cast_natCast (Nat.ordProj_dvd q r.val)]
    _ = _ := Finset.prod_coe_sort q.primeFactors
      (fun r : ℕ => localCharacter ξ r (n : ZMod (r ^ q.factorization r)))

private theorem local_character_norm {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {p r : ℕ} (hp : p.Prime) (hr : r ∈ q.primeFactors.erase p) :
    ‖localCharacter ξ r (p : ZMod (r ^ q.factorization r))‖ = 1 := by
  obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have he : 0 < q.factorization r := by
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero] using hr
  have hu : IsUnit (p : ZMod (r ^ q.factorization r)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hrp he).mpr
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hrp hp).mp hd))
  simpa only [hu.unit_spec] using (localCharacter ξ r).unit_norm_eq_one hu.unit

private theorem prod_cutoff (R : ℝ) (g : ℕ → ℂ) :
    (∏ p ∈ cutoffPrimes R, g p.val) = ∏ p ∈ primesUpTo R, g p := by
  simp only [cutoffPrimes, PadicSpec.cutoffPrimes, Finset.prod_map]
  change (∏ p ∈ (primesUpTo R).attach, g p.val) = _
  exact Finset.prod_attach _ _

private theorem prime_power_product (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (hq : ∀ p ∈ q.primeFactors, (p : ℝ) ≤ R) {f : ArithmeticSequence} (hf : f 1 = 1)
    (τ : ℝ) (atZero : ℕ → ℂ) (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    modelSequence R f ξ τ (p ^ a) * archimedeanTwist (-τ) (p ^ a) =
      ∏ r ∈ cutoffPrimes R, (let : Fact r.val.Prime := ⟨r.property⟩
        localFactor ξ f τ r.val (atZero r) ((p ^ a : ℕ) : ℤ_[r.val])) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let z := localCoefficient ξ f τ p a
  let χ (r : ℕ) := localCharacter ξ r (p : ZMod (r ^ q.factorization r))
  have hsubset : q.primeFactors ⊆ primesUpTo R :=
    fun r hr => (mem_primesUpTo R r).mpr ⟨Nat.prime_of_mem_primeFactors hr, hq r hr⟩
  have hprod :
      (∏ r ∈ cutoffPrimes R, (let : Fact r.val.Prime := ⟨r.property⟩
        localFactor ξ f τ r.val (atZero r) ((p ^ a : ℕ) : ℤ_[r.val]))) =
      (if p ∈ primesUpTo R then z else 1) * ∏ r ∈ q.primeFactors.erase p, χ r ^ a := by
    calc
      _ = ∏ r ∈ cutoffPrimes R,
          ((if r.val = p then z else 1) * (if r.val = p then 1 else χ r.val ^ a)) := by
        apply Finset.prod_congr rfl
        intro r _
        let : Fact r.val.Prime := ⟨r.property⟩
        rw [local_factor_prime_power ξ hf τ r.val (atZero r) p a]
        split_ifs <;> simp [z, χ]
      _ = _ := by
        rw [prod_cutoff R (fun r => (if r = p then z else 1) * (if r = p then 1 else χ r ^ a)),
          Finset.prod_mul_distrib]
        have hfirst :
            (∏ r ∈ primesUpTo R, if r = p then z else 1) =
              if p ∈ primesUpTo R then z else 1 := by
          simp
        rw [hfirst]
        congr 1
        have herase : q.primeFactors.erase p = q.primeFactors.filter (fun r => r ≠ p) := by
          ext r
          simp [and_comm]
        rw [herase, Finset.prod_filter]
        refine (Finset.prod_subset hsubset ?_).symm.trans (Finset.prod_congr rfl ?_)
        · intro r _ hr
          simp [(local_character_of_not_mem ξ hr).2, χ]
        · intro r _
          by_cases h : r = p <;> simp [h]
  have hmodel : modelSequence R f ξ τ (p ^ a) = _ := ModelData.model_prime_pow R f ξ τ p a hp ha
  rw [hmodel, twist_pow (-τ) hp.pos, hprod]
  by_cases hR : (p : ℝ) ≤ R
  · have hmem := (mem_primesUpTo R p).mpr ⟨hp, hR⟩
    rw [ite_eq_left hR, ite_eq_left hmem]
    change f (p ^ a) * archimedeanTwist (-τ) p ^ a =
      (f (p ^ a) * archimedeanTwist (-τ) p ^ a *
        ∏ r ∈ q.primeFactors.erase p, conjugate (χ r) ^ a) *
        ∏ r ∈ q.primeFactors.erase p, χ r ^ a
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hcancel : ∀ r ∈ q.primeFactors.erase p, conjugate (χ r) ^ a * χ r ^ a = 1 := by
      intro r hr
      rw [← mul_pow]
      have hnorm : ‖χ r‖ = 1 := local_character_norm ξ hp hr
      simp [conjugate, Complex.conj_mul', hnorm]
    simp [Finset.prod_eq_one hcancel]
  · have hmem : p ∉ primesUpTo R := fun h => hR ((mem_primesUpTo R p).mp h).2
    have hqmem : p ∉ q.primeFactors := fun h => hmem (hsubset h)
    have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun hd =>
      hqmem ((Nat.mem_primeFactors).mpr ⟨hp, hd, NeZero.ne q⟩))
    rw [ite_eq_right hR, ite_eq_right hmem, one_mul, Finset.erase_eq_of_notMem hqmem,
      characterTwist, ← mul_pow, mul_assoc, twist_cancel, mul_one,
      character_product ξ p hcop, Finset.prod_pow]

theorem local_decomposition : PadicSpec.localDecompositionStatement := by
  intro R q _ ξ _ hq f _ hf hn τ atZero _ n
  have hf1 := value_at_one hf hn
  let F (n : ℕ) := modelSequence R f ξ τ n * archimedeanTwist (-τ) n
  let G (n : ℕ) := ∏ r ∈ cutoffPrimes R, (let : Fact r.val.Prime := ⟨r.property⟩
    localFactor ξ f τ r.val (atZero r) (n : ℤ_[r.val]))
  change 0 < n → F n = G n
  have hF : CoprimeMultiplicative F := by
    intro m n hm hn hcop
    dsimp only [F]
    have hmodel : modelSequence R f ξ τ (m * n) = _ :=
      ModelData.model_multiplicative R f ξ τ m n hm hn hcop
    rw [hmodel, twist_mul (-τ) hm hn,
      mul_mul_mul_comm]
  have hG : CoprimeMultiplicative G := by
    intro m n hm hn hcop
    dsimp only [G]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    let : Fact r.val.Prime := ⟨r.property⟩
    exact local_factor_multiplicative ξ hf1 τ r.val (atZero r) m n hm hn hcop
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    intro _
    have hG1 : G 1 = 1 := by
      apply Finset.prod_eq_one
      intro r _
      let : Fact r.val.Prime := ⟨r.property⟩
      simpa only [Nat.cast_one] using local_factor_one ξ hf1 τ r.val (atZero r)
    have hmodel : modelSequence R f ξ τ 1 = 1 := ModelData.model_one R f ξ τ
    simp [F, hmodel, archimedeanTwist, hG1]
  | prime_pow p a hp ha =>
    intro _
    exact prime_power_product R ξ hq hf1 τ atZero p a hp ha
  | coprime m n hm hn hcop ihm ihn =>
    intro _
    have hm0 := Nat.zero_lt_of_lt hm
    have hn0 := Nat.zero_lt_of_lt hn
    rw [hF m n hm0 hn0 hcop, hG m n hm0 hn0 hcop, ihm hm0, ihn hn0]

end
end LocalUniformity.Padic
