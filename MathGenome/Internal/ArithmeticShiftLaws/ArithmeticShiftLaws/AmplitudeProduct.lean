import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AmplitudeProduct
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology ArithmeticFunction

namespace ArithmeticShiftLaws.AmplitudeProduct

open ResidueSpecs
open AmplitudeProductSpec (primePowerSummableStatement amplitudeProductStatement
  measurableAmplitudeStatement survivalProbabilityStatement)

noncomputable section

abbrev localFactor := AmplitudeProductSpec.localFactor
abbrev divisorTerm := AmplitudeProductSpec.divisorTerm
abbrev amplitude := AmplitudeProductSpec.amplitude
abbrev localSurvival := AmplitudeProductSpec.localSurvival

private theorem valuationTail (p : Nat.Primes) (k : ℕ) :
    haarValue {z | k ≤ valuationValue p z} = ((p.val : ℝ≥0∞) ^ k)⁻¹ := by
  simpa [translateValue, diagonalValue] using (ResidueLimits.valuationTails p 0 k).2

private theorem measurableTail (p : Nat.Primes) (k : ℕ) :
    MeasurableSet {z | k ≤ valuationValue p z} :=
  ComplexShiftLimits.measurableValuation p (measurableSet_Ici : MeasurableSet (Ici k))

private theorem reciprocalSquares :
    Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ 2)⁻¹) :=
  ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).comp_injective Subtype.val_injective

private theorem ennreal_inv_pow (p : Nat.Primes) (k : ℕ) :
    ENNReal.ofReal (((p.val : ℝ) ^ k)⁻¹) = ((p.val : ℝ≥0∞) ^ k)⁻¹ := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hp k), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]

theorem primePowerSummable : primePowerSummableStatement := by
  classical
  intro J hJ
  let w : Nat.Primes → ℝ := fun p => min 1 ‖J p.val‖
  let B : Nat.Primes → Set profiniteIntValue := fun p => {z | 1 ≤ valuationValue p z}
  let F : Nat.Primes → profiniteIntValue → ℝ≥0∞ :=
    fun p => (B p).indicator fun _ => ENNReal.ofReal (w p)
  have hm (p : Nat.Primes) : Measurable (F p) :=
    measurable_const.indicator (measurableTail p 1)
  have hi : (∫⁻ z, ∑' p, F p z ∂haarValue) ≠ ∞ := by
    rw [lintegral_tsum (fun p => (hm p).aemeasurable)]
    have he (p : Nat.Primes) :
        (∫⁻ z, F p z ∂haarValue) = ENNReal.ofReal (w p / (p.val : ℝ)) := by
      dsimp only [F]
      change (∫⁻ z, (B p).indicator (fun _ => ENNReal.ofReal (w p)) z ∂haarValue) = _
      rw [lintegral_indicator (measurableTail p 1), lintegral_const, Measure.restrict_apply_univ,
        valuationTail, pow_one, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ w p)]
      congr 1
      simpa using (ennreal_inv_pow p 1).symm
    simp_rw [he]
    exact hJ.tsum_ofReal_ne_top
  have hclip := ae_lt_top (Measurable.tsum hm) hi
  have hsq : ∀ᵐ z ∂haarValue, {p : Nat.Primes | 2 ≤ valuationValue p z}.Finite := by
    apply ae_finite_setOfPred_mem (s := fun p : Nat.Primes => {z | 2 ≤ valuationValue p z})
    simpa only [valuationTail, ← ennreal_inv_pow] using reciprocalSquares.tsum_ofReal_ne_top
  filter_upwards [hclip, hsq] with z hz hzsq
  let G : Nat.Primes → ℝ := fun p => if z ∈ B p then w p else 0
  have hG : Summable G := by
    have he (p : Nat.Primes) : F p z = ENNReal.ofReal (G p) := by
      by_cases hb : z ∈ B p <;> simp [F, G, hb]
    simp_rw [he, ENNReal.ofReal] at hz
    have hnn (p : Nat.Primes) : 0 ≤ G p := by dsimp [G,w]; positivity
    simpa only [Real.coe_toNNReal _ (hnn _)] using
      (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne))
  have hbig : {p : Nat.Primes | 1 ≤ valuationValue p z ∧ 1 < ‖J p.val‖}.Finite := by
    have hl := hG.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
    rw [Filter.eventually_cofinite] at hl
    refine hl.subset fun p hp hlt => ?_
    have hb : z ∈ B p := hp.1
    simp [G, hb, w, min_eq_left hp.2.le] at hlt
  refine hG.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  apply (hzsq.union hbig).subset
  intro p hp
  simp only [mem_ofPred_eq, mem_union] at *
  by_contra h
  push Not at h
  by_cases hv : valuationValue p z = 0
  · exact hp (by simp [G,B,hv])
  · have hval : valuationValue p z = 1 := by omega
    have hw : ‖J p.val‖ ≤ 1 := h.2 (by omega)
    exact hp (by simp [G, B, hval, w, min_eq_right hw])

theorem measurableAmplitude : measurableAmplitudeStatement := by
  intro J
  apply Measurable.tsum
  intro d
  exact Measurable.ite
    ((OrdinaryV89.ProfiniteInt.continuous_residue d.val).measurable (measurableSet_singleton 0))
    measurable_const measurable_const

private def fromPositive {R : Type*} [MulZeroOneClass R] (J : ℕ → R) :
    ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else J n, by simp⟩

private theorem fromPositive_mult {R : Type*} [MonoidWithZero R] {J : ℕ → R}
    (hJ : CoreSpec.IsMultiplicative J) : (fromPositive J).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.2
  refine ⟨by simpa [fromPositive] using hJ.1, ?_⟩
  intro m n hm hn h
  simpa [fromPositive, hm, hn, mul_ne_zero hm hn] using hJ.2 m n (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn) h

private theorem primePowersCoprime (e : Nat.Primes → ℕ) {p q : Nat.Primes} (h : p ≠ q) :
    (p.val ^ e p).Coprime (q.val ^ e q) :=
  ((Nat.coprime_primes p.property q.property).2 (fun h' => h (Subtype.ext h'))).pow _ _

private theorem finiteDivisorProduct {R : Type*} [CommSemiring R] (J : ℕ → R)
    (hJ : CoreSpec.IsMultiplicative J) (e : Nat.Primes → ℕ) (s : Finset Nat.Primes) :
    ∑ d ∈ (∏ p ∈ s, p.val ^ e p).divisors, J d =
      ∏ p ∈ s, ∑ j ∈ Finset.range (e p + 1), J (p.val ^ j) := by
  let f := fromPositive J
  let g : ArithmeticFunction R := f * (ArithmeticFunction.zeta : ArithmeticFunction R)
  have hg : g.IsMultiplicative :=
    (fromPositive_mult hJ).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have he (n : ℕ) : g n = ∑ d ∈ n.divisors, J d := by
    change (f * (ArithmeticFunction.zeta : ArithmeticFunction R)) n = _
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    simp [f, fromPositive, (Nat.pos_of_mem_divisors hd).ne']
  rw [← he, hg.map_prod _ _ (fun p _ q _ h => primePowersCoprime e h)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [he, Nat.sum_divisors_prime_pow p.property]

private theorem residueZeroOfDvd (d n : ℕ) [NeZero d] [NeZero n]
    (h : d ∣ n) (z : profiniteIntValue) (hz : residueValue n z = 0) :
    residueValue d z = 0 := by
  rw [← OrdinaryV89.ProfiniteInt.residue_compatible d n h z, hz, map_zero]

private theorem residueZeroPrimeProduct (e : Nat.Primes → ℕ) (s : Finset Nat.Primes)
    (z : profiniteIntValue) :
    letI : NeZero (∏ p ∈ s, p.val ^ e p) :=
      ⟨Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.property.ne_zero⟩
    (∀ p ∈ s, residueValue (p.val ^ e p) z = 0) →
      residueValue (∏ p ∈ s, p.val ^ e p) z = 0 := by
  intro h
  let n := ∏ p ∈ s, p.val ^ e p
  let : NeZero n := ⟨Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.property.ne_zero⟩
  let a := (residueValue n z).val
  rw [← ZMod.natCast_zmod_val (residueValue (∏ p ∈ s, p.val ^ e p) z), ZMod.natCast_eq_zero_iff]
  refine Finset.prod_dvd_of_isRelPrime (fun p _ q _ hpq =>
    Nat.coprime_iff_isRelPrime.1 (primePowersCoprime e hpq)) ?_
  intro p hp
  rw [← ZMod.natCast_eq_zero_iff]
  have hd : p.val ^ e p ∣ n := Finset.dvd_prod_of_mem (fun q => q.val ^ e q) hp
  have hh := OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd z
  rw [← ZMod.natCast_zmod_val (residueValue n z), map_natCast, h p hp] at hh
  exact hh

private theorem finiteValuationDivides (z : profiniteIntValue)
    (hz : ∀ p, extendedValuationValue p z ≠ ⊤) (p : Nat.Primes) (k : ℕ) :
    residueValue (p.val ^ k) z = 0 ↔ k ≤ valuationValue p z := by
  rw [← ComplexShiftLimits.leExtendedValuationIffResidueZero]
  have hn : z p ≠ 0 := fun h => hz p (ComplexShiftLimits.extendedValuationAtZero p z h)
  rw [ComplexShiftLimits.extendedValuationOfNonzero p z hn]
  exact_mod_cast Iff.rfl

private def primeModulus (z : profiniteIntValue) (s : Finset Nat.Primes) : ℕ :=
  ∏ p ∈ s, p.val ^ valuationValue p z

private theorem primeModulus_ne_zero (z : profiniteIntValue) (s : Finset Nat.Primes) :
    primeModulus z s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.property.ne_zero

private theorem primeModulus_zero (z : profiniteIntValue)
    (hz : ∀ p, extendedValuationValue p z ≠ ⊤) (s : Finset Nat.Primes) :
    let : NeZero (primeModulus z s) := ⟨primeModulus_ne_zero z s⟩
    residueValue (primeModulus z s) z = 0 :=
  residueZeroPrimeProduct _ s z fun p _ => (finiteValuationDivides z hz p _).2 le_rfl

private theorem eventually_dvd_primeModulus (z : profiniteIntValue)
    (hz : ∀ p, extendedValuationValue p z ≠ ⊤) (d : ℕ+) (hd : residueValue d.val z = 0) :
    ∀ᶠ s : Finset Nat.Primes in atTop, d.val ∣ primeModulus z s := by
  classical
  let idx (p : d.val.primeFactors) := OrdinaryV89.ProfiniteInt.primeIndex p
  let support := d.val.primeFactors.attach.map
    ⟨idx, fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => r.val) h)⟩
  filter_upwards [eventually_finset_atTop_subset support] with s hs
  have hfactor : d.val = ∏ p ∈ support, p.val ^ d.val.factorization p.val := by
    simp only [support, Finset.prod_map]
    change d.val = ∏ p ∈ d.val.primeFactors.attach, p.val ^ d.val.factorization p.val
    rw [Finset.prod_attach d.val.primeFactors (fun p => p ^ d.val.factorization p)]
    exact Nat.prod_primeFactors_pow_factorization d.ne_zero
  rw [hfactor]
  apply (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hs)
  intro p hp
  apply pow_dvd_pow
  apply (finiteValuationDivides z hz p _).1
  exact residueZeroOfDvd _ d.val
    ((p.property.pow_dvd_iff_le_factorization d.ne_zero).2 le_rfl) z hd

private theorem sumThrough {R : Type*} [AddCommMonoid R] (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 k, f j := by
  have he : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]

private def integralDivisors (z : profiniteIntValue) :=
  {d : ℕ+ | residueValue d.val z = 0}

private def modulusDivisors (z : profiniteIntValue) (s : Finset Nat.Primes) :
    Finset (integralDivisors z) :=
  (primeModulus z s).divisors.preimage (fun d => d.val.val)
    (PNat.coe_injective.comp Subtype.val_injective).injOn

private theorem sumModulusDivisors {R : Type*} [AddCommMonoid R] (J : ℕ → R)
    (z : profiniteIntValue) (hz : ∀ p, extendedValuationValue p z ≠ ⊤)
    (s : Finset Nat.Primes) :
    ∑ d ∈ modulusDivisors z s, J d.val.val =
      ∑ d ∈ (primeModulus z s).divisors, J d := by
  apply Finset.sum_preimage
  intro d hd hn
  exfalso
  let m : ℕ+ := ⟨d, Nat.pos_of_mem_divisors hd⟩
  let : NeZero (primeModulus z s) := ⟨primeModulus_ne_zero z s⟩
  have hm : m ∈ integralDivisors z :=
    residueZeroOfDvd m.val (primeModulus z s) (Nat.dvd_of_mem_divisors hd) z
      (primeModulus_zero z hz s)
  exact hn ⟨⟨m, hm⟩, rfl⟩

private theorem tendsto_modulusDivisors (z : profiniteIntValue)
    (hz : ∀ p, extendedValuationValue p z ≠ ⊤) :
    Tendsto (modulusDivisors z) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  refine (eventually_all_finset t).2 (fun d _ => ?_) |>.mono fun s hs d hd => hs d hd
  filter_upwards [eventually_dvd_primeModulus z hz d.val d.property] with s hs
  exact Finset.mem_preimage.2 (Nat.mem_divisors.2 ⟨hs, primeModulus_ne_zero z s⟩)

set_option maxHeartbeats 500000 in
theorem amplitudeProduct : amplitudeProductStatement := by
  classical
  intro J hJ hT
  filter_upwards [primePowerSummable J hT, ResidueLimits.finiteValuations] with z hs hf
  have hz (p : Nat.Primes) : extendedValuationValue p z ≠ ⊤ := by
    simpa [translateValue, diagonalValue] using hf p 0
  let b (p : Nat.Primes) := ∑ j ∈ Finset.Icc 1 (valuationValue p z), ‖J (p.val ^ j)‖
  let c (p : Nat.Primes) := ∑ j ∈ Finset.Icc 1 (valuationValue p z), J (p.val ^ j)
  have hnorm : CoreSpec.IsMultiplicative (fun n => ‖J n‖) := by
    refine ⟨by simp only [hJ.1, norm_one], fun m n hm hn h => ?_⟩
    simp only [hJ.2 m n hm hn h, norm_mul]
  have hb : Multipliable (fun p => 1 + b p) :=
    Real.multipliable_one_add_of_summable hs
  have hb_sum (s : Finset Nat.Primes) :
      ∑ d ∈ modulusDivisors z s, ‖J d.val.val‖ = ∏ p ∈ s, (1 + b p) := by
    rw [sumModulusDivisors (fun n => ‖J n‖) z hz s, primeModulus, finiteDivisorProduct _ hnorm]
    apply Finset.prod_congr rfl
    intro p _
    rw [sumThrough]
    simp [b, hJ.1]
  have hD : Summable (fun d : integralDivisors z => ‖J d.val.val‖) := by
    refine summable_of_sum_le (c := ∏' p, (1 + b p))
      (fun _ => norm_nonneg _) (fun t => ?_)
    have ht := (tendsto_atTop.1 (tendsto_modulusDivisors z hz)) t
    apply ge_of_tendsto hb.hasProd
    filter_upwards [ht] with s hs'
    rw [← hb_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => norm_nonneg _
  have hcomplex : Summable (fun d : integralDivisors z => J d.val.val) := hD.of_norm
  have heq : (∑' d : integralDivisors z, J d.val.val) = amplitude J z := by
    rw [tsum_subtype (integralDivisors z) (fun d => J d.val)]
    exact tsum_congr fun d => by
      by_cases hd : residueValue d.val z = 0 <;>
        simp [integralDivisors, AmplitudeProductSpec.divisorTerm, hd]
  have hprod : HasProd (fun p => localFactor J p (valuationValue p z)) (amplitude J z) := by
    have hl : Tendsto (fun t : Finset (integralDivisors z) => ∑ d ∈ t, J d.val.val)
        atTop (𝓝 (∑' d : integralDivisors z, J d.val.val)) := hcomplex.hasSum
    have ht := hl.comp (tendsto_modulusDivisors z hz)
    rw [heq] at ht
    refine ht.congr' (Eventually.of_forall fun s => ?_)
    rw [Function.comp_apply, sumModulusDivisors J z hz s, primeModulus, finiteDivisorProduct _ hJ]
    rfl
  refine ⟨?_, hprod, ?_⟩
  · have hh := (summable_subtype_iff_indicator (s := integralDivisors z)
      (f := fun d : ℕ+ => ‖J d.val‖)).1 hD
    refine hh.congr (fun d => ?_)
    by_cases hd : residueValue d.val z = 0 <;>
      simp [AmplitudeProductSpec.divisorTerm, integralDivisors, hd]
  · change amplitude J z ≠ 0 ↔ ∀ p, localFactor J p (valuationValue p z) ≠ 0
    rw [← hprod.tprod_eq]
    refine ⟨fun h p hp => h (tprod_of_exists_eq_zero ⟨p, hp⟩), fun h => ?_⟩
    have hc : Summable (fun p => ‖c p‖) :=
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_sum_le _ _)
    have hlocal (p : Nat.Primes) : localFactor J p (valuationValue p z) = 1 + c p := by
      simp [localFactor, AmplitudeProductSpec.localFactor, sumThrough, hJ.1, c]
    simp_rw [hlocal] at h ⊢
    exact tprod_one_add_ne_zero_of_summable h hc

open private valuation_mass from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

private def live (J : ℕ → ℂ) (p : Nat.Primes) : Set profiniteIntValue :=
  {z | localFactor J p (valuationValue p z) ≠ 0}

private theorem measurableLive (J : ℕ → ℂ) (p : Nat.Primes) : MeasurableSet (live J p) :=
  ComplexShiftLimits.measurableValuation p
    (Set.to_countable {k : ℕ | localFactor J p k ≠ 0}).measurableSet

private theorem valuationMass (p : Nat.Primes) (k : ℕ) :
    haarValue.real {z | valuationValue p z = k} =
      ((p.val : ℝ) ^ k)⁻¹ * (1 - (p.val : ℝ)⁻¹) := by
  have hm := valuation_mass p 0 k
  have he : (fun z => ComplexShiftLimits.ResidueSpec.valuation p
      (ComplexShiftLimits.ResidueSpec.translate 0 z)) = valuationValue p := by
    funext z
    simp [ComplexShiftLimits.ResidueSpec.translate, ComplexShiftLimits.ResidueSpec.diagonal,
      valuationValue]
  rw [he, measureReal_def, Measure.map_apply (ComplexShiftLimits.measurableValuation p)
    (measurableSet_singleton k), ← measureReal_def, inv_pow] at hm
  exact hm

private theorem localSurvival_eq (J : ℕ → ℂ) (p : Nat.Primes) :
    haarValue.real (live J p) = localSurvival J p := by
  classical
  let S : Set ℕ := {k | localFactor J p k ≠ 0}
  have hm := tsum_measure_preimage_singleton (μ := haarValue) (f := valuationValue p)
    S.to_countable (fun k _ => ComplexShiftLimits.measurableValuation p (measurableSet_singleton k))
  change (haarValue (valuationValue p ⁻¹' S)).toReal = _
  rw [← hm, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simp_rw [show ∀ k : S, (haarValue (valuationValue p ⁻¹' {k.val})).toReal =
      ((p.val : ℝ) ^ k.val)⁻¹ * (1 - (p.val : ℝ)⁻¹) from fun k => valuationMass p k]
  rw [tsum_mul_right, tsum_subtype S (fun k => ((p.val : ℝ) ^ k)⁻¹)]
  simp only [S, Set.indicator_apply, mem_ofPred_eq, localSurvival,
    AmplitudeProductSpec.localSurvival, mul_comm]

private theorem loss_bound (J : ℕ → ℂ) (hJ : J 1 = 1) (p : Nat.Primes) :
    1 - localSurvival J p ≤ ((p.val : ℝ) ^ 2)⁻¹ +
      if J p.val = -1 then (p.val : ℝ)⁻¹ else 0 := by
  let B : ℕ → Set profiniteIntValue := fun k => {z | k ≤ valuationValue p z}
  let E : Set profiniteIntValue := if J p.val = -1 then B 1 else ∅
  have hb (k : ℕ) : haarValue.real (B k) = ((p.val : ℝ) ^ k)⁻¹ := by
    rw [measureReal_def, show haarValue (B k) = _ from valuationTail p k, ← ennreal_inv_pow,
      ENNReal.toReal_ofReal (by positivity)]
  have he : haarValue.real E = if J p.val = -1 then (p.val : ℝ)⁻¹ else 0 := by
    by_cases h : J p.val = -1 <;> simp [E, h, hb]
  rw [← localSurvival_eq, ← probReal_compl_eq_one_sub (measurableLive J p), ← hb, ← he]
  refine (measureReal_mono (show (live J p)ᶜ ⊆ B 2 ∪ E from ?_)).trans
    (measureReal_union_le _ _)
  intro z hz
  by_cases ht : 2 ≤ valuationValue p z
  · exact Or.inl ht
  · change ¬ localFactor J p (valuationValue p z) ≠ 0 at hz
    have hv : valuationValue p z = 0 ∨ valuationValue p z = 1 := by omega
    rcases hv with hv | hv
    · simp [hv, localFactor, AmplitudeProductSpec.localFactor, hJ] at hz
    · have hj : J p.val = -1 := by
        simp [hv, localFactor, AmplitudeProductSpec.localFactor, Finset.sum_range_succ, hJ] at hz
        linear_combination hz
      exact Or.inr (by simp [E, hj, B, hv])

private theorem localSurvival_pos (J : ℕ → ℂ) (hJ : J 1 = 1) (p : Nat.Primes) :
    0 < localSurvival J p := by
  rw [← localSurvival_eq]
  have hsub : {z | valuationValue p z = 0} ⊆ live J p := by
    intro z hz
    change valuationValue p z = 0 at hz
    simp [live, hz, localFactor, AmplitudeProductSpec.localFactor, hJ]
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  rw [valuationMass, pow_zero, inv_one, one_mul, sub_pos]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

private theorem liveProduct (J : ℕ → ℂ) :
    HasProd (localSurvival J) (haarValue.real (⋂ p, live J p)) := by
  let A (s : Finset Nat.Primes) := ⋂ p ∈ s, live J p
  have hm (s : Finset Nat.Primes) : MeasurableSet (A s) :=
    MeasurableSet.biInter s.countable_toSet fun p _ => measurableLive J p
  have ha : Antitone A := fun _ _ hst _ hz =>
    mem_iInter₂.mpr fun p hp => mem_iInter₂.mp hz p (hst hp)
  have heq : (⋂ s, A s) = ⋂ p, live J p := by
    ext z
    simp only [A, mem_iInter]
    exact ⟨fun h p => h {p} p (Finset.mem_singleton_self p), fun h _ p _ => h p⟩
  have ht : Tendsto (fun s => haarValue.real (A s)) atTop
      (𝓝 (haarValue.real (⋂ s, A s))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun s => (hm s).nullMeasurableSet) ha
        ⟨∅, measure_ne_top _ _⟩)
  rw [heq] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  have hI : iIndepFun valuationValue haarValue := by
    simpa [ComplexShiftLimits.ResidueSpec.translate, ComplexShiftLimits.ResidueSpec.diagonal]
      using ComplexShiftLimits.ResidueBasics.valuationsIndependent 0
  change (haarValue (⋂ p ∈ s, live J p)).toReal = _
  rw [show haarValue (⋂ p ∈ s, live J p) = ∏ p ∈ s, haarValue (live J p) from
    hI.measure_inter_preimage_eq_mul (sets := fun p => {k : ℕ | localFactor J p k ≠ 0}) s
      (fun _ _ => (Set.to_countable _).measurableSet),
    ENNReal.toReal_prod]
  simp only [← measureReal_def, localSurvival_eq]

theorem survivalProbability : survivalProbabilityStatement := by
  classical
  intro J hJ hT
  refine ⟨?_, ?_⟩
  · rw [(liveProduct J).tprod_eq, measureReal_def, measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [amplitudeProduct J hJ hT] with z hz
    apply propext
    simpa only [mem_ofPred_eq, mem_iInter, live] using hz.2.2
  · let f (p : Nat.Primes) := localSurvival J p - 1
    have hf (p : Nat.Primes) : 1 + f p = localSurvival J p := by dsimp [f]; ring
    have hle (p : Nat.Primes) : localSurvival J p ≤ 1 := by
      rw [← localSurvival_eq]
      exact measureReal_le_one
    have hsmall : Summable (fun p : Nat.Primes => if J p.val = -1 then (p.val : ℝ)⁻¹ else 0) := by
      apply hT.of_nonneg_of_le (fun p => by positivity)
      intro p
      by_cases hp : J p.val = -1
      · simp [hp, one_div]
      · rw [ite_eq_right hp]
        positivity
    have hs : Summable (fun p => ‖f p‖) := by
      apply (reciprocalSquares.add hsmall).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro p
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hle p))]
      simpa [f, neg_sub] using loss_bound J hJ.1 p
    have hnz : (∏' p, localSurvival J p) ≠ 0 := by
      simpa only [hf] using tprod_one_add_ne_zero_of_summable
        (fun p => by rw [hf]; exact (localSurvival_pos J hJ.1 p).ne') hs
    exact lt_of_le_of_ne (tprod_nonneg (fun p => (localSurvival_pos J hJ.1 p).le)) hnz.symm

end
end ArithmeticShiftLaws.AmplitudeProduct
