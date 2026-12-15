import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMass
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCentre
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace OrdinaryV89.AffineMass

open AffineCentre
open AffineMassSpec

noncomputable section

local notation "μ" => ProfiniteInt.haar

private theorem primeProduct_injective : Function.Injective primeProduct := by
  intro S T h
  ext p
  rw [← prime_dvd_primeProduct, ← prime_dvd_primeProduct, h]

private theorem factorization_primeProduct (S : Finset Nat.Primes) (p : Nat.Primes) :
    (primeProduct S : ℕ).factorization p.val = if p ∈ S then 1 else 0 := by
  classical
  change (∏ q ∈ S, q.val).factorization p.val = _
  rw [Nat.factorization_prod_apply (fun q _ => q.property.ne_zero)]
  trans ∑ q ∈ S, if q = p then 1 else 0
  · apply Finset.sum_congr rfl
    intro q _
    rw [Nat.Prime.factorization q.property, Finsupp.single_apply]
    by_cases h : q = p
    · subst q; simp
    · have hv : q.val ≠ p.val := fun hv => h (Subtype.ext hv)
      rw [ite_eq_right h, ite_eq_right hv]
  · simp

private theorem valuation_cast_mul (e : ℕ+) (z : ProfiniteInt) (p : Nat.Primes) :
    CodingWeightSpec.valuation p (((e : ℕ) : ProfiniteInt) * z) =
      ((e : ℕ).factorization p.val : WithTop ℤ) + CodingWeightSpec.valuation p z := by
  change Padic.addValuation (((e : ℕ) : ℚ_[p.val]) * (z p).val) = _
  rw [Padic.addValuation.map_mul, Padic.addValuation.apply (Nat.cast_ne_zero.mpr e.ne_zero),
    Padic.valuation_natCast, ← Nat.factorization_def _ p.property]
  rfl

private theorem valuation_ge_iff_residue (p : Nat.Primes) (n : ℕ) (z : ProfiniteInt) :
    (n : WithTop ℤ) ≤ CodingWeightSpec.valuation p z ↔
      LocalUniformity.Compatible.residue p.val n (z p) = 0 := by
  change (n : WithTop ℤ) ≤ Padic.addValuation ((z p : PrimeIntegers p) : ℚ_[p.val]) ↔
    z p ∈ RingHom.ker (PadicInt.toZModPow n)
  rw [PadicInt.ker_toZModPow]
  by_cases hz : z p = 0
  · rw [hz]
    simp [Padic.addValuation.map_zero]
  have hz' : ((z p : PrimeIntegers p) : ℚ_[p.val]) ≠ 0 := by simpa using hz
  rw [Padic.addValuation.apply hz', PadicInt.valuation_coe,
    PadicInt.mem_span_pow_iff_le_valuation _ hz]
  exact_mod_cast (Iff.rfl : n ≤ (z p).valuation ↔ n ≤ (z p).valuation)

private theorem divides_congr {P : Finset Nat.Primes} {e : ℕ+}
    (he : ∀ p : Nat.Primes, p.val ∣ (e : ℕ) → p ∈ P) {z t : ProfiniteInt}
    (h : ∀ p ∈ P, CodingWeightSpec.valuation p z = CodingWeightSpec.valuation p t) :
    ProfiniteInt.Divides (e : ℕ) z ↔ ProfiniteInt.Divides (e : ℕ) t := by
  have key (z : ProfiniteInt) : ProfiniteInt.Divides (e : ℕ) z ↔
      ∀ p : (e : ℕ).primeFactors,
        ((e : ℕ).factorization p.val : WithTop ℤ) ≤
          CodingWeightSpec.valuation (ProfiniteInt.primeIndex p) z := by
    unfold ProfiniteInt.Divides
    rw [← (ProfiniteInt.crt (e : ℕ)).injective.eq_iff, map_zero, funext_iff]
    simp only [Pi.zero_apply]
    exact forall_congr' fun p => by
      rw [ProfiniteInt.crt_apply, ProfiniteInt.residue_primePower]
      exact (valuation_ge_iff_residue _ _ _).symm
  rw [key, key]
  exact forall_congr' fun p => by
    rw [h _ (he _ (Nat.dvd_of_mem_primeFactors p.property))]

private theorem quotient_valuation_congr (e : ℕ+) {z t : ProfiniteInt}
    (hz : ProfiniteInt.Divides (e : ℕ) z) (ht : ProfiniteInt.Divides (e : ℕ) t)
    (p : Nat.Primes) (h : CodingWeightSpec.valuation p z = CodingWeightSpec.valuation p t) :
    CodingWeightSpec.valuation p (CodingWeightSpec.quotient e z) =
      CodingWeightSpec.valuation p (CodingWeightSpec.quotient e t) := by
  rw [← CodingWeight.mul_quotient e z hz, ← CodingWeight.mul_quotient e t ht,
    valuation_cast_mul, valuation_cast_mul] at h
  exact (WithTop.add_left_cancel (by simp) h)

theorem eligibility : eligibilityStatement := by
  classical
  intro P K b T₀
  dsimp only
  constructor
  · intro e
    by_cases he : e ∈ divisorSet P K T₀
    · simp only [AffineCentreSpec.eligibleDivisors, Finset.mem_filter, he, true_and]
      exact
        (ProfiniteInt.isClopen_residue_fiber (e : ℕ) 0).1.measurableSet.inter
          (((cutoff P b).measurable.comp (CodingWeight.measurable_quotient e))
            (measurableSet_singleton (1 : ℝ)))
    · simp [AffineCentreSpec.eligibleDivisors, he]
  · intro z t h
    ext e
    simp only [AffineCentreSpec.eligibleDivisors, Finset.mem_filter]
    refine and_congr_right fun he => ?_
    have hdiv := divides_congr (P := P) (e := e) (fun p hp => by
      obtain ⟨_, S, hS, _, rfl⟩ := (mem_divisorSet P K T₀ e).mp he
      exact hS ((prime_dvd_primeProduct p S).mp hp)) h
    constructor
    · rintro ⟨hz, hc⟩
      have ht := hdiv.mp hz
      exact ⟨ht, ((cutoff P b).dependsOn _ _ (fun p hp =>
        quotient_valuation_congr e hz ht p (h p hp))) ▸ hc⟩
    · rintro ⟨ht, hc⟩
      have hz := hdiv.mpr ht
      exact ⟨hz, ((cutoff P b).dependsOn _ _ (fun p hp =>
        quotient_valuation_congr e ht hz p (h p hp).symm)) ▸ hc⟩

private theorem eligible_subsets {P : Finset Nat.Primes} {K b : ℕ} {T₀ : ℝ}
    {z : ProfiniteInt} {e : ℕ+}
    (he : e ∈ eligibleDivisors (divisorSet P K T₀) P b z) :
    ∃ S ∈ (dividingPrimes P z).powersetCard K, primeProduct S = e ∧
      divisibilityCount P z ≤ K + b := by
  classical
  simp only [eligibleDivisors, AffineCentreSpec.eligibleDivisors, Finset.mem_filter] at he
  obtain ⟨_, S, hS, hK, rfl⟩ := (mem_divisorSet P K T₀ e).mp he.1
  let x := CodingWeightSpec.quotient (primeProduct S) z
  have hzx : ((primeProduct S : ℕ) : ProfiniteInt) * x = z :=
    CodingWeight.mul_quotient _ _ he.2.1
  have hx : divisibilityCount P x ≤ b := by
    by_contra hn
    simpa [AffineCentreSpec.cutoff, x, hn] using he.2.2
  have hv (p : Nat.Primes) : CodingWeightSpec.valuation p z =
      ((if p ∈ S then 1 else 0 : ℕ) : WithTop ℤ) + CodingWeightSpec.valuation p x := by
    rw [← hzx, valuation_cast_mul, factorization_primeProduct]
  have hsub : S ⊆ dividingPrimes P z := by
    intro p hp
    simp only [dividingPrimes, AffineCentreSpec.dividingPrimes, Finset.mem_filter]
    refine ⟨hS hp, ?_⟩
    rw [hv, ite_eq_left hp]
    exact le_add_of_nonneg_right (show 0 ≤ CodingWeightSpec.valuation p x from
      (valuation_ge_iff_residue p 0 x).mpr (show LocalUniformity.Compatible.residue p.val 0 (x p) = 0 from by
        let : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _))
  have hcover : dividingPrimes P z ⊆ S ∪ dividingPrimes P x := by
    intro p hp
    by_cases hs : p ∈ S
    · exact Finset.mem_union_left _ hs
    · apply Finset.mem_union_right
      simp only [dividingPrimes, AffineCentreSpec.dividingPrimes, Finset.mem_filter] at hp ⊢
      simpa [hv, hs] using hp
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨hsub, hK⟩, rfl, ?_⟩
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (by rw [hK]; exact Nat.add_le_add_left hx K))

theorem centreCap : centreCapStatement := by
  classical
  intro P K b T₀
  dsimp only
  intro z
  let E := divisorSet P K T₀
  let C := eligibleDivisors E P b z
  have hν : 0 < C.card → divisibilityCount P z ≤ K + b := fun h =>
    let ⟨_, he⟩ := Finset.card_pos.mp h
    let ⟨_, _, _, hn⟩ := eligible_subsets he
    hn
  have hcount : C.card ≤ (K + b).choose K := by
    by_cases hc : 0 < C.card
    · have hsub : C ⊆ ((dividingPrimes P z).powersetCard K).image primeProduct := by
        intro e he
        obtain ⟨S, hS, hprod, _⟩ := eligible_subsets he
        exact Finset.mem_image.mpr ⟨S, hS, hprod⟩
      calc
        _ ≤ (((dividingPrimes P z).powersetCard K).image primeProduct).card :=
          Finset.card_le_card hsub
        _ ≤ ((dividingPrimes P z).powersetCard K).card := Finset.card_image_le
        _ = (divisibilityCount P z).choose K := Finset.card_powersetCard _ _
        _ ≤ _ := Nat.choose_le_choose K (hν hc)
    · exact (Nat.eq_zero_of_not_pos hc).symm ▸ Nat.zero_le _
  refine ⟨hν, hcount, ?_⟩
  have hm : 0 ≤ reciprocalMass E := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨div_nonneg (by positivity) hm, ?_⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcount) hm).trans (le_max_right _ _)

theorem weightIntegral : weightIntegralStatement := by
  intro P K b T₀ hm
  dsimp only
  have hs := divisorLaw_support _ hm
  have heq := funext (centreWeight_eq_weight _ hm P b)
  refine ⟨hs, divisorLaw_usesPrimes _ _ _ hm, ?_, ?_, heq, ?_⟩
  · intro e he
    rw [divisorLaw_mass, ite_eq_left he]
  · exact (congrArg (fun S => ∑ e ∈ S, (divisorLaw _ hm).mass e) hs) ▸
      (divisorLaw _ hm).total
  · simp_rw [centreWeight_eq_weight _ hm P b]
    exact (CodingBounds.integral_weight _ _).1


private theorem reciprocalSum_eq_interval (lam Y : ℝ) :
    reciprocalSum (primeWindow lam Y) =
      ∑ p ∈ LocalUniformity.primesUpTo (Y ^ windowExponent lam) \
        LocalUniformity.primesUpTo Y, (p : ℝ)⁻¹ := by
  classical
  unfold reciprocalSum AffineCentreSpec.reciprocalSum
  apply Finset.sum_bij (fun p _ => p.val)
  · intro p hp
    obtain ⟨hy, hupper⟩ := (mem_primeWindow lam Y p).mp hp
    exact Finset.mem_sdiff.mpr ⟨(LocalUniformity.mem_primesUpTo _ _).mpr ⟨p.property, hupper⟩,
      fun h => hy.not_ge ((LocalUniformity.mem_primesUpTo _ _).mp h).2⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpp, hpu⟩ := (LocalUniformity.mem_primesUpTo _ _).mp hu
    refine ⟨⟨p, hpp⟩, (mem_primeWindow lam Y ⟨p, hpp⟩).mpr ⟨?_, hpu⟩, rfl⟩
    exact lt_of_not_ge fun h => hl ((LocalUniformity.mem_primesUpTo _ _).mpr ⟨hpp, h⟩)
  · intros
    rfl

theorem reciprocalLimit : reciprocalLimitStatement := by
  intro lam hlam
  obtain ⟨C, hC, h⟩ := PrimeCounts.reciprocalPrimeInterval
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb : Tendsto (fun Y : ℝ => C / Real.log Y) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with Y hY
  have hY₀ : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hA : 1 ≤ windowExponent lam := by
    simpa [windowExponent, AffineCentreSpec.windowExponent] using Real.exp_le_exp.mpr hlam.le
  have hpow : Y ≤ Y ^ windowExponent lam := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) hA
  have hformula : Real.log (Real.log (Y ^ windowExponent lam) / Real.log Y) = lam := by
    rw [Real.log_rpow hY₀, mul_div_cancel_right₀ _ hlog.ne']
    exact Real.log_exp _
  simpa only [reciprocalSum_eq_interval, Real.dist_eq, hformula] using h Y _ hY hpow

private def primeIndicator (p : Nat.Primes) (x : PrimeIntegers p) : ℝ :=
  if ‖x‖ ≤ (p.val : ℝ) ^ (-(1 : ℤ)) then 1 else 0

private theorem measurable_primeIndicator (p : Nat.Primes) : Measurable (primeIndicator p) :=
  Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const measurable_const

private def indicator (p : Nat.Primes) (z : ProfiniteInt) : ℝ := primeIndicator p (z p)

private theorem indicator_eq (p : Nat.Primes) (z : ProfiniteInt) :
    indicator p z = if 1 ≤ CodingWeightSpec.valuation p z then 1 else 0 := by
  unfold indicator primeIndicator
  have h : 1 ≤ CodingWeightSpec.valuation p z ↔ ‖z p‖ ≤ (p.val : ℝ) ^ (-(1 : ℤ)) := by
    rw [AffineCentreSpec.valuation_ge_one_iff_local]
    change z p ∈ RingHom.ker (PadicInt.toZModPow 1) ↔ _
    rw [PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).symm
  exact if_congr h.symm rfl rfl

private theorem indicator_memLp (p : Nat.Primes) : MemLp (indicator p) 2 μ :=
  MemLp.of_bound ((measurable_primeIndicator p).comp (measurable_pi_apply p)).aestronglyMeasurable
    1 (Eventually.of_forall fun z => by rw [indicator_eq]; split <;> simp)

private theorem integral_indicator (p : Nat.Primes) :
    ∫ z, indicator p z ∂μ = (p.val : ℝ)⁻¹ := by
  classical
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let D : Set ProfiniteInt := {z | ProfiniteInt.Divides p.val z}
  have hd : MeasurableSet D := (ProfiniteInt.isClopen_residue_fiber p.val 0).1.measurableSet
  have heq : indicator p = D.indicator 1 := by
    funext z
    rw [indicator_eq]
    have h := mem_dividingPrimes {p} z p
    simp only [dividingPrimes, AffineCentreSpec.dividingPrimes, Finset.mem_filter,
      Finset.mem_singleton, true_and] at h
    exact if_congr h rfl rfl
  rw [heq, integral_indicator_one hd, measureReal_def]
  change (μ {z | ProfiniteInt.residue p.val z = 0}).toReal = _
  rw [ProfiniteInt.haar_residue_mass]
  simp

private theorem count_eq_sum (P : Finset Nat.Primes) :
    (fun z => (divisibilityCount P z : ℝ)) = ∑ p ∈ P, indicator p := by
  classical
  funext z
  simp [Finset.sum_apply, indicator_eq, divisibilityCount, AffineCentreSpec.divisibilityCount,
    AffineCentreSpec.dividingPrimes]

private theorem count_memLp (P : Finset Nat.Primes) :
    MemLp (fun z => (divisibilityCount P z : ℝ)) 2 μ := by
  rw [count_eq_sum]
  exact memLp_finsetSum' _ fun p _ => indicator_memLp p

theorem countMoments : countMomentsStatement := by
  intro P
  have hind : iIndepFun indicator μ :=
    iIndepFun_infinitePi (X := primeIndicator) measurable_primeIndicator
  change (∫ z, (divisibilityCount P z : ℝ) ∂μ) = _ ∧
    variance (fun z => (divisibilityCount P z : ℝ)) μ ≤ _
  rw [count_eq_sum]
  constructor
  · rw [show (∑ p ∈ P, indicator p) = (fun z => ∑ p ∈ P, indicator p z) from
      funext (fun z => Finset.sum_apply z _ _)]
    rw [integral_finsetSum _ fun p _ => (indicator_memLp p).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun p _ => integral_indicator p
  · rw [IndepFun.variance_sum (fun p _ => indicator_memLp p)
      (fun _ _ _ _ hpq => hind.indepFun hpq)]
    apply Finset.sum_le_sum
    intro p _
    apply (variance_le_expectation_sq (indicator_memLp p).aestronglyMeasurable).trans
    have h : indicator p ^ 2 = indicator p := by
      funext z
      simp only [Pi.pow_apply, indicator_eq]
      split <;> simp
    rw [h, integral_indicator]

theorem twoTails : twoTailsStatement := by
  intro η hη hηsmall
  refine ⟨20 + 100 / η, by linarith [show 0 ≤ 100 / η by positivity], ?_⟩
  intro lam hlam
  have hbig : 100 / η < lam := by linarith
  have hlam20 : 20 ≤ lam := by linarith [show 0 ≤ 100 / η by positivity]
  have hlampos : 0 < lam := by linarith
  have hnear := (Metric.tendsto_nhds.mp (reciprocalLimit lam hlampos)) (lam / 4) (by positivity)
  filter_upwards [hnear] with Y hY
  dsimp only
  let P := primeWindow lam Y
  let b := cutoffCount lam
  let X : ProfiniteInt → ℝ := fun z => divisibilityCount P z
  let σ := reciprocalSum P
  have hmean : (∫ z, X z ∂μ) = σ := (countMoments P).1
  have hv : variance X μ ≤ σ := (countMoments P).2
  have hσ : |σ - lam| < lam / 4 := by simpa [σ, P, Real.dist_eq] using hY
  have hb : 2 * lam ≤ (b : ℝ) := Nat.le_ceil _
  have hprob (s : Set ProfiniteInt)
      (hs : s ⊆ {z | lam / 2 ≤ |X z - ∫ t, X t ∂μ|}) :
      (μ).real s ≤ 5 / lam := by
    have h := meas_ge_le_variance_div_sq (count_memLp P) (show 0 < lam / 2 by positivity)
    have hmon := (measure_mono hs).trans h
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmon
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hh
    apply hh.trans
    have hhσ := (abs_lt.mp hσ).2
    calc
      _ ≤ (5 * lam / 4) / (lam / 2) ^ 2 := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have hlo : (μ).real {z | divisibilityCount P z < 4} ≤ 5 / lam := by
    apply hprob
    intro z hz
    rw [Set.mem_ofPred_eq, hmean, le_abs]
    right
    have hz' : X z < 4 := by dsimp [X]; exact_mod_cast (show divisibilityCount P z < 4 from hz)
    linarith [(abs_lt.mp hσ).1]
  have hhi : (μ).real {z | b < divisibilityCount P z} ≤ 5 / lam := by
    apply hprob
    intro z hz
    rw [Set.mem_ofPred_eq, hmean, le_abs]
    left
    have hz' : (b : ℝ) < X z := by dsimp [X]; exact_mod_cast (show b < divisibilityCount P z from hz)
    linarith [(abs_lt.mp hσ).2]
  have ht : 5 / lam + 5 / lam < η / 10 := by
    have hh := (div_lt_iff₀ hη).mp hbig
    rw [← add_div, div_lt_iff₀ hlampos]
    linarith
  refine ⟨(add_le_add hlo hhi).trans_lt ht, ?_⟩
  let s : Set ProfiniteInt := {z | X z ≤ (b : ℝ)}
  have hs : MeasurableSet s := measurableSet_le
    (by rw [show X = (fun z => ∑ p ∈ P, indicator p z) from
              (count_eq_sum P).trans (funext (fun z => Finset.sum_apply z _ _))]
        exact Finset.measurable_sum _ fun p _ =>
          (measurable_primeIndicator p).comp (measurable_pi_apply p)) measurable_const
  have hcomp : sᶜ = {z | b < divisibilityCount P z} := by
    ext z
    simp [s, X, not_le]
  have heq : (cutoff P b).toFun = s.indicator 1 := by
    funext z
    simp [AffineCentreSpec.cutoff, s, X, Set.indicator]
  change 1 - η ≤ ∫ z, (cutoff P b).toFun z ∂μ
  rw [heq, integral_indicator_one hs]
  have hadd : (μ).real s + (μ).real sᶜ = (μ).real Set.univ :=
    measureReal_add_measureReal_compl hs
  rw [hcomp, probReal_univ] at hadd
  have hsmall : 5 / lam < η := by linarith [show 0 ≤ 5 / lam by positivity]
  linarith


/-- Extending a subset by one new point counts each larger subset once for
each of its members. -/
private theorem sum_extend {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (j : ℕ) :
    (∑ S ∈ P.powersetCard j, (∏ p ∈ S, w p) * ∑ p ∈ P \ S, w p) =
      (j + 1 : ℝ) * ∑ S ∈ P.powersetCard (j + 1), ∏ p ∈ S, w p := by
  let A := (P.powersetCard j).sigma (fun S => P \ S)
  let B := (P.powersetCard (j + 1)).sigma (fun S => S)
  have heq : (∑ a ∈ A, (∏ p ∈ a.1, w p) * w a.2) =
      ∑ a ∈ B, ∏ p ∈ a.1, w p := by
    apply Finset.sum_bij (fun a _ => ⟨insert a.2 a.1, a.2⟩)
    · rintro ⟨S,p⟩ h
      obtain ⟨hS, hp⟩ := Finset.mem_sigma.mp h
      obtain ⟨hSP, hcard⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hpP hSP, by rw [Finset.card_insert_of_notMem hpS, hcard]⟩,
          Finset.mem_insert_self _ _⟩
    · rintro ⟨S,p⟩ hS ⟨T,q⟩ hT he
      obtain rfl : p = q := congrArg Sigma.snd he
      have hs := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hS).2).2
      have ht := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hT).2).2
      have hh := congrArg (fun a : Sigma (fun _ : Finset α => α) => a.1.erase p) he
      simp only [Finset.erase_insert hs, Finset.erase_insert ht] at hh
      subst T
      rfl
    · rintro ⟨S,p⟩ h
      obtain ⟨hS, hp⟩ := Finset.mem_sigma.mp h
      obtain ⟨hSP, hc⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨⟨S.erase p,p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset _ _).trans hSP, by rw [Finset.card_erase_of_mem hp, hc]; omega⟩,
        Finset.mem_sdiff.mpr ⟨hSP hp, Finset.notMem_erase _ _⟩⟩, ?_⟩
      dsimp
      rw [Finset.insert_erase hp]
    · rintro ⟨S,p⟩ h
      have hp := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
      rw [Finset.prod_insert hp, mul_comm]
  rw [Finset.sum_sigma] at heq
  calc
    _ = ∑ a ∈ A, (∏ p ∈ a.1, w p) * w a.2 := by
      simp only [A, Finset.sum_sigma, Finset.mul_sum]
    _ = ∑ a ∈ B, ∏ p ∈ a.1, w p := by
      simpa only [A, Finset.sum_sigma] using heq
    _ = _ := by
      rw [Finset.mul_sum]
      simp only [B, Finset.sum_sigma, Finset.sum_const, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]; push_cast; rfl

private theorem subset_mass {α : Type*} [DecidableEq α] (P : Finset α)
    (w : α → ℝ) (u : ℝ) (K : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ u)
    (hu : 0 ≤ u) (hK : 0 ≤ (∑ p ∈ P, w p) - K * u) :
    ((∑ p ∈ P, w p) - K * u) ^ K / K.factorial ≤
      ∑ S ∈ P.powersetCard K, ∏ p ∈ S, w p := by
  let a := (∑ p ∈ P, w p) - K * u
  have h (j : ℕ) (hj : j ≤ K) :
      a ^ j / j.factorial ≤ ∑ S ∈ P.powersetCard j, ∏ p ∈ S, w p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep (S : Finset α) (hS : S ∈ P.powersetCard j) :
          a ≤ ∑ p ∈ P \ S, w p := by
        obtain ⟨hSP, hc⟩ := Finset.mem_powersetCard.mp hS
        have hsum := Finset.sum_sdiff (f := w) hSP
        have hs : (∑ p ∈ S, w p) ≤ (j : ℝ) * u := calc
          _ ≤ ∑ _ ∈ S, u := Finset.sum_le_sum fun p hp => (hw p (hSP hp)).2
          _ = _ := by simp [hc, nsmul_eq_mul]
        have hjK : (j : ℝ) ≤ K := by exact_mod_cast (show j ≤ K by omega)
        dsimp [a]
        linarith [mul_le_mul_of_nonneg_right hjK hu]
      have hnext := calc
        a * (a ^ j / j.factorial) ≤ a * (∑ S ∈ P.powersetCard j, ∏ p ∈ S, w p) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hK
        _ ≤ ∑ S ∈ P.powersetCard j, (∏ p ∈ S, w p) * ∑ p ∈ P \ S, w p := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun S hS => by
            rw [mul_comm a]
            exact mul_le_mul_of_nonneg_left (hstep S hS)
              (Finset.prod_nonneg fun p hp => (hw p ((Finset.mem_powersetCard.mp hS).1 hp)).1)
        _ = _ := sum_extend P w j
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
      have hjp : 0 < (j + 1 : ℝ) := by positivity
      have hfp : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      apply (div_le_iff₀ (mul_pos hjp hfp)).mpr
      rw [← mul_div_assoc] at hnext
      have hm := (div_le_iff₀ hfp).mp hnext
      convert hm using 1
      ring
  exact h K le_rfl


private def productFamily (P : Finset Nat.Primes) (K : ℕ) : Finset ℕ+ :=
  (P.powersetCard K).image primeProduct

private theorem reciprocalMass_productFamily (P : Finset Nat.Primes) (K : ℕ) :
    reciprocalMass (productFamily P K) =
      ∑ S ∈ P.powersetCard K, ∏ p ∈ S, (p.val : ℝ)⁻¹ := by
  classical
  unfold reciprocalMass AffineCentreSpec.reciprocalMass productFamily
  rw [Finset.sum_image (fun _ _ _ _ h => primeProduct_injective h)]
  apply Finset.sum_congr rfl
  intro S _
  change ((↑(∏ p ∈ S, p.val) : ℝ))⁻¹ = _
  rw [Nat.cast_prod, Finset.prod_inv_distrib]

private theorem interval_grouping (P : Finset Nat.Primes) (K : ℕ) (B : ℝ)
    (hB : 1 ≤ B) (hP : ∀ p ∈ P, Real.logb (5 / 4) p.val ≤ B)
    (hF : 0 < reciprocalMass (productFamily P K)) :
    ∃ T : ℝ, 1 ≤ T ∧ 0 < reciprocalMass (divisorSet P K T) ∧
      reciprocalMass (productFamily P K) ≤
        (B * K + 1) * reciprocalMass (divisorSet P K T) := by
  classical
  let F := productFamily P K
  let r : ℝ := 5 / 4
  have hr : 1 < r := by norm_num [r]
  let n := ⌊B * K⌋₊ + 1
  let idx (e : ℕ+) := ⌊Real.logb r ((e : ℕ) : ℝ)⌋₊
  let mass (j : ℕ) := reciprocalMass (F.filter fun e => idx e = j)
  have hi (e : ℕ+) (he : e ∈ F) : idx e ∈ Finset.range n := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hSP, hc⟩ := Finset.mem_powersetCard.mp hS
    have hlog : Real.logb r ((primeProduct S : ℕ) : ℝ) ≤ B * K := by
      change Real.logb r ((↑(∏ p ∈ S, p.val) : ℝ)) ≤ _
      rw [Nat.cast_prod, Real.logb_prod S _ (fun p _ => by exact_mod_cast p.property.ne_zero)]
      calc
        _ ≤ ∑ _ ∈ S, B := Finset.sum_le_sum fun p hp => hP p (hSP hp)
        _ = _ := by simp [hc, nsmul_eq_mul, mul_comm]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hlog))
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n) mass
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hsum : (∑ j ∈ Finset.range n, mass j) = reciprocalMass F :=
    Finset.sum_fiberwise_of_maps_to hi _
  have hbound : reciprocalMass F ≤ (n : ℝ) * mass j := by
    rw [← hsum]
    calc
      _ ≤ ∑ _ ∈ Finset.range n, mass j := Finset.sum_le_sum fun i hi => hmax i hi
      _ = _ := by simp [nsmul_eq_mul]
  have hjpos : 0 < mass j := by
    by_contra! hn
    exact hF.not_ge (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
  let T := r ^ j
  have hsub : F.filter (fun e => idx e = j) ⊆ divisorSet P K T := by
    intro e he
    obtain ⟨heF, hei⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heF, ?_⟩
    have he1 : (1 : ℝ) ≤ ((e : ℕ) : ℝ) := by exact_mod_cast e.pos
    have he0 : (0 : ℝ) < ((e : ℕ) : ℝ) := by positivity
    have hl := Real.logb_nonneg hr he1
    have hlow := Nat.floor_le hl
    have hupp := Nat.lt_floor_add_one (Real.logb r ((e : ℕ) : ℝ))
    change idx e = j at hei
    change (idx e : ℝ) ≤ _ at hlow
    change _ < (idx e : ℝ) + 1 at hupp
    rw [hei] at hlow hupp
    refine ⟨?_, ?_⟩
    · simpa only [Real.rpow_natCast] using (Real.le_logb_iff_rpow_le hr he0).mp hlow
    · have hh := (Real.logb_lt_iff_lt_rpow hr he0).mp hupp
      rw [Real.rpow_add (by positivity : 0 < r), Real.rpow_natCast, Real.rpow_one] at hh
      dsimp [T, r] at hh ⊢
      linarith only [hh]
  have hmass : mass j ≤ reciprocalMass (divisorSet P K T) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hn : (n : ℝ) ≤ B * K + 1 := by
    simpa [n] using add_le_add_right (Nat.floor_le (show 0 ≤ B * (K : ℝ) by positivity)) 1
  refine ⟨T, one_le_pow₀ hr.le, hjpos.trans_le hmass, hbound.trans ?_⟩
  exact mul_le_mul hn hmass hjpos.le (by positivity)

theorem intervalMass : intervalMassStatement := by
  classical
  intro lam hlam
  let D := windowExponent lam / Real.log (5 / 4)
  have hD : 0 < D := by exact div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))
  refine ⟨1 / (2 * (D + 1)), by positivity, ?_⟩
  have hnear := (Metric.tendsto_nhds.mp (reciprocalLimit lam (by linarith))) 1 (by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1 / D))
  have hgrowth := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := 1) zero_lt_one
  filter_upwards [hnear, hlog, hgrowth, eventually_ge_atTop (3 : ℝ)] with Y hY hYlog hg hY3
  dsimp only
  let P := primeWindow lam Y
  let K := productLength Y
  let σ := reciprocalSum P
  have hlogY : 1 ≤ Real.log Y := (le_max_left _ _).trans hYlog
  have hKY : (K : ℝ) ≤ Real.log Y := Nat.floor_le (by linarith)
  have hK1 : 1 ≤ K := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by simpa using hlogY)
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hYpos : 0 < Y := by linarith
  have hσ : 2 ≤ σ := by
    have hh : |σ - lam| < 1 := by simpa [σ, P, Real.dist_eq] using hY
    linarith [(abs_lt.mp hh).1]
  have hKsq : (K : ℝ) ^ 2 ≤ Y := calc
    _ ≤ Real.log Y ^ 2 := by gcongr
    _ ≤ Y := by simpa [Real.norm_eq_abs, abs_of_pos hYpos,
      abs_of_nonneg (sq_nonneg (Real.log Y))] using hg
  have hu : (K : ℝ) / Y ≤ 1 := by
    apply (div_le_iff₀ hYpos).mpr
    nlinarith
  have hm := subset_mass P (fun p => (p.val : ℝ)⁻¹) Y⁻¹ K (fun p hp =>
    ⟨by positivity, inv_anti₀ hYpos ((mem_primeWindow lam Y p).mp hp).1.le⟩)
    (by positivity) (by change 0 ≤ σ - K * Y⁻¹; rw [← div_eq_mul_inv]; linarith)
  rw [← reciprocalMass_productFamily] at hm
  change (σ - K * Y⁻¹) ^ K / (K.factorial : ℝ) ≤ _ at hm
  let t := ((K : ℝ) / Y) / σ
  have hσpos : 0 < σ := by linarith
  have ht₀ : 0 ≤ t := by positivity
  have ht : (K : ℝ) * t ≤ 1 / 2 := by
    dsimp [t]
    rw [← mul_div_assoc, ← mul_div_assoc, ← pow_two]
    exact (div_le_div_of_nonneg_right ((div_le_iff₀ hYpos).mpr (by simpa using hKsq))
      hσpos.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ)
  have ht1 : t ≤ 1 / 2 := by
    exact (by simpa using mul_le_mul_of_nonneg_right hK1' ht₀ :
      t ≤ (K : ℝ) * t).trans ht
  have hbern : (1 / 2 : ℝ) ≤ (1 - t) ^ K := by
    have hh := one_add_mul_le_pow (a := -t) (by linarith) K
    rw [← sub_eq_add_neg] at hh
    linarith
  have hfactor : σ - K * Y⁻¹ = σ * (1 - t) := by
    dsimp [t]
    field_simp
  have hbase : σ ^ K / (2 * (K.factorial : ℝ)) ≤ reciprocalMass (productFamily P K) := by
    apply le_trans _ hm
    rw [hfactor, mul_pow]
    have hfac : (0 : ℝ) < K.factorial := by positivity
    apply (le_div_iff₀ hfac).mpr
    calc
      _ = σ ^ K * (1 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbern (by positivity)
  have hmasspos : 0 < reciprocalMass (productFamily P K) := lt_of_lt_of_le (by positivity) hbase
  have hB : 1 ≤ D * Real.log Y := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hYlog) hD.le
    rwa [mul_one_div_cancel hD.ne'] at this
  have hp (p : Nat.Primes) (hp : p ∈ P) : Real.logb (5 / 4) p.val ≤ D * Real.log Y := by
    have hx := (mem_primeWindow lam Y p).mp hp
    rw [Real.logb, show D = windowExponent lam / Real.log (5 / 4) from rfl, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    rw [← Real.log_rpow hYpos]
    exact Real.log_le_log (Nat.cast_pos.mpr p.property.pos) hx.2
  obtain ⟨T, hT, hM, hgroup⟩ := interval_grouping P K _ hB hp hmasspos
  refine ⟨T, hT, hM, ?_⟩
  have hden : 0 < (K.factorial : ℝ) * K * Real.log Y := by positivity
  have hgrp : reciprocalMass (productFamily P K) ≤
      ((D + 1) * K * Real.log Y) * reciprocalMass (divisorSet P K T) := by
    apply hgroup.trans
    apply mul_le_mul_of_nonneg_right _ hM.le
    have hh := mul_le_mul_of_nonneg_right hlogY (show (0 : ℝ) ≤ K by positivity)
    nlinarith
  have hh := (div_le_iff₀ (show 0 < 2 * (K.factorial : ℝ) by positivity)).mp
    (hbase.trans hgrp)
  apply (div_le_iff₀ hden).mpr
  change 1 / (2 * (D + 1)) * σ ^ K ≤ _
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (show 0 < 2 * (D + 1) by positivity)).mpr
  convert hh using 1
  ring

end
end OrdinaryV89.AffineMass
