import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScores
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open Filter MeasureTheory ProbabilityTheory LocalUniformity
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingScores

open CodingDrawsSpec CodingScoresSpec

noncomputable section

abbrev localScore : localScoreType := CodingScoresSpec.localScore
abbrev scoreWeight : scoreWeightType := CodingScoresSpec.scoreWeight
abbrev localMoment : localMomentType := CodingScoresSpec.localMoment
abbrev scoreMoment : scoreMomentType := CodingScoresSpec.scoreMoment
abbrev scoreTail : scoreTailType := CodingScoresSpec.scoreTail

private theorem valuation_ge_iff (p : Nat.Primes) (z : ProfiniteInt) (hz : z p ≠ 0) (n : ℕ) :
    n ≤ valuationNat p z ↔ ProfiniteInt.residue (p.val ^ n) z = 0 := by
  rw [ProfiniteInt.residue_at_prime_power, ← Compatible.Results.valuationResidue p.val (z p) n,
    CodingDraws.valuationNatCorrect p z hz]
  norm_cast

private theorem prime_power_one (p : Nat.Primes) (z : ProfiniteInt) :
    ProfiniteInt.Divides p.val z ↔ ProfiniteInt.residue (p.val ^ 1) z = 0 := by
  have h (n : ℕ) [NeZero n] (e : n = p.val) :
      ProfiniteInt.Divides p.val z ↔ ProfiniteInt.residue n z = 0 := by
    subst n
    rfl
  exact h _ (pow_one _)

private theorem divides_iff (p : Nat.Primes) (z : ProfiniteInt) (hz : z p ≠ 0) :
    ProfiniteInt.Divides p.val z ↔ 1 ≤ valuationNat p z := by
  exact (prime_power_one p z).trans (valuation_ge_iff p z hz 1).symm

private theorem valuation_mul_prime (p q : Nat.Primes) (z : ProfiniteInt) (hz : z q ≠ 0) :
    valuationNat q ((p.val : ProfiniteInt) * z) =
      valuationNat q z + if p = q then 1 else 0 := by
  classical
  have hp : (p.val : PrimeIntegers q) ≠ 0 := by exact_mod_cast p.property.ne_zero
  change ((p.val : PrimeIntegers q) * z q).valuation = _
  rw [PadicInt.valuation_mul hp hz, add_comm]
  congr 1
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl, PadicInt.valuation_p]
  · rw [ite_eq_right h]
    have hnd : ¬ q.val ∣ p.val := fun hd => h (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)
    have hc : ((p.val : PrimeIntegers q).valuation : ℤ) = 0 := by
      rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast,
        padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero]
    exact_mod_cast hc

private theorem prime_mul_coord_ne (p q : Nat.Primes) (z : ProfiniteInt) (hz : z q ≠ 0) :
    ((p.val : ProfiniteInt) * z) q ≠ 0 :=
  show (p.val : PrimeIntegers q) * z q ≠ 0 from
    mul_ne_zero (by exact_mod_cast p.property.ne_zero) hz

theorem dilation : dilationStatement := by
  classical
  intro H C w hw p z hz
  let y : ProfiniteInt := (p.val.val : ProfiniteInt) * z
  change score H C w z + w p ≤ score H C w y
  change (∑ q : pool H C, localScore q.val (w q) z) + w p ≤
    ∑ q : pool H C, localScore q.val (w q) y
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  rw [add_assoc]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro q hq
    have hqp : p.val ≠ q.val := fun h => Finset.ne_of_mem_erase hq (Subtype.ext h.symm)
    have hv : valuationNat q.val y = valuationNat q.val z := by
      simpa [y, hqp] using valuation_mul_prime p.val q.val z (hz q)
    unfold localScore CodingScoresSpec.localScore
    rw [divides_iff _ y (prime_mul_coord_ne _ _ _ (hz q)), divides_iff _ z (hz q), hv]
  · have hv : valuationNat p.val y = valuationNat p.val z + 1 := by
      simpa [y] using valuation_mul_prime p.val p.val z (hz p)
    unfold localScore CodingScoresSpec.localScore
    rw [divides_iff _ y (prime_mul_coord_ne _ _ _ (hz p)), divides_iff _ z (hz p), hv]
    simp only [Nat.add_sub_cancel, Nat.le_add_left, ite_true]
    split
    · rename_i h
      have hh : (valuationNat p.val z - 1) + 1 = valuationNat p.val z := by omega
      have hc : ((valuationNat p.val z - 1 : ℕ) : ℝ) + 1 = valuationNat p.val z := by
        exact_mod_cast hh
      linarith [(hw p).2]
    · rename_i h
      have hh : valuationNat p.val z = 0 := by omega
      simp [hh]

theorem markChange : markChangeStatement := by
  classical
  intro H C w w' p hw hw' h z
  change |(∑ q : pool H C, localScore q.val (w q) z) -
      (∑ q : pool H C, localScore q.val (w' q) z)| ≤ 1
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
  · unfold localScore CodingScoresSpec.localScore
    rw [add_sub_add_right_eq_sub]
    split
    · exact abs_le.mpr ⟨by linarith [hw.1, hw'.2], by linarith [hw.2, hw'.1]⟩
    · simp
  · intro q _ hq
    rw [h q hq, sub_self]
  · simp

private theorem measurable_weight (H : ℕ) (D : ℝ) : Measurable (scoreWeight H D) := by
  unfold scoreWeight CodingScoresSpec.scoreWeight
  fun_prop

private theorem weight_add (H : ℕ) (D x y : ℝ) :
    scoreWeight H D (x + y) = scoreWeight H D x * scoreWeight H D y := by
  simp only [scoreWeight, CodingScoresSpec.scoreWeight, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem weight_nat (H : ℕ) (D : ℝ) (n : ℕ) :
    scoreWeight H D (n : ℝ) = ENNReal.ofReal (Real.exp (D * logLogHeight H)) ^ n := by
  unfold scoreWeight CodingScoresSpec.scoreWeight
  rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]

private theorem exp_eq_rpow (H : ℕ) (D : ℝ) (hL : 0 < logHeight H) :
    Real.exp (D * logLogHeight H) = logHeight H ^ D := by
  rw [Real.rpow_def_of_pos hL, logLogHeight, mul_comm]

private theorem weight_mono {H : ℕ} {D : ℝ} (hL : 1 ≤ logHeight H) (hD : 0 ≤ D) :
    Monotone (scoreWeight H D) := by
  intro a b hab
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hab (mul_nonneg hD (Real.log_nonneg hL))

theorem markMoment : markMomentStatement := by
  intro H D hL hD
  let θ := markProbability H D
  let B := logHeight H ^ D
  have hθ : θ ∈ Set.Icc 0 1 := CodingDraws.markProbability_mem_Icc hL hD
  have hB : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hθB : θ * B = 1 := by
    dsimp [θ, B, markProbability]
    rw [← Real.rpow_add (by linarith : 0 < logHeight H), neg_add_cancel, Real.rpow_zero]
  unfold singleMarkLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_weight H D)]
  change ENNReal.ofReal (1 - θ) * scoreWeight H D 0 +
    ENNReal.ofReal θ * (∫⁻ a, scoreWeight H D a ∂uniformUnit) ≤ 2
  have hw1 : scoreWeight H D 1 = ENNReal.ofReal B := by
    simp [scoreWeight, CodingScoresSpec.scoreWeight, B, exp_eq_rpow H D (by linarith)]
  have hu : (∫⁻ a, scoreWeight H D a ∂uniformUnit) ≤ ENNReal.ofReal B := by
    unfold uniformUnit
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂volume.restrict (Set.Ioo 0 1) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
          with a ha
        rw [← hw1]
        exact weight_mono hL (by linarith) ha.2.le
      _ = _ := by simp [Measure.restrict_apply, Real.volume_Ioo]
  calc
    _ ≤ 1 * 1 + ENNReal.ofReal θ * ENNReal.ofReal B := by
      apply add_le_add
      · apply mul_le_mul'
        · simpa using ENNReal.ofReal_le_ofReal (show 1 - θ ≤ 1 by linarith [hθ.1])
        · simp [scoreWeight, CodingScoresSpec.scoreWeight]
      · exact mul_le_mul' le_rfl hu
    _ = 2 := by rw [← ENNReal.ofReal_mul hθ.1, hθB]; norm_num

private theorem measurable_localScore (p : Nat.Primes) :
    Measurable (fun x : ℝ × ProfiniteInt => localScore p x.1 x.2) := by
  classical
  have hd : MeasurableSet {z | ProfiniteInt.Divides p.val z} :=
    (ProfiniteInt.isClopen_residue_fiber p.val 0).1.measurableSet
  have hv : Measurable (fun x : ℝ × ProfiniteInt => ((valuationNat p x.2 - 1 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => ((n - 1 : ℕ) : ℝ))).comp
      ((CodingDraws.measurable_valuationNat p).comp measurable_snd)
  exact (measurable_fst.piecewise (hd.preimage measurable_snd) measurable_const).add hv

private theorem localScore_eq_of_coordinate (p : Nat.Primes) (a : ℝ) {z z' : ProfiniteInt}
    (h : z p = z' p) : localScore p a z = localScore p a z' := by
  have hd : ProfiniteInt.Divides p.val z ↔ ProfiniteInt.Divides p.val z' := by
    rw [prime_power_one p z, prime_power_one p z', ProfiniteInt.residue_at_prime_power,
      ProfiniteInt.residue_at_prime_power, h]
  unfold localScore CodingScoresSpec.localScore valuationNat
  rw [h]
  by_cases hz : ProfiniteInt.Divides p.val z
  · rw [ite_eq_left hz, ite_eq_left (hd.mp hz)]
  · rw [ite_eq_right hz, ite_eq_right (mt hd.mpr hz)]

private theorem weight_sum {ι : Type} (s : Finset ι) (H : ℕ) (D : ℝ) (g : ι → ℝ) :
    scoreWeight H D (∑ i ∈ s, g i) = ∏ i ∈ s, scoreWeight H D (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scoreWeight, CodingScoresSpec.scoreWeight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, weight_add, ih]

theorem momentProduct : momentProductStatement := by
  classical
  intro H C D hL hD
  let μ := singleMarkLaw H D
  let : IsProbabilityMeasure μ :=
    CodingDraws.singleMarkLawProbability H D (CodingDraws.markProbability_mem_Icc hL hD)
  let f (p : pool H C) (a : ℝ) (z : ProfiniteInt) :=
    scoreWeight H D (localScore p.val a z)
  have hf (p : pool H C) : Measurable (fun x : ℝ × ProfiniteInt => f p x.1 x.2) :=
    (measurable_weight H D).comp (measurable_localScore p.val)
  -- First factor the Haar integral for each fixed mark vector.
  have hz (w : Marks H C) :
      (∫⁻ z, scoreWeight H D (score H C w z) ∂ProfiniteInt.haar) =
        ∏ p : pool H C, ∫⁻ z, f p (w p) z ∂ProfiniteInt.haar := by
    simp only [score, weight_sum]
    let f' (p : pool H C) (x : PrimeIntegers p.val) :=
      f p (w p) (Function.update (0 : ProfiniteInt) p.val x)
    have hf' (p : pool H C) : Measurable (f' p) := by
      have hu : Measurable (Function.update (0 : ProfiniteInt) p.val) := measurable_update _
      have hm : Measurable (fun x : PrimeIntegers p.val =>
          (w p, Function.update (0 : ProfiniteInt) p.val x)) := measurable_const.prodMk hu
      change Measurable ((fun x : ℝ × ProfiniteInt => f p x.1 x.2) ∘
        (fun x : PrimeIntegers p.val => (w p, Function.update (0 : ProfiniteInt) p.val x)))
      exact (hf p).comp hm
    have he (p : pool H C) : f' p ∘ (fun z : ProfiniteInt => z p.val) = f p (w p) := by
      funext z
      exact congrArg (scoreWeight H D) (localScore_eq_of_coordinate p.val (w p)
        (Function.update_self _ _ _))
    have hcoords : iIndepFun (fun (p : Nat.Primes) (z : ProfiniteInt) => z p)
        ProfiniteInt.haar := ApResidueLaws.coordinateLaws.1
    have hpool : iIndepFun (fun (p : pool H C) (z : ProfiniteInt) => z p.val)
        ProfiniteInt.haar :=
      hcoords.precomp (g := Subtype.val) Subtype.val_injective
    have hi : iIndepFun (fun p => f' p ∘ (fun z : ProfiniteInt => z p.val))
        ProfiniteInt.haar := hpool.comp f' hf'
    have hi' : iIndepFun (fun p z => f p (w p) z) ProfiniteInt.haar := by
      simpa only [he] using hi
    have hm (p : pool H C) : Measurable (f p (w p)) := by
      change Measurable ((fun x : ℝ × ProfiniteInt => f p x.1 x.2) ∘
        (Prod.mk (w p) : ProfiniteInt → ℝ × ProfiniteInt))
      exact (hf p).comp measurable_prodMk_left
    exact lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hm
  -- Each resulting factor depends on just one mark.
  let g (p : pool H C) (a : ℝ) := ∫⁻ z, f p a z ∂ProfiniteInt.haar
  have hg (p : pool H C) : Measurable (g p) :=
    (hf p).lintegral_prod_right' (ν := ProfiniteInt.haar)
  have hi : iIndepFun (fun p (w : Marks H C) => g p (w p)) (marksLaw H C D) :=
    iIndepFun_pi (μ := fun _ => μ) (fun p => (hg p).aemeasurable)
  unfold CodingScoresSpec.scoreMoment
  simp_rw [hz]
  have hg' (p : pool H C) : Measurable (fun w : Marks H C => g p (w p)) := by
    change Measurable (g p ∘ (fun w : Marks H C => w p))
    exact (hg p).comp (measurable_pi_apply p)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi hg']
  apply Finset.prod_congr rfl
  intro p _
  exact (measurePreserving_eval (fun _ : pool H C => μ) p).lintegral_comp (hg p)

private theorem ae_coordinate_ne (p : Nat.Primes) :
    ∀ᵐ z ∂ProfiniteInt.haar, z p ≠ 0 := by
  filter_upwards [CodingDraws.translatedCoordinatesNonzero] with z hz
  simpa using hz 0 p

private theorem valuation_mass_le (p : Nat.Primes) (n : ℕ) :
    (ProfiniteInt.haar.map (valuationNat p)) {n} ≤ ((p.val : ℝ≥0∞) ^ n)⁻¹ := by
  rw [Measure.map_apply (CodingDraws.measurable_valuationNat p) (measurableSet_singleton n)]
  calc
    _ ≤ ProfiniteInt.haar {z | ProfiniteInt.residue (p.val ^ n) z = 0} := by
      apply measure_mono_ae
      filter_upwards [ae_coordinate_ne p] with z hz h
      have hval : valuationNat p z = n := h
      exact (valuation_ge_iff p z hz n).mp hval.ge
    _ = _ := by rw [ProfiniteInt.haar_residue_mass, Nat.cast_pow]

private theorem local_integral_le (H : ℕ) (D : ℝ) (p : Nat.Primes) (a : ℝ) :
    (∫⁻ z, scoreWeight H D (localScore p a z) ∂ProfiniteInt.haar) ≤
      1 + scoreWeight H D a * ((p.val : ℝ≥0∞)⁻¹ *
        (1 - ENNReal.ofReal (Real.exp (D * logLogHeight H)) / p.val)⁻¹) := by
  classical
  let b := ENNReal.ofReal (Real.exp (D * logLogHeight H))
  let v (n : ℕ) : ℝ≥0∞ := if n = 0 then 1 else scoreWeight H D a * b ^ (n - 1)
  have hv : Measurable v := measurable_of_countable _
  have hval : (fun z => scoreWeight H D (localScore p a z)) =ᵐ[ProfiniteInt.haar]
      fun z => v (valuationNat p z) := by
    filter_upwards [ae_coordinate_ne p] with z hz
    unfold localScore CodingScoresSpec.localScore
    cases hn : valuationNat p z with
    | zero =>
      have hnd : ¬ ProfiniteInt.Divides p.val z := by
        intro hd
        have hv := (divides_iff p z hz).mp hd
        omega
      rw [ite_eq_right hnd]
      simp [v, scoreWeight, CodingScoresSpec.scoreWeight]
    | succ n =>
      have hd : ProfiniteInt.Divides p.val z := (divides_iff p z hz).mpr (by omega)
      rw [ite_eq_left hd, Nat.succ_sub_one, weight_add, weight_nat]
      simp only [v, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, b]
  rw [lintegral_congr_ae hval]
  have hmap : (∫⁻ z, v (valuationNat p z) ∂ProfiniteInt.haar) =
      ∫⁻ n, v n ∂ProfiniteInt.haar.map (valuationNat p) :=
    (lintegral_map hv (CodingDraws.measurable_valuationNat p)).symm
  -- The zero level contributes at most one. At level n + 1, bound the mass
  -- by that of the cylinder of zero residues modulo p^(n + 1).
  rw [hmap, lintegral_countable', tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add ?_ ?_
  · simpa [v] using valuation_mass_le p 0
  · calc
      _ ≤ ∑' n : ℕ, (scoreWeight H D a * b ^ n) * (((p.val : ℝ≥0∞) ^ (n + 1))⁻¹) := by
        apply ENNReal.tsum_le_tsum
        intro n
        simpa [v] using mul_le_mul' (le_rfl (a := scoreWeight H D a * b ^ n))
          (valuation_mass_le p (n + 1))
      _ = _ := by
        let q : ℝ≥0∞ := p.val
        have hq : q ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
        change (∑' n : ℕ, (scoreWeight H D a * b ^ n) * (q ^ (n + 1))⁻¹) =
          scoreWeight H D a * (q⁻¹ * (1 - b / q)⁻¹)
        have hterm (n : ℕ) : (scoreWeight H D a * b ^ n) * (q ^ (n + 1))⁻¹ =
            (scoreWeight H D a * q⁻¹) * (b * q⁻¹) ^ n := by
          rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq)) (Or.inr hq),
            ENNReal.inv_pow, mul_pow]
          ac_rfl
        simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc, div_eq_mul_inv]


theorem localMomentBound : localMomentBoundStatement := by
  intro H D p hL hD hp
  let B := logHeight H ^ D
  let r := (p.val : ℝ)⁻¹ * (1 - B / p.val)⁻¹
  have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hB : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hd : 0 < 1 - B / p.val := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hr : 0 ≤ r := by positivity
  have he : ENNReal.ofReal r = (p.val : ℝ≥0∞)⁻¹ *
      (1 - ENNReal.ofReal (Real.exp (D * logLogHeight H)) / p.val)⁻¹ := by
    rw [exp_eq_rpow H D (by linarith), ← show B = logHeight H ^ D from rfl]
    unfold r
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le), ENNReal.ofReal_inv_of_pos hp0,
      ENNReal.ofReal_inv_of_pos hd, ENNReal.ofReal_sub _ (div_nonneg hB hp0.le),
      ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  let := CodingDraws.singleMarkLawProbability H D (CodingDraws.markProbability_mem_Icc hL hD)
  calc
    _ ≤ ∫⁻ a, 1 + scoreWeight H D a * ENNReal.ofReal r ∂singleMarkLaw H D := by
      apply lintegral_mono
      intro a
      rw [he]
      exact local_integral_le H D p a
    _ = 1 + (∫⁻ a, scoreWeight H D a ∂singleMarkLaw H D) * ENNReal.ofReal r := by
      rw [lintegral_add_left measurable_const, lintegral_mul_const _ (measurable_weight H D)]
      simp
    _ ≤ 1 + 2 * ENNReal.ofReal r := add_le_add_right (mul_le_mul' (markMoment H D hL hD) le_rfl) _
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hr)]
      congr 1
      simp only [r, B, div_eq_mul_inv, mul_inv]

private theorem logHeight_atTop : Tendsto logHeight atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem logLogHeight_atTop : Tendsto logLogHeight atTop atTop :=
  Real.tendsto_log_atTop.comp logHeight_atTop

private theorem pool_prime_lower {H : ℕ} {C : ℝ} (p : pool H C) :
    logHeight H ^ C < (p.val.val : ℝ) := by
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp p.property
  have hb := (CodingDraws.memBins H C i).mp hi
  have hprime := (CodingDraws.memBinPrimes i p.val).mp hp
  exact hb.1.trans_lt (by exact_mod_cast hprime.1)

theorem momentBound : momentBoundStatement := by
  refine ⟨Real.exp 4, Real.exp_pos _, ?_⟩
  intro C D hD hCD
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  filter_upwards [logHeight_atTop.eventually_ge_atTop 2,
    (CodingBins.poolMassLimit C D hD hCD).eventually (gt_mem_nhds hlog)] with H hL hmass
  have hL1 : 1 ≤ logHeight H := by linarith
  have hLD : 0 < logHeight H ^ D := Real.rpow_pos_of_pos (by linarith) _
  have hp (p : pool H C) : 2 * logHeight H ^ D < (p.val.val : ℝ) := by
    apply lt_of_le_of_lt _ (pool_prime_lower p)
    have hex : logHeight H ^ (D + 1) ≤ logHeight H ^ C :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_add (by linarith : 0 < logHeight H), Real.rpow_one] at hex
    exact (by nlinarith : 2 * logHeight H ^ D ≤ logHeight H ^ D * logHeight H).trans hex
  have hfactor (p : pool H C) :
      localMoment H D p.val ≤ ENNReal.ofReal (Real.exp (4 / (p.val.val : ℝ))) := by
    let q : ℝ := p.val.val
    have hq : 0 < q := Nat.cast_pos.mpr p.val.property.pos
    have hr : logHeight H ^ D / q ≤ 1 / 2 := (div_le_iff₀ hq).mpr (by linarith [hp p])
    have hd : q / 2 ≤ q * (1 - logHeight H ^ D / q) := by nlinarith
    have hb : 0 < q * (1 - logHeight H ^ D / q) := (by positivity : 0 < q / 2).trans_le hd
    refine (localMomentBound H D p.val hL1 hD (by linarith [hp p])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he : 2 / (q * (1 - logHeight H ^ D / q)) ≤ 4 / q := by
      rw [le_div_iff₀ hq, div_mul_eq_mul_div, div_le_iff₀ hb]
      linarith
    exact (add_le_add_right he 1).trans (by
      simpa only [add_comm] using Real.add_one_le_exp (4 / q))
  rw [momentProduct H C D hL1 hD]
  calc
    _ ≤ ∏ p : pool H C, ENNReal.ofReal (Real.exp (4 / (p.val.val : ℝ))) :=
      Finset.prod_le_prod fun p _ => hfactor p
    _ = ENNReal.ofReal (Real.exp (4 * CodingBinsSpec.reciprocalMass (pool H C))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
      congr 2
      unfold CodingBinsSpec.reciprocalMass
      rw [Finset.mul_sum]
      exact Finset.sum_coe_sort (pool H C) (fun p : Nat.Primes => 4 * (p.val : ℝ)⁻¹)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private theorem measurable_scoreWeight (H : ℕ) (C D : ℝ) :
    Measurable (fun x : Marks H C × ProfiniteInt => scoreWeight H D (score H C x.1 x.2)) :=
  (measurable_weight H D).comp (CodingDraws.measurable_score H C)

theorem measurable_scoreTail (H : ℕ) (C t : ℝ) : Measurable (fun w => scoreTail H C w t) := by
  have hs : MeasurableSet {x : Marks H C × ProfiniteInt | t ≤ score H C x.1 x.2} :=
    measurableSet_le measurable_const (CodingDraws.measurable_score H C)
  exact measurable_measure_prodMk_left (ν := ProfiniteInt.haar) hs

private theorem score_tail_le (H : ℕ) (C D t : ℝ) (hL : 1 ≤ logHeight H) (hD : 0 ≤ D)
    (w : Marks H C) :
    scoreTail H C w t ≤
      (∫⁻ z, scoreWeight H D (score H C w z) ∂ProfiniteInt.haar) *
        ENNReal.ofReal (Real.exp (-(D * logLogHeight H * t))) := by
  have hm : Measurable ((fun x : Marks H C × ProfiniteInt =>
      scoreWeight H D (score H C x.1 x.2)) ∘ (Prod.mk w : ProfiniteInt → _)) :=
    (measurable_scoreWeight H C D).comp measurable_prodMk_left
  have h0 : scoreWeight H D t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  calc
    _ ≤ ProfiniteInt.haar {z | scoreWeight H D t ≤ scoreWeight H D (score H C w z)} :=
      measure_mono fun _ hz => weight_mono hL hD hz
    _ ≤ _ := by
      simpa only [Function.comp_apply, div_eq_mul_inv, scoreWeight, CodingScoresSpec.scoreWeight,
        Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)] using
        meas_ge_le_lintegral_div hm.aemeasurable h0 ENNReal.ofReal_ne_top

theorem tailBound : tailBoundStatement := by
  obtain ⟨K, hK, hm⟩ := momentBound
  refine ⟨K, hK, ?_⟩
  intro C D τ hD hCD _
  filter_upwards [logHeight_atTop.eventually_ge_atTop 1, hm C D hD hCD] with H hL hM
  let t := τ * walkLength H C
  let B := ENNReal.ofReal (Real.exp (-(D * logLogHeight H * t)))
  change (∫⁻ w, scoreTail H C w t ∂marksLaw H C D) ≤ _
  calc
    _ ≤ ∫⁻ w, (∫⁻ z, scoreWeight H D (score H C w z) ∂ProfiniteInt.haar) * B
        ∂marksLaw H C D :=
      lintegral_mono (score_tail_le H C D t hL (by linarith))
    _ = scoreMoment H C D * B := by
      rw [lintegral_mul_const _ (measurable_scoreWeight H C D).lintegral_prod_right']
      rfl
    _ ≤ ENNReal.ofReal K * B := mul_le_mul' hM le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK.le]
      congr 3
      dsimp [t]
      ring

private theorem walk_mul_log_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun H : ℕ => (walkLength H C : ℝ) * logLogHeight H) atTop atTop := by
  let c := (1 / 100000 : ℝ) / (4 * C)
  have hc : 0 < c := by positivity
  have hsmall := logHeight_atTop.eventually (Real.isLittleO_log_id_atTop.bound hc)
  apply tendsto_atTop_mono' _ _ logLogHeight_atTop
  filter_upwards [hsmall, logHeight_atTop.eventually_gt_atTop 1] with H hs hL
  have hℓ : 0 < logLogHeight H := Real.log_pos hL
  have hv : logLogHeight H ≤ c * logHeight H := by
    change ‖logLogHeight H‖ ≤ c * ‖logHeight H‖ at hs
    simpa only [Real.norm_eq_abs, abs_of_pos hℓ, abs_of_pos (zero_lt_one.trans hL)] using hs
  have hn : 0 < walkLength H C := by
    unfold walkLength
    apply Nat.mul_pos (by decide)
    apply Nat.floor_pos.mpr
    have hden : 0 < 4 * C * logLogHeight H := by positivity
    apply (le_div_iff₀ hden).mpr
    have hv' := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp
      (show logLogHeight H ≤ ((1 / 100000 : ℝ) * logHeight H) / (4 * C) by
        simpa only [c, div_mul_eq_mul_div] using hv)
    linarith
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (show 1 ≤ (walkLength H C : ℝ) by exact_mod_cast hn) hℓ.le

theorem tailTypical : tailTypicalStatement := by
  intro C D τ hD hCD hτ hDτ
  obtain ⟨K, hK, htail⟩ := tailBound
  let x (H : ℕ) : ℝ := (walkLength H C : ℝ) * logLogHeight H
  have hx : Tendsto x atTop atTop := walk_mul_log_atTop (by linarith)
  have hdecay : Tendsto (fun H => Real.exp ((6 - D * τ) * x H)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (by linarith))
  have hlimit : Tendsto (fun H => ENNReal.ofReal (K * Real.exp ((6 - D * τ) * x H)))
      atTop (𝓝 0) := by
    have hc : Tendsto ENNReal.ofReal (𝓝 (K * 0)) (𝓝 (ENNReal.ofReal (K * 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using hc.comp (hdecay.const_mul K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [htail C D τ hD hCD hτ] with H ht
    let a := ENNReal.ofReal (Real.exp (-6 * x H))
    have ha : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have ha' : a ≠ ∞ := ENNReal.ofReal_ne_top
    have he : -6 * (walkLength H C : ℝ) * logLogHeight H = -6 * x H := by
      unfold x
      ring
    rw [he]
    calc
      marksLaw H C D {w | a < scoreTail H C w (τ * walkLength H C)} ≤
          marksLaw H C D {w | a ≤ scoreTail H C w (τ * walkLength H C)} :=
        measure_mono fun w hw => show a ≤ scoreTail H C w (τ * walkLength H C) from le_of_lt hw
      _ ≤ (∫⁻ w, scoreTail H C w (τ * walkLength H C) ∂marksLaw H C D) / a :=
        meas_ge_le_lintegral_div (measurable_scoreTail H C _).aemeasurable ha ha'
      _ ≤ ENNReal.ofReal (K * Real.exp (-D * τ * walkLength H C * logLogHeight H)) / a :=
        ENNReal.div_le_div_right ht _
      _ = _ := by
        rw [show a = ENNReal.ofReal (Real.exp (-6 * x H)) from rfl,
          ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub]
        rw [show -D * τ * (walkLength H C : ℝ) * logLogHeight H - -6 * x H =
          (6 - D * τ) * x H by unfold x; ring]

end

end OrdinaryV89.CodingScores
