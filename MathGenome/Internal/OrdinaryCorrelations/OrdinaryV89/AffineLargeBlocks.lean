import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeBlocks
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrimeSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLp
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate

namespace OrdinaryV89.AffineLargeBlocks

open AffineRecords AffineModelSpec AffinePredictionSpec AffineLargeCorrelationSpec
open AffineRecoverSpec AffineLargeBlocksSpec
open AffineSignedEmbeddingSpec (innerMean addresses)
open LocalUniformity (primeBand finiteAverage CubeVertex)
open LocalUniformity.CubeSpec (intervalCubeMean intervalGowers cornerProduct position)

open private zeroExtend_bounded predictedFull predictedFull_integrable
  integrable_prime prime_mono fullCorrelation_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
open private blockIntegers from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSignedEmbedding

noncomputable section
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

abbrev blockMoment := @AffineLargeBlocksSpec.blockMoment

variable {k l : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d : CorrelationData k} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

private def blockMean (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (r : ℕ) (x : Sample k Aux) : ℝ :=
  (∑ b : Fin J.val, blockGowers k P.val (zeroExtendWord (firstBlock D hk x b)) ^ r) / J.val

private theorem interval_blocks (F : Fin (P * J).val → ℂ) :
    intervalMean ℂ P J F =
      (∑ b : Fin J.val, (∑ i : Fin P.val, F (blockIndex P J b i)) / (P.val : ℂ)) /
        (J.val : ℂ) := by
  let e : Fin J.val × Fin P.val ≃ Fin (P * J).val :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm J.val P.val))
  have he (b : Fin J.val) (i : Fin P.val) : e (b, i) = blockIndex P J b i := by
    apply Fin.ext
    change i.val + P.val * b.val = b.val * P.val + i.val
    ac_rfl
  have hs := e.sum_comp F
  rw [Fintype.sum_prod_type] at hs
  simp only [he] at hs
  unfold intervalMean CodingRowsSpec.intervalAverage
  rw [← hs, ← Finset.sum_div]
  change (1 / ((P.val * J.val : ℕ) : ℂ)) * _ = _
  rw [Nat.cast_mul]
  ring

private theorem innerMean_fin (s : Fin l → ℤ) (f : ℤ → ℂ) (w : Fin l → ℤ → ℂ) (q : ℤ) :
    innerMean P.val s f w q =
      (∑ i : Fin P.val, f i.val * ∏ j, w j ((i.val : ℤ) + s j * q)) / (P.val : ℂ) := by
  unfold innerMean
  rw [blockIntegers]
  congr 1
  refine Finset.sum_bij' (fun i hi => (⟨i.toNat, by
    have h := Finset.mem_Ico.mp hi
    omega⟩ : Fin P.val)) (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro i _
    exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast i.isLt⟩
  · intro i hi
    have h := (Finset.mem_Ico.mp hi).1
    exact Int.toNat_of_nonneg h
  · simp
  · intro i hi
    rw [Int.toNat_of_nonneg (Finset.mem_Ico.mp hi).1]

private theorem primeMean_eq_expect (F : ℕ → ℝ) :
    primeMean ℝ (largePrimes P) (fun q => F q.val) =
      finiteAverage (primeBand P.val) F := by
  classical
  let e : Nat.Primes ↪ ℕ := ⟨fun q => q.val, Subtype.val_injective⟩
  have he : (largePrimes P).map e = primeBand P.val := by
    ext q
    rw [Finset.mem_map]
    change (∃ p ∈ largePrimes P, p.val = q) ↔ q ∈ (Finset.Ioc P.val (2 * P.val)).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(AffinePrediction.memLargePrimes _ _).mp hp, p.property⟩
    · rintro ⟨hq, hprime⟩
      exact ⟨⟨q, hprime⟩, (AffinePrediction.memLargePrimes _ _).mpr hq, rfl⟩
  have hs := Finset.sum_map (largePrimes P) e F
  have hc := Finset.card_map (s := largePrimes P) (f := e)
  rw [he] at hs hc
  unfold primeMean finiteAverage
  rw [Finset.expect_eq_sum_div_card, hc, hs]
  simp only [div_eq_inv_mul, mul_one]
  rfl

private theorem blockWord_eq (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (x : Sample k Aux) (b : Fin J.val) (i : Fin P.val) :
    zeroExtendWord (firstBlock D hk x b) i.val =
      zeroExtendWord (word D x ⟨0, hk⟩) (blockIndex P J b i).val := by
  have ht : (blockIndex P J b i).val < P.val * J.val := (blockIndex P J b i).isLt
  simp [zeroExtendWord, firstBlock, i.isLt, ht]
  rfl

section Classes

variable {v : Factors (l + 2)} {A : Model v} {d : CorrelationData (l + 2)}

/-- Absorb the periodic factor into the second component at the shifted site. -/
private def classWord (D : VectorPrediction A d.period B P J ν)
    (x : Sample (l + 2) Aux) (b : Fin J.val) (a : ZMod d.period.val)
    (j : Fin (l + 1)) (t : ℤ) : ℂ :=
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  (if j = 0 then
    d.weight (positiveRepresentative d.period
      (a⁻¹ * (ProfiniteInt.residue d.period.val (A.prefixModel.z x.1) +
        (b.val * P.val : ℕ) + (t : ZMod d.period.val)) - (d.shifts j.succ : ZMod d.period.val)))
   else 1) *
    zeroExtendWord (word D x j.succ) (((b.val * P.val : ℕ) : ℤ) + t)

private theorem classWord_bound (D : VectorPrediction A d.period B P J ν) (x b a j t) :
    ‖classWord D x b a j t‖ ≤ 1 := by
  unfold classWord
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (zeroExtend_bounded (AffinePrediction.wordBounded D x _) _)).trans ?_
  split_ifs
  · apply d.oneBounded
    unfold positiveRepresentative
    split_ifs with h
    · exact d.period.property
    · exact Nat.pos_of_ne_zero h
  · simp

private def phaseFactor (A : Model v) (q : Nat.Primes) (x : Sample (l + 2) Aux) : ℂ :=
  if A.prefixModel.u x.1 ≤ (q.val : ℝ) / 4 then
    ∏ j, conj (x.1.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
  else 0

omit [MeasurableSpace Aux] in
private theorem phaseFactor_bound (q : Nat.Primes) (x : Sample (l + 2) Aux) :
    ‖phaseFactor A q x‖ ≤ 1 := by
  unfold phaseFactor
  split_ifs <;> simp [norm_prod, v.unit _ _ q.property.pos]

private theorem predicted_eq_class (D : VectorPrediction A d.period B P J ν)
    (x : Sample (l + 2) Aux) (q : Nat.Primes) (hunit : IsUnit (q.val : ZMod d.period.val))
    (b : Fin J.val) (i : Fin P.val) :
    predictedArray d D (D.context.message x) x q (blockIndex P J b i) =
      phaseFactor A q x * (zeroExtendWord (firstBlock D (by omega) x b) i.val *
        ∏ j : Fin (l + 1), classWord D x b (q.val : ZMod d.period.val) j
          ((i.val : ℤ) + d.shifts j.succ * (q.val : ℤ))) := by
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  have hz :
      (q.val : ZMod d.period.val)⁻¹ *
          (ProfiniteInt.residue d.period.val (A.prefixModel.z x.1) + (b.val * P.val : ℕ) +
            (((i.val : ℤ) + d.shifts (0 : Fin (l + 1)).succ * (q.val : ℤ) : ℤ) : ZMod d.period.val)) -
          (d.shifts (0 : Fin (l + 1)).succ : ZMod d.period.val) =
        (q.val : ZMod d.period.val)⁻¹ *
          (ProfiniteInt.residue d.period.val (A.prefixModel.z x.1) +
            ((blockIndex P J b i).val : ZMod d.period.val)) := by
    have hi := ZMod.inv_mul_of_unit _ hunit
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, blockIndex, Nat.cast_add]
    linear_combination (d.shifts (0 : Fin (l + 1)).succ : ZMod d.period.val) * hi
  have harg (j : Fin (l + 1)) :
      (((b.val * P.val : ℕ) : ℤ) + ((i.val : ℤ) + d.shifts j.succ * (q.val : ℤ))) =
        ((blockIndex P J b i).val : ℤ) + (q.val : ℤ) * d.shifts j.succ := by
    simp only [blockIndex, Nat.cast_add]
    ring
  have hf : d.shifts (0 : Fin (l + 2)) = 0 := d.first_zero _ rfl
  rw [predictedArray, Fin.prod_univ_succ, hf, mul_zero, add_zero, blockWord_eq]
  change recoveryWeight A d q _ x.1 * (_ * ∏ j, _) = _
  simp only [classWord, harg, Fin.prod_univ_succ (f := fun j : Fin (l + 1) => _)]
  simp only [Fin.succ_ne_zero, ite_false, one_mul]
  rw [hz]
  unfold recoveryWeight phaseFactor
  simp only [map_add, map_natCast]
  split_ifs
  · have hzero : (⟨0, by omega⟩ : Fin (l + 2)) = 0 := Fin.ext rfl
    simp only [word, hzero]
    ring
  · simp

private theorem block_prime_bound (D : VectorPrediction A d.period B P J ν)
    (x : Sample (l + 2) Aux) (b : Fin J.val) (C : ℝ)
    (hP : d.period.val ≤ P.val)
    (hstep : ∀ (f : ℤ → ℂ) (w : Fin (l + 1) → ℤ → ℂ),
      (∀ i ∈ (blockInterval P.val).integers, ‖f i‖ ≤ 1) →
      (∀ j t, t ∈ addresses P.val (d.shifts j.succ) → ‖w j t‖ ≤ 1) →
      finiteAverage (primeBand P.val)
        (fun q => ‖innerMean P.val (fun j => d.shifts j.succ) f w q‖) ≤
          C * blockGowers (l + 2) P.val f) :
    primeMean ℝ (largePrimes P) (fun q =>
      ‖(∑ i : Fin P.val,
        predictedArray d D (D.context.message x) x q (blockIndex P J b i)) / (P.val : ℂ)‖) ≤
      (d.period.val : ℝ) * C *
        blockGowers (l + 2) P.val (zeroExtendWord (firstBlock D (by omega) x b)) := by
  classical
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  let f := zeroExtendWord (firstBlock D (by omega : 0 < l + 2) x b)
  let s : Fin (l + 1) → ℤ := fun j => d.shifts j.succ
  let H (a : ZMod d.period.val) (q : ℕ) := ‖innerMean P.val s f (classWord D x b a) q‖
  calc
    -- Only the class of q is needed. Adding the other nonnegative terms
    -- lets each class use the whole prime band.
    _ ≤ primeMean ℝ (largePrimes P) (fun q => ∑ a, H a q.val) := by
      apply prime_mono
      intro q hq
      have hpq := (AffinePrediction.memLargePrimes P q).mp hq
      have hunit := (ZMod.isUnit_iff_coprime q.val d.period.val).2
        ((q.property.coprime_iff_not_dvd).2
          (fun hd => (not_lt_of_ge (Nat.le_of_dvd d.period.property hd)) (hP.trans_lt hpq.1)))
      simp_rw [predicted_eq_class D x q hunit b]
      rw [← Finset.mul_sum, mul_div_assoc, norm_mul]
      have hi := innerMean_fin (P := P) s f (classWord D x b (q.val : ZMod d.period.val))
        (q.val : ℤ)
      rw [← hi]
      exact (mul_le_of_le_one_left (norm_nonneg _) (phaseFactor_bound q x)).trans
        (Finset.single_le_sum (fun a _ => norm_nonneg (innerMean P.val s f (classWord D x b a) q.val))
          (Finset.mem_univ (q.val : ZMod d.period.val)))
    _ = ∑ a : ZMod d.period.val, finiteAverage (primeBand P.val) (H a) := by
      rw [primeMean_eq_expect (P := P) (fun q => ∑ a, H a q)]
      simp only [finiteAverage, Finset.expect_eq_sum_div_card, ← Finset.sum_div]
      rw [Finset.sum_comm]
    _ ≤ ∑ _a : ZMod d.period.val, C * blockGowers (l + 2) P.val f := by
      apply Finset.sum_le_sum
      intro a _
      exact hstep f (classWord D x b a)
        (fun i _ => zeroExtend_bounded (fun i => AffinePrediction.wordBounded D x _ _) i)
        (fun j t _ => classWord_bound D x b a j t)
    _ = _ := by simp [ZMod.card]; ring

private theorem pointwise_bound (D : VectorPrediction A d.period B P J ν)
    (x : Sample (l + 2) Aux) (C : ℝ) (hP : d.period.val ≤ P.val)
    (hstep : ∀ (f : ℤ → ℂ) (w : Fin (l + 1) → ℤ → ℂ),
      (∀ i ∈ (blockInterval P.val).integers, ‖f i‖ ≤ 1) →
      (∀ j t, t ∈ addresses P.val (d.shifts j.succ) → ‖w j t‖ ≤ 1) →
      finiteAverage (primeBand P.val)
        (fun q => ‖innerMean P.val (fun j => d.shifts j.succ) f w q‖) ≤
          C * blockGowers (l + 2) P.val f) :
    ‖primeMean ℂ (largePrimes P) (fun q => predictedFull D q x)‖ ≤
      (d.period.val : ℝ) * C * blockMean D (by omega) 1 x := by
  let V := largePrimes P
  let T (q : Nat.Primes) (b : Fin J.val) :=
    (∑ i : Fin P.val, predictedArray d D (D.context.message x) x q (blockIndex P J b i)) /
      (P.val : ℂ)
  have hq (q : Nat.Primes) : predictedFull D q x = (∑ b, T q b) / (J.val : ℂ) :=
    interval_blocks _
  calc
    _ ≤ primeMean ℝ V (fun q => (∑ b, ‖T q b‖) / J.val) := by
      unfold primeMean
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (by positivity)
      intro q _
      rw [hq, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = (∑ b, primeMean ℝ V (fun q => ‖T q b‖)) / (J.val : ℝ) := by
      unfold primeMean
      simp only [← Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← mul_div_assoc]
    _ ≤ (∑ b : Fin J.val, (d.period.val : ℝ) * C *
        blockGowers (l + 2) P.val (zeroExtendWord (firstBlock D (by omega) x b))) / J.val :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun b _ => block_prime_bound D x b C hP hstep) (by positivity)
    _ = _ := by simp only [blockMean, pow_one, ← Finset.mul_sum, ← mul_div_assoc]

end Classes

private theorem gowers_nonneg (hk : 0 < k) (f : ℤ → ℂ) :
    0 ≤ blockGowers k P.val f :=
  Real.rpow_nonneg (LocalUniformity.Box.intervalCube_nonneg (blockInterval P.val) f hk).2 _

private theorem gowers_le_one (hk : 0 < k) (f : ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    blockGowers k P.val f ≤ 1 := by
  unfold blockGowers intervalGowers
  apply Real.rpow_le_one
    (LocalUniformity.Box.intervalCube_nonneg (blockInterval P.val) f hk).2 _ (by positivity)
  refine (Complex.re_le_norm _).trans ?_
  unfold intervalCubeMean finiteAverage
  rw [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  have hc (c : CubeTuple k) : ‖cornerProduct (fun _ => f) c.1 c.2‖ ≤ 1 := by
    unfold cornerProduct
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro ω _
    unfold LocalUniformity.CubeSpec.conjugateAt
    split_ifs <;> simpa [LocalUniformity.conjugate] using hf (position c.1 c.2 ω)
  simpa using (Finset.sum_le_sum fun c (_ : c ∈ LocalUniformity.CubeSpec.intervalCubes k
    (blockInterval P.val)) => hc c)

private theorem blockMean_bounds (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (r : ℕ) (x : Sample k Aux) : 0 ≤ blockMean D hk r x ∧ blockMean D hk r x ≤ 1 := by
  unfold blockMean
  have h (b : Fin J.val) := gowers_nonneg (P := P) hk (zeroExtendWord (firstBlock D hk x b))
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun b _ => pow_nonneg (h b) _) (by positivity)
  · apply (div_le_iff₀ (by exact_mod_cast J.property : 0 < (J.val : ℝ))).2
    have hb (b : Fin J.val) : blockGowers k P.val (zeroExtendWord (firstBlock D hk x b)) ≤ 1 :=
      gowers_le_one (P := P) hk _ (zeroExtend_bounded (fun i => AffinePrediction.wordBounded D x _ _) )
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J.val)))
      (fun b _ => pow_le_one₀ (h b) (hb b) (n := r)))

private theorem blockMean_integrable (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (r : ℕ) : Integrable (blockMean D hk r) (law A P ν) := by
  letI := D.context.auxiliary_probability
  letI := A.prefixModel.probability (cutoff P)
  haveI : IsProbabilityMeasure (law A P ν) := by unfold law; infer_instance
  apply (integrable_const (1 : ℝ)).mono'
  · apply AEMeasurable.aestronglyMeasurable
    apply NullMeasurable.aemeasurable
    change Measurable[completedSpace A P ν] (blockMean D hk r)
    let _ : MeasurableSpace (Sample k Aux) := completedSpace A P ν
    unfold blockMean blockGowers intervalGowers intervalCubeMean finiteAverage
    simp only [Finset.expect_eq_sum_div_card]
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro b _
    apply Measurable.pow_const
    apply Measurable.pow_const
    apply Complex.continuous_re.measurable.comp
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro c _
    unfold cornerProduct
    apply Finset.measurable_prod
    intro ω _
    unfold LocalUniformity.CubeSpec.conjugateAt
    have hletter : Measurable (fun x => zeroExtendWord (firstBlock D hk x b)
        (position c.1 c.2 ω)) := by
      unfold zeroExtendWord
      split_ifs
      · exact AffinePrediction.word_measurable D _ _
      all_goals exact measurable_const
    split_ifs
    · exact hletter
    · exact Complex.continuous_conj.measurable.comp hletter

  · exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (blockMean_bounds D hk r x).1]
      exact (blockMean_bounds D hk r x).2

private theorem blockMoment_bounds (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (r : ℕ) :
    0 ≤ blockMoment D hk r ∧ blockMoment D hk r ≤ 1 := by
  letI := D.context.auxiliary_probability
  letI := A.prefixModel.probability (cutoff P)
  haveI : IsProbabilityMeasure (law A P ν) := by unfold law; infer_instance
  change 0 ≤ (∫ x, blockMean D hk r x ∂law A P ν) ∧ (∫ x, blockMean D hk r x ∂law A P ν) ≤ 1
  refine ⟨integral_nonneg (fun x => (blockMean_bounds D hk r x).1), ?_⟩
  simpa using integral_mono (blockMean_integrable D hk r) (integrable_const (1 : ℝ))
    (fun x => (blockMean_bounds D hk r x).2)

private theorem power_mean (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (r : ℕ) :
    blockMoment D hk 1 ^ r ≤ blockMoment D hk r := by
  letI := D.context.auxiliary_probability
  letI := A.prefixModel.probability (cutoff P)
  haveI : IsProbabilityMeasure (law A P ν) := by unfold law; infer_instance
  have hprob : (∑ _b : Fin J.val, (J.val : ℝ)⁻¹) = 1 := by
    simp
  have hfin (x : Sample k Aux) : blockMean D hk 1 x ^ r ≤ blockMean D hk r x := by
    have h := (ApLp.finiteJensen (t := Finset.univ) (w := fun _ : Fin J.val => (J.val : ℝ)⁻¹)
      (x := fun b => blockGowers k P.val (zeroExtendWord (firstBlock D hk x b)))
      (convexOn_pow r) (fun _ _ => by positivity) hprob
      (fun _ _ => gowers_nonneg (P := P) hk _)).2
    simpa only [blockMean, pow_one, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using h
  have hpow : Integrable (fun x => blockMean D hk 1 x ^ r) (law A P ν) :=
    (integrable_const (1 : ℝ)).mono' ((blockMean_integrable D hk 1).aestronglyMeasurable.pow r)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg (blockMean_bounds D hk 1 x).1 _)]
        exact (hfin x).trans (blockMean_bounds D hk r x).2)
  exact ((ApLp.jensen (convexOn_pow r) (ae_of_all _ fun x => (blockMean_bounds D hk 1 x).1)
    (blockMean_integrable D hk 1) hpow).2).trans
      (integral_mono hpow (blockMean_integrable D hk r) hfin)

theorem largeBlocks : largeBlocksStatement := by
  intro k hk h d₀ hInj hZero
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨C, hC, P₀, hstep⟩ := AffinePrimeSteps.primeSteps
    (fun j : Fin (l + 1) => h j.succ) (by omega)
    (fun _ _ he => Fin.succ_injective _ (hInj he))
    (fun j he => Fin.succ_ne_zero j (hInj (he.trans (hZero 0 rfl).symm)))
  let K : ℝ := (d₀.val : ℝ) * C
  have hK : 0 < K := mul_pos (by exact_mod_cast d₀.property) hC
  refine ⟨K, max P₀ d₀.val, hK, ?_⟩
  intro v A d hd hp
  have hbound {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
      (D : VectorPrediction A d.period B P J ν) (hP : max P₀ d₀.val ≤ P.val) :
      ‖fullCorrelation d D‖ ≤ K * blockMoment D (by omega : 0 < l + 2) 1 := by
    have hp' : d.period.val ≤ P.val := hp.symm ▸ (le_max_right _ _).trans hP
    have hpt (x : Sample (l + 2) Aux) :=
      pointwise_bound D x C hp' (by rw [hd]; exact hstep P.val ((le_max_left _ _).trans hP))
    unfold fullCorrelation
    change ‖∫ x, primeMean ℂ (largePrimes P) (fun q => predictedFull D q x) ∂law A P ν‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := integrable_prime (largePrimes P) (predictedFull D)
      (fun q _ => predictedFull_integrable D q)
    calc
      _ ≤ ∫ x, K * blockMean D (by omega) 1 x ∂law A P ν :=
        integral_mono hi.norm ((blockMean_integrable D (by omega) 1).const_mul K)
          (fun x => by simpa only [K, hp] using hpt x)
      _ = _ := integral_const_mul K _
  refine ⟨hbound, ?_⟩
  intro B hB Aux _ P J ν D M γ hγ hγne hP hJ hM hRate hErr
  have hlow := AffineLargeCorrelation.lowerCorrelation A d B hB Aux P J ν D M γ
    hγ hP hJ hM hRate hErr
  let L (n : ℕ) := ‖fullCorrelation d (D n)‖
  let m := 2 ^ (l + 2)
  -- Extend the normalized power to a monotone function on all of ℝ.
  let F (t : ℝ) := (max 0 t / K) ^ m
  have hF : Monotone F := fun a b hab =>
    pow_le_pow_left₀ (div_nonneg (le_max_left _ _) hK.le)
      (div_le_div_of_nonneg_right (max_le_max_left _ hab) hK.le) _
  have hcont : Continuous F := by unfold F; fun_prop
  have hLn (n : ℕ) : 0 ≤ L n := norm_nonneg _
  have hLu (n : ℕ) : L n ≤ 1 := fullCorrelation_bounded (D n)
  have hcob := isCoboundedUnder_ge_of_le (x := 1) atTop hLu
  have hbelow : IsBoundedUnder (· ≥ ·) atTop L := isBoundedUnder_of ⟨0, hLn⟩
  have hbase : 0 ≤ ‖γ‖ / 2 := by positivity
  refine ⟨by positivity, ?_⟩
  calc
    (‖γ‖ / (2 * K)) ^ (2 ^ (l + 2) : ℕ) = F (‖γ‖ / 2) := by
      dsimp only [F]
      rw [max_eq_right hbase, div_div]
    _ ≤ F (liminf L atTop) := hF hlow
    _ = liminf (F ∘ L) atTop :=
      hF.map_liminf_of_continuousAt L hcont.continuousAt hcob hbelow
    _ ≤ liminf (fun n => blockMoment (D n) (by omega) m) atTop := by
      apply liminf_le_liminf
      · filter_upwards [tendsto_atTop.mp hP (max P₀ d₀.val)] with n hn
        have hb : L n / K ≤ blockMoment (D n) (by omega) 1 :=
          (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hbound (D n) hn)
        change F (L n) ≤ _
        dsimp only [F]
        rw [max_eq_right (hLn n)]
        exact (pow_le_pow_left₀ (div_nonneg (hLn n) hK.le) hb m).trans
          (power_mean (D n) (by omega) m)
      · exact isBoundedUnder_of ⟨0, fun n => by dsimp [F]; positivity⟩
      · exact isCoboundedUnder_ge_of_le (x := 1) atTop
          (fun n => (blockMoment_bounds (D n) (by omega) m).2)

end
end OrdinaryV89.AffineLargeBlocks
