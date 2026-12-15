import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineSmallRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.AffineSmallRows

open AffineSmallRowsSpec AffineModelSpec AffineRecords AffinePredictionSpec
open AffinePhaseAverageSpec AffineCubeCounts
open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec

open private prime_card_lower scale_tendsto from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

noncomputable section

abbrev blockSlots : blockSlotsType := AffineSmallRowsSpec.blockSlots
abbrev baseDensity : baseDensityType := AffineSmallRowsSpec.baseDensity
abbrev cubeArrays : cubeArraysType := @AffineSmallRowsSpec.cubeArrays
abbrev replacedDensity : replacedDensityType := @AffineSmallRowsSpec.replacedDensity
abbrev blockPowerMean : blockPowerMeanType := @AffineSmallRowsSpec.blockPowerMean
abbrev smallRowMean : smallRowMeanType := @AffineSmallRowsSpec.smallRowMean

private theorem slots_apply (P J : ℕ+) (b : Fin J.val) (j : Fin P.val) :
    blockSlots P J (b, j) = blockIndex P J b j := by
  apply Fin.ext
  change j.val + P.val * b.val = b.val * P.val + j.val
  ac_rfl

private theorem extend_bounded {L : ℕ} {f : Fin L → ℂ}
    (h : ∀ i, ‖f i‖ ≤ 1) (t : ℤ) : ‖zeroExtendWord f t‖ ≤ 1 := by
  unfold zeroExtendWord
  split
  · split
    · exact h _
    · simp
  · simp

private theorem density_factor_bound (s : ℕ) (P : ℕ+) (f : Fin P.val → ℂ)
    (j : Fin P.val) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖((P.val : ℂ) / ((cubes s P.val).card : ℂ)) *
      (∑ c ∈ cubesAtBase s P.val (j.val : ℤ),
        ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
          conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω)))‖ ≤
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by
  classical
  have hcount := (cube_count s P.val P.property).1
  have hpos : 0 < (cubes s P.val).card := by
    by_contra! h
    have hz : (cubes s P.val).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hcount
    exact (not_le_of_gt (pow_pos P.property _)) hcount
  have hbase := cubes_at_base_count s P.val (j.val : ℤ)
  have hsum : ‖∑ c ∈ cubesAtBase s P.val (j.val : ℤ),
        ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
          conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω))‖ ≤ (P.val : ℝ) ^ s := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun c _ => ?_)).trans ?_)
    · rw [Complex.norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro ω _
      unfold conjugateAt
      split <;> simpa [LocalUniformity.conjugate] using extend_bounded hf (position c.1 c.2 ω)
    · simpa using (show ((cubesAtBase s P.val (j.val : ℤ)).card : ℝ) ≤ (P.val : ℝ) ^ s by
        exact_mod_cast hbase)
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hpos : 0 < ((cubes s P.val).card : ℝ))]
  rw [← pow_succ']
  exact_mod_cast hcount

theorem density_bound : densityBoundStatement := by
  intro s P f j a a' hf
  let t : ℂ := ∑ c ∈ cubesAtBase s P.val (j.val : ℤ),
    ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
      conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω))
  let q : ℂ := (P.val : ℂ) / ((cubes s P.val).card : ℂ)
  change ‖q * a * t - q * a' * t‖ ≤ _
  have he : q * a * t - q * a' * t = (q * t) * (a - a') := by ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right (density_factor_bound s P f j hf) (norm_nonneg (a - a'))

private theorem density_zero (s : ℕ) (P : ℕ+) (f : Fin P.val → ℂ) (j : Fin P.val) :
    baseDensity s P f j 0 = 0 := by simp [baseDensity, AffineSmallRowsSpec.baseDensity]

private theorem density_measurable {Ω : Type*} [MeasurableSpace Ω] (s : ℕ) (P : ℕ+)
    (f : Ω → Fin P.val → ℂ) (j : Fin P.val) (a : Ω → ℂ)
    (hf : ∀ t, Measurable (fun x => f x t)) (ha : Measurable a) :
    Measurable (fun x => baseDensity s P (f x) j (a x)) := by
  unfold baseDensity AffineSmallRowsSpec.baseDensity
  apply Measurable.mul
  · exact ha.const_mul _
  apply Finset.measurable_sum
  intro c _
  apply Finset.measurable_prod
  intro ω _
  have he (t : ℤ) : Measurable (fun x => zeroExtendWord (f x) t) := by
    unfold zeroExtendWord
    split
    · split
      · exact hf _
      · exact measurable_const
    · exact measurable_const
  unfold conjugateAt
  split
  · exact he _
  · exact Complex.continuous_conj.measurable.comp (he _)

private theorem cubeDensity_sum (s : ℕ) (P : ℕ+) (f : Fin P.val → ℂ) :
    (∑ j : Fin P.val, baseDensity s P f j (f j)) =
      (P.val : ℂ) * intervalCubeMean (j := s) (blockInterval P.val)
        (fun _ => zeroExtendWord f) := by
  classical
  have hbase (c : CubeTuple s) (hc : c ∈ cubes s P.val) :
      0 ≤ c.1 ∧ c.1 < (P.val : ℤ) := by
    obtain ⟨i, h⟩ := c
    simpa using (mem_cubes.mp hc) (∅ : CubeVertex s)
  let site (c : CubeTuple s) : Fin P.val :=
    if h : 0 ≤ c.1 ∧ c.1 < (P.val : ℤ) then
      ⟨c.1.toNat, by omega⟩ else ⟨0, P.property⟩
  have hfilter (j : Fin P.val) :
      (cubes s P.val).filter (fun c => site c = j) = cubesAtBase s P.val (j.val : ℤ) := by
    ext c
    classical
    simp only [AffineCubeCounts.cubesAtBase, Finset.mem_filter, and_congr_right_iff]
    intro hc
    simp only [site, dite_eq_left (hbase c hc), Fin.ext_iff]
    have := (hbase c hc).1
    omega
  let g (c : CubeTuple s) := cornerProduct (fun _ => zeroExtendWord f) c.1 c.2
  have hcorner (j : Fin P.val) (c : CubeTuple s)
      (hc : c ∈ cubesAtBase s P.val (j.val : ℤ)) :
      f j * (∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
          conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω))) = g c := by
    have hj := (Finset.mem_filter.mp hc).2
    simp only [g, cornerProduct]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex s))]
    congr 1
    simp [conjugateAt, position, hj, zeroExtendWord, j.isLt]
  have hsum := Finset.sum_fiberwise (cubes s P.val) site g
  simp only [hfilter] at hsum
  calc
    _ = ((P.val : ℂ) / ((cubes s P.val).card : ℂ)) *
        ∑ j : Fin P.val, ∑ c ∈ cubesAtBase s P.val (j.val : ℤ), g c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold baseDensity AffineSmallRowsSpec.baseDensity
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (hcorner j)
    _ = _ := by
      rw [hsum]
      simp [intervalCubeMean, finiteAverage, Finset.expect, cubes, g, div_eq_mul_inv,
        NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, mul_assoc]

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

set_option maxHeartbeats 1000000 in
private theorem cube_array_identity (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) :
    intervalMean ℂ P J (cubeArrays D hk (D.context.message x) x) =
      blockPowerMean D hk x := by
  classical
  unfold intervalMean CodingRowsSpec.intervalAverage
  rw [← (blockSlots P J).sum_comp, Fintype.sum_prod_type]
  have he (b : Fin J.val) (j : Fin P.val) :
      cubeArrays D hk (D.context.message x) x (blockSlots P J (b, j)) =
        baseDensity k P (firstBlock D hk x b) j (firstBlock D hk x b j) := by
    unfold cubeArrays AffineSmallRowsSpec.cubeArrays
    rw [Equiv.symm_apply_apply, slots_apply]
    rfl
  simp_rw [he]
  change (1 / ((P * J).val : ℂ)) *
    (∑ b : Fin J.val, ∑ j : Fin P.val,
      baseDensity k P (firstBlock D hk x b) j (firstBlock D hk x b j)) = _
  simp_rw [cubeDensity_sum, (AffineCubeCs.intervalCube_power (blockInterval P.val) _ hk).2.2]
  rw [← Finset.mul_sum]
  change _ = finiteAverage Finset.univ (fun b : Fin J.val => _)
  simp only [blockGowers, finiteAverage,
    Finset.expect, Finset.card_univ, Fintype.card_fin, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast]
  rw [← mul_assoc]
  change (1 / ((P.val * J.val : ℕ) : ℂ)) * (P.val : ℂ) * _ = _
  push_cast
  have hp : (P.val : ℂ) ≠ 0 := by exact_mod_cast P.property.ne'
  have hj : (J.val : ℂ) ≠ 0 := by exact_mod_cast J.property.ne'
  field_simp

theorem cube_array : cubeArrayStatement := by
  intro k v Aux _ A d₀ B P J ν D hk
  refine ⟨fun m i => ?_, fun m x i => ?_, cube_array_identity D hk⟩
  · exact @density_measurable _ D.context.background k P _ _ _
      (fun j => D.decode_measurable _ _ _) (D.decode_measurable _ _ _)
  · unfold AffineSmallRowsSpec.cubeArrays
    simpa only [density_zero, sub_zero] using
      (density_bound k P _ _ _ 0 (fun j => D.decode_bounded _ _ _ _)).trans
        (mul_le_of_le_one_right (by positivity) (by simpa using D.decode_bounded m x ⟨0, hk⟩ i))

private theorem norm_weighted_sub_le {ι : Type*} (S : Finset ι)
    (a : ℂ) (f g : ι → ℂ) (e : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ S, ‖f i - g i‖ ≤ C * e i) :
    ‖a * (∑ i ∈ S, f i) - a * (∑ i ∈ S, g i)‖ ≤
      C * (‖a‖ * ∑ i ∈ S, e i) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, mul_left_comm C, Finset.mul_sum S e C]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (norm_nonneg _)

theorem replacement_bound : replacementBoundStatement := by
  intro k v Aux _ A d₀ B P J ν D hk x
  classical
  have hp (i : Fin (P * J).val) :
      ‖cubeArrays D hk (D.context.message x) x i - replacedDensity D hk x i‖ ≤
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) * discrepancy D x i := by
    refine (density_bound k P _ _ _ _ (fun j => D.decode_bounded _ _ _ _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum (fun j _ => norm_nonneg
      (word D x j i - AffineFieldsSpec.shiftedProjectedReading A j i.val x.1))
        (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  unfold AffineSmallRowsSpec.smallRowMean primeMean
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    norm_weighted_sub_le (smallPrimes B P) (1 / ((smallPrimes B P).card : ℂ))
      (fun r => rowMean ℂ P J r (A.prefixModel.z x.1) (cubeArrays D hk (D.context.message x) x))
      (fun r => rowMean ℂ P J r (A.prefixModel.z x.1) (replacedDensity D hk x))
      (fun r => rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy D x))
      (((k + 1 : ℕ) : ℝ) ^ (k + 1)) (fun r _ => by
        let : NeZero r.val := ⟨r.property.ne_zero⟩
        simpa only [rowMean, CodingRowsSpec.rowAverage, norm_div, Complex.norm_natCast] using
          norm_weighted_sub_le
            (CodingRowsSpec.rowIndices (P * J).val r.val (A.prefixModel.z x.1))
            ((r.val : ℂ) / ((P * J).val : ℂ)) _ _ (discrepancy D x) _ (fun i _ => hp i))

private theorem prefix_ac_reference :
    A.prefixModel.M (cutoff P) ≪ AffineFieldsSpec.reference A := by
  let T := A.prefixModel.toPrefixData
  have h := CodingRaw.restrictRaw T (cutoff P)
  have hp : ENNReal.ofReal (cutoff P).val ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr (cutoff P).property
  have h₁ : T.M (cutoff P) ≪ CodingRawSpec.raw T := by
    intro s hs
    have he := congrArg (fun μ : Measure (PositiveRecord k) => μ s) h
    have hz := (Measure.restrict_le_self (μ := CodingRawSpec.raw T) (s := T.cutoffEvent (cutoff P))).absolutelyContinuous hs
    have hz' : ENNReal.ofReal (cutoff P).val * T.M (cutoff P) s = 0 := he.symm.trans hz
    exact (mul_eq_zero.mp hz').resolve_left hp
  refine h₁.trans (withDensity_absolutelyContinuous' ?_ ?_)
  · exact (A.prefixModel.measurable_u.neg.exp.ennreal_ofReal).aemeasurable
  · exact ae_of_all _ fun x => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

private theorem projected_measurable_bound (D : VectorPrediction A d₀ B P J ν)
    (j : Fin k) (i : ℕ) :
    let z := fun x : Sample k Aux => AffineFieldsSpec.shiftedProjectedReading A j (i : ℤ) x.1
    AEMeasurable z (law A P ν) ∧ ∀ᵐ x ∂law A P ν, ‖z x‖ ≤ 1 := by
  dsimp only
  let F : PositiveRecord k → ℂ := AffineFieldsSpec.projectedReading A j
  have hm : Measurable[AffineFieldsSpec.completedSpace A] F :=
    stronglyMeasurable_condExp.measurable.mono (AffineFields.testField_le_completedSpace A) le_rfl
  have ha : AEMeasurable F (AffineFieldsSpec.reference A) :=
    (show NullMeasurable F (AffineFieldsSpec.reference A) from hm).aemeasurable
  have hb : ∀ᵐ y ∂AffineFieldsSpec.reference A, ‖F y‖ ≤ 1 := by
    rw [← (AffineFieldsSpec.reference A).ae_completion]
    exact ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ fun y =>
      (y.val.2.2.2 j 1 0).property)
  have hs := (A.prefixModel.shift_preserves (cutoff P)).iterate i
  have he : (AffineFieldsSpec.shiftAt A (i : ℤ)) =
      ((A.prefixModel.S : PositiveRecord k → PositiveRecord k)^[i]) := by
    simp [AffineFieldsSpec.shiftAt, Equiv.Perm.coe_pow]
  simp only [AffineFieldsSpec.shiftedProjectedReading, he, Function.comp_apply]
  have hmap := hs.comp (AffinePrediction.law_fst D.context)
  exact ⟨(ha.mono_ac prefix_ac_reference).comp_quasiMeasurePreserving hmap.quasiMeasurePreserving,
    hmap.quasiMeasurePreserving.ae (prefix_ac_reference.ae_le hb)⟩

private theorem sample_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (C : PredictionContext A d₀ B P ν) (f : Sample k Aux → E) (R : ℝ)
    (hm : AEMeasurable f (law A P ν)) (hb : ∀ᵐ x ∂law A P ν, ‖f x‖ ≤ R) :
    Integrable f (law A P ν) := by
  let _ := C.auxiliary_probability
  let _ := A.prefixModel.probability (cutoff P)
  let : IsProbabilityMeasure (law A P ν) := by unfold law; infer_instance
  exact (integrable_const R).mono' hm.aestronglyMeasurable hb

private theorem row_integrable (K : Type*) [RCLike K]
    (p : Nat.Primes) (f : Sample k Aux → Fin (P * J).val → K)
    (hf : ∀ i, Integrable (fun x => f x i) (law A P ν)) :
    Integrable (fun x => rowMean K P J p (A.prefixModel.z x.1) (f x)) (law A P ν) := by
  classical
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let S (i : Fin (P * J).val) := {x : Sample k Aux |
    ProfiniteInt.Divides p.val (A.prefixModel.z x.1 + (i.val : ProfiniteInt))}
  have hs (i) : MeasurableSet (S i) :=
    (((ProfiniteInt.continuous_residue p.val).comp (continuous_id.add continuous_const)).measurable.comp
      (A.prefixModel.measurable_z.comp measurable_fst)) (measurableSet_singleton 0)
  have hi := (integrable_finsetSum Finset.univ (fun i _ => (hf i).indicator (hs i))).const_mul
    ((p.val : K) / ((P * J).val : K))
  simpa only [rowMean, CodingRowsSpec.rowAverage, CodingRowsSpec.rowIndices,
    Finset.sum_filter, S, Set.indicator, Set.mem_ofPred_eq] using hi

private theorem prime_rows_integrable (K : Type*) [RCLike K] (V : Finset Nat.Primes)
    (f : Sample k Aux → Fin (P * J).val → K)
    (hf : ∀ i, Integrable (fun x => f x i) (law A P ν)) :
    Integrable (fun x => primeMean K V (fun p => rowMean K P J p (A.prefixModel.z x.1) (f x)))
      (law A P ν) :=
  (integrable_finsetSum V (fun p _ => row_integrable K p f hf)).const_mul _

private theorem discrepancy_integrable (D : VectorPrediction A d₀ B P J ν)
    (i : Fin (P * J).val) : Integrable (fun x => discrepancy D x i) (law A P ν) := by
  apply integrable_finsetSum
  intro j _
  obtain ⟨hz, hz'⟩ := projected_measurable_bound D j i.val
  have hw : Integrable (fun x => word D x j i) (law A P ν) :=
    sample_integrable D.context _ 1
      (show NullMeasurable (fun x => word D x j i) (law A P ν) from
        AffinePrediction.word_measurable D j i).aemeasurable
      (ae_of_all _ fun x => D.decode_bounded _ _ _ _)
  exact (hw.sub (sample_integrable D.context _ 1 hz hz')).norm

private theorem array_integrable (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (i : Fin (P * J).val) :
    Integrable (fun x => cubeArrays D hk (D.context.message x) x i) (law A P ν) := by
  let T := NullMeasurableSpace (Sample k Aux) (law A P ν)
  have hdecode : Measurable (fun p : T × Fin D.context.messageCount.val =>
      cubeArrays D hk p.2 p.1 i) :=
    measurable_from_prod_countable_left fun m =>
      ((cube_array D hk).1 m i).mono D.context.background_le le_rfl
  have hm : NullMeasurable (fun x => cubeArrays D hk (D.context.message x) x i) (law A P ν) :=
    hdecode.comp (measurable_id.prodMk D.context.message_measurable)
  exact sample_integrable D.context _ _ hm.aemeasurable
    (ae_of_all _ fun x => (cube_array D hk).2.1 _ x i)

private theorem replaced_integrable (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (i : Fin (P * J).val) : Integrable (fun x => replacedDensity D hk x i) (law A P ν) := by
  let T := NullMeasurableSpace (Sample k Aux) (law A P ν)
  let bj := (blockSlots P J).symm i
  let z : T → ℂ := fun x =>
    AffineFieldsSpec.shiftedProjectedReading A ⟨0, hk⟩ (i.val : ℤ) x.1
  obtain ⟨hz, hb⟩ := projected_measurable_bound D ⟨0, hk⟩ i.val
  have hm : Measurable (fun x : T => baseDensity k P (firstBlock D hk x bj.1) bj.2 (z x)) :=
    density_measurable k P _ _ _ (fun j => AffinePrediction.word_measurable D _ _)
      hz.nullMeasurable
  refine sample_integrable D.context _ (((k + 1 : ℕ) : ℝ) ^ (k + 1))
      (show NullMeasurable _ (law A P ν) from hm).aemeasurable ?_
  filter_upwards [hb] with x hx
  have hx' : ‖z x - 0‖ ≤ 1 := by simpa [z] using hx
  change ‖baseDensity k P (firstBlock D hk x bj.1) bj.2 (z x)‖ ≤ _
  simpa only [density_zero, sub_zero] using
    (density_bound k P (firstBlock D hk x bj.1) bj.2 (z x) 0
      (fun j => D.decode_bounded _ _ _ _)).trans
      (mul_le_of_le_one_right (by positivity) hx')

private theorem smallRow_nonneg (z : ProfiniteInt) (V : Finset Nat.Primes)
    (f : Fin (P * J).val → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ primeMean ℝ V (fun p => rowMean ℝ P J p z f) := by
  unfold primeMean rowMean CodingRowsSpec.rowAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i))

set_option maxHeartbeats 1000000 in
theorem small_rows : smallRowsStatement := by
  intro k v A d₀ B hB hk Aux _ P J ν D M hP hJ hsupport hrate herr
  dsimp only
  let hk' : 0 < k := by omega
  let F := fun n x => cubeArrays (D n) hk' ((D n).context.message x) x
  let G := fun n x => replacedDensity (D n) hk' x
  let z := fun n (x : Sample k (Aux n)) => A.prefixModel.z x.1
  let μ := fun n => law A (P n) (ν n)
  let C : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1)
  let R := fun n (x : Sample k (Aux n)) =>
    primeMean ℝ (smallPrimes B (P n)) (fun r =>
      rowMean ℝ (P n) (J n) r (z n x) (discrepancy (D n) x))
  let AF : ∀ n, Arrays (D n).context (J n) := fun n =>
    ⟨fun m x _ i => cubeArrays (D n) hk' m x i, fun m _ i => (cube_array (D n) hk').1 m i⟩
  have hphase := AffinePhaseAverage.phaseAverage A d₀ B hB Aux P J ν
    (fun n => (D n).context) AF M hP hJ hsupport hrate
    ⟨C, fun n => ae_of_all _ fun x _ i => (cube_array (D n) hk').2.1 _ x i⟩ false
  have hf (n) : Integrable (fun x => smallRowMean (B := B) (z n x) (F n x)) (μ n) :=
    prime_rows_integrable ℂ _ _ (array_integrable (D n) hk')
  have hi (n) : Integrable (fun x => intervalMean ℂ (P n) (J n) (F n x)) (μ n) :=
    (integrable_finsetSum Finset.univ fun i _ => array_integrable (D n) hk' i).const_mul _
  have hp (n) : Integrable (fun x => smallRowMean (B := B) (z n x) (G n x)) (μ n) :=
    prime_rows_integrable ℂ _ _ (replaced_integrable (D n) hk')
  have hR (n) : Integrable (R n) (μ n) :=
    prime_rows_integrable ℝ _ _ (discrepancy_integrable (D n))
  constructor
  · obtain ⟨c, hc, hcard⟩ := prime_card_lower (B := B) (by have := hB.1; omega) false
    apply squeeze_zero_norm' _ hphase
    filter_upwards [hP.eventually hcard, tendsto_atTop.mp (scale_tendsto P hP) 1] with n hn hs
    have hc' : 0 < (smallPrimes B (P n)).card := by
      have h := hn (P n) rfl
      change _ ≤ ((smallPrimes B (P n)).card : ℝ) at h
      exact_mod_cast (mul_pos hc (show 0 < _ by linarith only [hs])).trans_le h
    have hne : ((smallPrimes B (P n)).card : ℂ) ≠ 0 := by exact_mod_cast hc'.ne'
    simp_rw [← (cube_array (D n) hk').2.2]
    rw [← integral_sub (hf n) (hi n)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    unfold AffinePhaseAverageSpec.error
    congr 1
    funext x
    simp only [primeFamily, Bool.false_eq_true, ite_false, AF, F, z,
      AffineSmallRowsSpec.smallRowMean, primeMean, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
  · have he : Tendsto (fun n => C * combinedError (D n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul herr
    apply squeeze_zero_norm _ he
    intro n
    rw [← integral_sub (hf n) (hp n)]
    refine (norm_integral_le_of_norm_le ((hR n).const_mul C)
      (ae_of_all _ (replacement_bound (D n) hk'))).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold combinedError
    apply le_add_of_nonneg_left
    exact integral_nonneg fun x => smallRow_nonneg _ _ _ fun i =>
      Finset.sum_nonneg fun j _ => norm_nonneg _

end
end OrdinaryV89.AffineSmallRows
