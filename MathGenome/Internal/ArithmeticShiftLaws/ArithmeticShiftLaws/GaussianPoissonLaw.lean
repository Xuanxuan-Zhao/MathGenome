import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianPoissonLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountTruncation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PoissonMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MomentLimit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators NNReal ENNReal RealInnerProductSpace

namespace ArithmeticShiftLaws

noncomputable section

abbrev primitiveGaussianPoisson := GaussianPoissonLawSpec.primitiveGaussianPoisson
abbrev markedGaussianPoisson := GaussianPoissonLawSpec.markedGaussianPoisson
abbrev markedGaussianPoissonTarget := GaussianPoissonLawSpec.markedGaussianPoissonTarget

open CountModelSpec ResidueMomentsSpec
open private sample_real from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueMoments
open private countVector_inner countVector_closedEmbedding integrable_powers_of_exp from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MomentLimit
open private measurable_boundedCounts boundedCounts poisson_factorial from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PoissonMoments
open private countTruncation_pos inverseSqrtCount affine_pos_of_large primeValEmbedding
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountTruncation

private theorem countTruncationPower_div (k : ℕ) :
    Tendsto (fun N : ℕ => countTruncationLevel N ^ k / (N : ℝ)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun N => (k : ℝ) *
      (Real.log (countTruncationLevel N) / Real.log N)) atTop (𝓝 0) := by
    simpa using countTruncationSubpower.const_mul (k : ℝ)
  have hsmall := hratio.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hbound : ∀ᶠ N : ℕ in atTop, countTruncationLevel N ^ k / (N : ℝ) ≤
      (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ),
      reciprocalCountDiverges.eventually_gt_atTop 0] with N hsmall hN hB
    have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNp : 0 < (N : ℝ) := zero_lt_one.trans hN'
    have hlog := Real.log_pos hN'
    have hpos := countTruncation_pos (show 0 < N by omega) hB
    have hle : countTruncationLevel N ^ k ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      apply Real.log_le_log_iff (by positivity) (by positivity) |>.mp
      rw [Real.log_pow, Real.log_rpow hNp]
      have hh := (div_lt_iff₀ hlog).mp
        (show (k : ℝ) * Real.log (countTruncationLevel N) / Real.log N < 1 / 2 by
          rw [mul_div_assoc]
          exact hsmall)
      linarith
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / N := div_le_div_of_nonneg_right hle hNp.le
      _ = _ := by
        nth_rw 2 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hNp]
        norm_num
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      reciprocalCountDiverges.eventually_gt_atTop 0] with N hN hB
    exact div_nonneg (pow_nonneg (countTruncation_pos (by omega) hB).le _) (by positivity)
  · exact hbound
  · exact (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop

private def countMonomialFactors {S : Finset ℚ} (v : ℚ → ℝ) (k : ℕ) (e : S → ℕ) :
    List ((ℚ → ℝ) ⊕ ℚ) :=
  List.replicate k (.inl v) ++
    (Finset.univ : Finset S).toList.flatMap (fun s => List.replicate (e s) (.inr s.val))

private theorem countMonomialFactors_prod {S : Finset ℚ} (v : ℚ → ℝ) (k : ℕ)
    (e : S → ℕ) (g : ((ℚ → ℝ) ⊕ ℚ) → ℝ) :
    ((countMonomialFactors v k e).map g).prod =
      g (.inl v) ^ k * ∏ s : S, g (.inr s.val) ^ e s := by
  simp only [countMonomialFactors, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate]
  congr 1
  rw [List.map_flatMap]
  rw [List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
  exact Finset.prod_map_toList (Finset.univ : Finset S) (fun s => g (.inr s.val) ^ e s)

private theorem countMonomialFactors_mem {S : Finset ℚ} (v : ℚ → ℝ) (k : ℕ)
    (e : S → ℕ) {s : ℚ} (h : Sum.inr s ∈ countMonomialFactors v k e) : s ∈ S := by
  simp only [countMonomialFactors, List.mem_append, List.mem_replicate, List.mem_flatMap,
    Sum.inr.injEq, reduceCtorEq, and_false, false_or] at h
  obtain ⟨i, _, _, rfl⟩ := h
  exact i.property

private def truncatedObservation (θ : ℝ) (N : ℕ) (q : ℕ+) (S : Finset ℚ) (n : ℕ) :
    (S → ℝ) × (S → ℕ) :=
  (fun s => truncatedCountSum N q S (some θ) (fun t => if t = s.val then 1 else 0) n,
   fun s => (primitiveGaussianPoisson θ N n).2 s)

private theorem truncatedObservation_linear (θ : ℝ) (N : ℕ) (q : ℕ+) (S : Finset ℚ)
    (v : ℚ → ℝ) (n : ℕ) :
    (∑ s : S, v s.val * (truncatedObservation θ N q S n).1 s) =
      truncatedCountSum N q S (some θ) v n := by
  simp only [truncatedObservation, CountModelSpec.truncatedCountSum, ← mul_div_assoc,
    ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp only [CountModelSpec.countPrimeContribution, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he (s : S) :
      v s.val * ((if t = s.val then (1 : ℝ) else 0) *
        (primitivePrimeHit t p n - 1 / (p.val : ℝ))) =
      if s = ⟨t, ht⟩ then v t * (primitivePrimeHit t p n - 1 / (p.val : ℝ)) else 0 := by
    split_ifs with h₁ h₂ h₂
    · simp [h₁]
    · exact False.elim (h₂ (Subtype.ext h₁.symm))
    · exact False.elim (h₁ (congrArg Subtype.val h₂).symm)
    · simp
  simp_rw [he]
  simp

private theorem cast_signedBand (θ : ℝ) (N n : ℕ) (s : ℚ) :
    ((primitiveGaussianPoisson θ N n).2 s : ℝ) =
      CoreSpec.signedExtension (0 : ℝ)
        (fun m => (CountRowsSpec.poissonPrimeCount θ N m : ℝ))
        (ScaleReadingsSpec.primitiveArgument s n) := by
  unfold primitiveGaussianPoisson GaussianPoissonLawSpec.primitiveGaussianPoisson
    CoreSpec.signedExtension
  by_cases h : 0 < ScaleReadingsSpec.primitiveArgument s n <;> simp [h]

private theorem measurable_modelTruncated (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ)
    (v : ℚ → ℝ) :
    Measurable (modelTruncatedCountSum N q S (some θ) v) := by
  unfold modelTruncatedCountSum
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro p _
  exact (Measurable.of_discrete : Measurable (fun a : ZMod p.val =>
    countPrimeContribution S v p a.val)).comp (measurable_pi_apply p)

private theorem measurable_modelBand (θ : ℝ) (N : ℕ) (S : Finset ℚ) :
    Measurable (fun R (s : S) => modelPoissonPrimeCount θ N s.val R) := by
  exact (Measurable.of_eval fun s : S =>
    (Measurable.of_discrete : Measurable (Fin.val : Fin _ → ℕ)).comp
      ((measurable_pi_apply s).comp (measurable_boundedCounts θ N S)))

private theorem modelCountMonomialLimit (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (S : Finset ℚ)
    (v : ℚ → ℝ) (k : ℕ) (e : S → ℕ) :
    Tendsto (fun N =>
      ∫ R, modelTruncatedCountSum N q S (some (θ : ℝ)) v R ^ k *
        ∏ s : S, (modelPoissonPrimeCount θ N s.val R : ℝ) ^ e s
        ∂independentPrimeResidues.toMeasure) atTop
      (𝓝 ((∫ x, x ^ k ∂gaussianReal 0 (Real.toNNReal (∑ s ∈ S, v s ^ 2))) *
        ∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ e s
          ∂Measure.pi (fun _ : S => poissonMeasure θ))) := by
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hG := modelGaussianMoments q S (some (θ : ℝ)) v k
    (fun t ht => Option.some.inj ht ▸ hθ')
  have hQ := PoissonMoments.bandOrdinaryMoments (θ : ℝ) hθ' S e
  refine (hG.mul hQ).congr fun N => ?_
  have hpow : Measurable (fun x : ℝ => x ^ k) := by fun_prop
  have hprod : Measurable (fun x : S → ℕ => ∏ s : S, (x s : ℝ) ^ e s) := .of_discrete
  have h := (PoissonMoments.bandIndependent (θ : ℝ) N q S v).symm.comp hpow hprod
  exact (h.integral_fun_mul_eq_mul_integral
    (hpow.comp (measurable_modelTruncated N q S θ v)).aestronglyMeasurable
    (hprod.comp (measurable_modelBand θ N S)).aestronglyMeasurable).symm

private theorem cellCountMonomialLimit (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u)
    (S : Finset ℚ) (v : ℚ → ℝ) (k : ℕ) (e : S → ℕ) :
    Tendsto (fun N =>
      ∫ n, truncatedCountSum N q S (some (θ : ℝ)) v n ^ k *
        ∏ s : S, ((primitiveGaussianPoisson θ N n).2 s : ℝ) ^ e s
        ∂(countSampleLaw N q a (Ioo l u)).toMeasure) atTop
      (𝓝 ((∫ x, x ^ k ∂gaussianReal 0 (Real.toNNReal (∑ s ∈ S, v s ^ 2))) *
        ∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ e s
          ∂Measure.pi (fun _ : S => poissonMeasure θ))) := by
  let F := countMonomialFactors v k e
  have hex : ∃ x ∈ Ioo l u, ∃ y ∈ Ioo l u, x < y :=
    ⟨(2*l+u)/3, ⟨by linarith, by linarith⟩, (l+2*u)/3, ⟨by linarith, by linarith⟩,
      by linarith⟩
  obtain ⟨C, hC, herror⟩ := residueMixedMoments q a (Ioo l u) ordConnected_Ioo
    (Ioo_subset_Ioo hl hu) hex S (θ : ℝ) (by exact_mod_cast hθ) true F
    (fun _ => countMonomialFactors_mem v k e)
  have heq (N : ℕ) (n : ℕ) :
      ((F.map (fun f => integerFactor N q S θ true f n)).prod) =
        truncatedCountSum N q S (some (θ : ℝ)) v n ^ k *
          ∏ s : S, ((primitiveGaussianPoisson θ N n).2 s : ℝ) ^ e s := by
    rw [countMonomialFactors_prod]
    simp [integerFactor, cast_signedBand]
  have hmodel (N : ℕ) (R : PrimeResidues) :
      ((F.map (fun f => modelFactor N q S θ true f R)).prod) =
        modelTruncatedCountSum N q S (some (θ : ℝ)) v R ^ k *
          ∏ s : S, (modelPoissonPrimeCount θ N s.val R : ℝ) ^ e s := by
    rw [countMonomialFactors_prod]
    rfl
  have herr := (countTruncationPower_div F.length).const_mul C
  rw [mul_zero] at herr
  refine (modelCountMonomialLimit θ hθ q S v k e).congr_dist (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ herr)
  filter_upwards [herror] with N hN
  simpa only [heq, hmodel, Real.dist_eq, abs_sub_comm, mul_div_assoc] using hN

private theorem integrable_countCell (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (f : ℕ → ℝ) : Integrable f (countSampleLaw N q a I).toMeasure := by
  change Integrable f (CountModelSpec.countSampleLaw N q a I).toMeasure
  unfold CountModelSpec.countSampleLaw
  by_cases h : (CountModelSpec.countSampleSet N q a I).Nonempty
  · erw [dite_eq_left h]
    change Integrable f (Measure.uniformOfFinset (CountModelSpec.countSampleSet N q a I))
    rw [Measure.uniformOfFinset, integrable_finsetSum_measure]
    exact fun n _ => (integrable_dirac (by simp)).smul_measure (by finiteness)
  · erw [dite_eq_right h]
    exact integrable_dirac (by simp)

private theorem integral_countCell (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (hne : (countSampleSet N q a I).Nonempty) (f : ℕ → ℝ) :
    ∫ n, f n ∂(countSampleLaw N q a I).toMeasure =
      (∑ n ∈ countSampleSet N q a I, f n) / (countSampleSet N q a I).card := by
  change (∫ n, f n ∂(CountModelSpec.countSampleLaw N q a I).toMeasure) = _
  unfold CountModelSpec.countSampleLaw
  erw [dite_eq_left (show (CountModelSpec.countSampleSet N q a I).Nonempty from hne)]
  change (∫ n, f n ∂Measure.uniformOfFinset (CountModelSpec.countSampleSet N q a I)) = _
  rw [Measure.uniformOfFinset]
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac, div_eq_mul_inv, mul_comm, Finset.sum_mul]
  · exact fun n _ => (integrable_dirac (by simp)).smul_measure (by finiteness)

private theorem poissonPowerIntegrable (θ : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ) ^ k) (poissonMeasure θ) := by
  have h (j : ℕ) : Integrable (fun n : ℕ => (n.descFactorial j : ℝ)) (poissonMeasure θ) :=
    (poisson_factorial θ j).1
  convert integrable_finsetSum (Finset.range (k + 1))
    (fun j _ => (h j).const_mul (Nat.stirlingSecond k j : ℝ)) using 1
  ext n
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k

private theorem gaussianLinearPowerIntegrable {ι : Type} [Fintype ι] (v : ι → ℝ) (k : ℕ) :
    Integrable (fun x : ι → ℝ => (∑ i, v i * x i) ^ k)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have hm : Measurable (fun x : ι → ℝ => ∑ i, v i * x i) := by fun_prop
  have h := (integrable_map_measure (μ := Measure.pi (fun _ : ι => gaussianReal 0 1))
    (g := fun x : ℝ => x ^ k) (f := fun x : ι → ℝ => ∑ i, v i * x i)
    (by fun_prop) hm.aemeasurable).mp
  apply h
  rw [gaussianProjectionLaw]
  apply integrable_powers_of_exp (V := fun x : ℝ => x) measurable_id
  simpa only [one_mul] using integrable_exp_mul_abs
    (X := fun x : ℝ => x) (t := 1) (integrable_exp_mul_gaussianReal (μ := 0) (v := ∑ i, ((v i) ^ 2).toNNReal) (1 : ℝ))
    (by simpa only [neg_mul, one_mul] using (integrable_exp_mul_gaussianReal
      (μ := 0) (v := ∑ i, ((v i) ^ 2).toNNReal) (-1 : ℝ)))

private theorem targetCountMonomial (θ : ℝ≥0) (S : Finset ℚ)
    (v : ℚ → ℝ) (k : ℕ) (e : S → ℕ) :
    (∫ z, (∑ s : S, v s.val * z.1 s) ^ k * ∏ s : S, (z.2 s : ℝ) ^ e s
      ∂(gaussianPoissonTarget S S θ).toMeasure) =
      (∫ x, x ^ k ∂gaussianReal 0 (Real.toNNReal (∑ s ∈ S, v s ^ 2))) *
        ∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ e s
          ∂Measure.pi (fun _ : S => poissonMeasure θ) := by
  rw [gaussianPoissonTarget, ProbabilityMeasure.coe_mk,
    integral_prod_mul (fun x : S → ℝ => (∑ s : S, v s.val * x s) ^ k)
      (fun x : S → ℕ => ∏ s : S, (x s : ℝ) ^ e s)]
  congr 1
  rw [← Finset.sum_coe_sort (s := S)]
  rw [Real.toNNReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [← gaussianProjectionLaw (fun s : S => v s.val)]
  have hm : Measurable (fun x : S → ℝ => ∑ i : S, v i.val * x i) := by fun_prop
  exact (integral_map hm.aemeasurable ((continuous_id.pow k).aestronglyMeasurable)).symm

private theorem prod_eq_countPowers {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → κ) (g : κ → ℝ) :
    (∏ i, g (p i)) = ∏ j, g j ^ ((Finset.univ.filter fun i => p i = j).card) := by
  classical
  rw [← Finset.prod_fiberwise' Finset.univ p g]
  simp only [Finset.prod_const]

private theorem truncatedCellLaw (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) (S : Finset ℚ) :
    Tendsto (fun N => (countSampleLaw N q a (Ioo l u)).map
      (truncatedObservation θ N q S)) atTop (𝓝 (gaussianPoissonTarget S S θ)) := by
  classical
  apply gaussianPoissonMomentLimit θ
  · intro N b k
    have hc := (countVector_closedEmbedding (ι := S) (κ := S)).continuous
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure (by
          exact ((continuous_const.inner hc).pow k).aestronglyMeasurable)
          Measurable.of_discrete.aemeasurable).mpr (integrable_countCell N q a _ _)
  intro b k
  let v (s : ℚ) := if hs : s ∈ S then b (Sum.inl ⟨s, hs⟩) else 0
  let X := (S → ℝ) × (S → ℕ)
  let G (z : X) := ∑ s : S, v s.val * z.1 s
  let W (s : Option S) := s.elim 1 (fun s => b (Sum.inr s))
  let H (z : X) (s : Option S) := s.elim (G z) (fun s => (z.2 s : ℝ))
  let C (p : Fin k → Option S) := ∏ i, W (p i)
  let E (p : Fin k → Option S) (s : Option S) :=
    (Finset.univ.filter fun i => p i = s).card
  let M (p : Fin k → Option S) (z : X) :=
    G z ^ E p none * ∏ s : S, (z.2 s : ℝ) ^ E p (some s)
  have hexpand (z : X) : ⟪b, countVectorEmbedding z⟫ ^ k =
      ∑ p : Fin k → Option S, C p * M p z := by
    have heq : ⟪b, countVectorEmbedding z⟫ = ∑ s : Option S, W s * H z s := by
      rw [countVector_inner, Fintype.sum_option]
      simp [W, H, G, v]
    rw [heq, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.prod_mul_distrib, prod_eq_countPowers p (H z), Fintype.prod_option]
    rfl
  have hG : ∀ N n, G (truncatedObservation θ N q S n) =
      truncatedCountSum N q S (some (θ : ℝ)) v n :=
    fun N n => truncatedObservation_linear θ N q S v n
  have hMeas (N : ℕ) : Measurable (truncatedObservation θ N q S) := .of_discrete
  have htarget (p : Fin k → Option S) :
      Integrable (M p) (gaussianPoissonTarget S S θ).toMeasure :=
    (gaussianLinearPowerIntegrable (fun s : S => v s.val) (E p none)).mul_prod
      (Integrable.fintype_prod fun s => poissonPowerIntegrable θ (E p (some s)))
  have htargetEq : (∫ z, ⟪b, countVectorEmbedding z⟫ ^ k
      ∂(gaussianPoissonTarget S S θ).toMeasure) = ∑ p, C p *
        ∫ z, M p z ∂(gaussianPoissonTarget S S θ).toMeasure := by
    simp only [hexpand]
    rw [integral_finsetSum Finset.univ (fun p _ => (htarget p).const_mul (C p))]
    simp only [integral_const_mul]
    rfl
  have hcellEq (N : ℕ) :
      (∫ z, ⟪b, countVectorEmbedding z⟫ ^ k
        ∂((countSampleLaw N q a (Ioo l u)).map (truncatedObservation θ N q S)).toMeasure) =
      ∑ p, C p * ∫ n, M p (truncatedObservation θ N q S n)
        ∂(countSampleLaw N q a (Ioo l u)).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hMeas N).aemeasurable]
    · simp only [hexpand]
      rw [integral_finsetSum Finset.univ (fun p _ => integrable_countCell N q a _ _)]
      simp only [integral_const_mul]
    · exact ((continuous_const.inner (countVector_closedEmbedding (ι := S) (κ := S)).continuous).pow k).aestronglyMeasurable
  simp_rw [hcellEq, htargetEq]
  apply tendsto_finsetSum
  intro p _
  apply Tendsto.const_mul
  have hM (N n : ℕ) : M p (truncatedObservation θ N q S n) =
      truncatedCountSum N q S (some (θ : ℝ)) v n ^ E p none *
        ∏ s : S, ((primitiveGaussianPoisson θ N n).2 s : ℝ) ^ E p (some s) := by
    simp only [M, hG]
    rfl
  simp_rw [hM]
  change Tendsto _ _ (𝓝 (∫ z, (∑ s : S, v s.val * z.1 s) ^ E p none *
    ∏ s : S, (z.2 s : ℝ) ^ E p (some s) ∂(gaussianPoissonTarget S S θ).toMeasure))
  rw [targetCountMonomial]
  exact
    cellCountMonomialLimit θ hθ q a l u hl hu hlu S v (E p none) (fun s => E p (some s))

private theorem countTruncation_pointwise (q : ℕ+) (S : Finset ℚ) (s : ℚ) (hs : s ∈ S) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, n ≤ N → 0 < ScaleReadingsSpec.primitiveArgument s n →
        |(primitiveGaussianPoisson 0 N n).1 s -
          truncatedCountSum N q S none (fun t => if t = s then 1 else 0) n| ≤
          (A * CountRowsSpec.countPrimeReciprocalSum N ^ (1 / 4 : ℝ) +
            B + C * (1 + Real.log (CountRowsSpec.countPrimeReciprocalSum N))) /
            Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N) := by
  classical
  obtain ⟨A, hA, hlarge⟩ := countLargePrimeFactors
    (ScaleReadingsSpec.primitiveSlope s) (ScaleReadingsSpec.primitiveIntercept s)
  obtain ⟨C, hC, hcenter⟩ := retainedCountCenterError q S
  obtain ⟨K, hK⟩ := countBadPrimesBounded q S
  refine ⟨A, (K : ℝ) + 1, C, hA, by positivity, hC, ?_⟩
  filter_upwards [hlarge, hcenter] with N hlarge hcenter
  intro n hn hpos
  let m := (ScaleReadingsSpec.primitiveArgument s n).toNat
  have hm : 0 < m := by dsimp [m]; omega
  let T := CountModelSpec.retainedCountPrimes N q S none
  let H := T.filter fun p => p.val ∣ m
  have hit (p : Nat.Primes) :
      CountModelSpec.primitivePrimeHit s p n = if p.val ∣ m then 1 else 0 := by
    have hd : (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s n ↔ p.val ∣ m := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le]
    simp [CountModelSpec.primitivePrimeHit, hd]
  have hsub : H.map primeValEmbedding ⊆ m.primeFactors := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hj
    exact Nat.mem_primeFactors.mpr ⟨p.prop, (Finset.mem_filter.mp hp).2, hm.ne'⟩
  let L := m.primeFactors.filter fun p : ℕ => countTruncationLevel N < (p : ℝ)
  have hmiss : m.primeFactors \ H.map primeValEmbedding ⊆ L ∪ Finset.range (K + 1) := by
    intro j hj
    obtain ⟨hj, hnot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hj
    by_cases hy : countTruncationLevel N < (j : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hy⟩)
    by_cases hb : j ≤ K
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    refine False.elim (hnot (Finset.mem_map.mpr ⟨⟨j, hp⟩, ?_, rfl⟩))
    exact Finset.mem_filter.mpr ⟨mem_retainedCountPrimes.mpr
      ⟨le_of_not_gt hy, hK ⟨j, hp⟩ (lt_of_not_ge hb), trivial⟩, hd⟩
  have hcards : (m.primeFactors.card : ℝ) - H.card ≤ (L.card : ℝ) + (K : ℝ) + 1 := by
    have hc := (Finset.card_le_card hmiss).trans
      (Finset.card_union_le (s := L) (t := Finset.range (K + 1)))
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_map, Finset.card_range] at hc
    have hh := Finset.card_le_card hsub
    rw [Finset.card_map] at hh
    have hc' : (m.primeFactors.card : ℝ) - H.card ≤ ((L.card + (K + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hh]
      exact_mod_cast hc
    push_cast at hc'
    linarith
  have hlarge' : (L.card : ℝ) ≤ A * CountRowsSpec.countPrimeReciprocalSum N ^ (1 / 4 : ℝ) :=
    hlarge n hn hpos
  have hcard_le : (H.card : ℝ) ≤ m.primeFactors.card := by
    exact_mod_cast (Finset.card_map primeValEmbedding).symm.trans_le (Finset.card_le_card hsub)
  have hsum : (∑ p ∈ T, CountModelSpec.primitivePrimeHit s p n) = (H.card : ℝ) := by
    simp [hit, H, Finset.sum_boole]
  change |CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N)
    (ScaleReadingsSpec.primitiveArgument s n) -
    CountModelSpec.truncatedCountSum N q S none (fun t => if t = s then 1 else 0) n| ≤ _
  have hm' : (ScaleReadingsSpec.primitiveArgument s n).toNat ≠ 0 := hm.ne'
  simp only [CoreSpec.signedExtension, ite_eq_left hpos, CountRowsSpec.centeredOmega,
    ite_eq_right hm', CountingFunctionsSpec.omega]
  have htrunc : CountModelSpec.truncatedCountSum N q S none (fun t => if t = s then 1 else 0) n =
      ((H.card : ℝ) - ∑ p ∈ T, 1 / (p.val : ℝ)) /
      Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N) := by
    unfold CountModelSpec.truncatedCountSum CountModelSpec.countPrimeContribution
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hs]
    rw [Finset.sum_sub_distrib, hsum]
  rw [htrunc, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ = |((m.primeFactors.card : ℝ) - H.card) -
        (CountRowsSpec.countPrimeReciprocalSum N - ∑ p ∈ T, 1 / (p.val : ℝ))| := by
      congr 1
      ring
    _ ≤ |(m.primeFactors.card : ℝ) - H.card| +
        |CountRowsSpec.countPrimeReciprocalSum N - ∑ p ∈ T, 1 / (p.val : ℝ)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcard_le)]
      linarith

private def finiteObservation (S : Finset ℚ) (x : GaussianPoissonLawSpec.Observation) :
    (S → ℝ) × (S → ℕ) :=
  (fun s => x.1 s, fun s => x.2 s)

private theorem continuous_finiteObservation (S : Finset ℚ) :
    Continuous (finiteObservation S) :=
  (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

private theorem eventually_cellLarge (q : ℕ+) (a : ZMod q.val) {l u : ℝ}
    (hl : 0 < l) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ countSampleSet N q a (Ioo l u), M ≤ n ∧ n ≤ N := by
  classical
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((M : ℝ) / l)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hp n hn
  have hmem : n ∈ Finset.Icc 1 N ∧ (n : ZMod q.val) = a ∧ (n : ℝ) / N ∈ Ioo l u := by
    have hm (I : Set ℝ) (hn : n ∈ countSampleSet N q a I) :
        n ∈ Finset.Icc 1 N ∧ (n : ZMod q.val) = a ∧ (n : ℝ) / N ∈ I := by
      classical
      unfold countSampleSet CountModelSpec.countSampleSet at hn
      exact Finset.mem_filter.mp hn
    exact hm _ hn
  refine ⟨?_, (Finset.mem_Icc.mp hmem.1).2⟩
  have hh := (div_le_iff₀ hl).mp hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht := (lt_div_iff₀ hNp).mp hmem.2.2.1
  exact_mod_cast (show (M : ℝ) ≤ n by nlinarith)

private theorem cellTruncationMean (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u) (S : Finset ℚ) (s : S) :
    Tendsto (fun N =>
      ∫ n, |(primitiveGaussianPoisson θ N n).1 s.val -
        (truncatedObservation θ N q S n).1 s|
        ∂(countSampleLaw N q a (Ioo l u)).toMeasure) atTop (𝓝 0) := by
  let v (t : ℚ) : ℝ := if t = s.val then 1 else 0
  let B := CountRowsSpec.countPrimeReciprocalSum
  obtain ⟨A, K, C, hA, hK, hC, hbound⟩ := countTruncation_pointwise q S s.val s.property
  let E (N : ℕ) := (A * B N ^ (1 / 4 : ℝ) + K + C * (1 + Real.log (B N))) / Real.sqrt (B N)
  have hE : Tendsto E atTop (𝓝 0) := by
    have he : E = fun N => A * (B N ^ (1 / 4 : ℝ) / Real.sqrt (B N)) +
        K * (Real.sqrt (B N))⁻¹ + C * ((1 + Real.log (B N)) / Real.sqrt (B N)) := by
      funext N
      simp only [E, div_eq_mul_inv]
      ring
    rw [he]
    simpa only [mul_zero, add_zero] using
      ((countTruncationScaleLimits.1.const_mul A).add
        (inverseSqrtCount.const_mul K)).add (countTruncationScaleLimits.2.const_mul C)
  have hband := countBandOmission (θ : ℝ) q a l u (Ioo l u) S v
    (by exact_mod_cast hθ) hl.le hlu hu Subset.rfl Ioo_subset_Icc_self
  have hd := countCellDensity q a l u (Ioo l u) hl.le hlu hu Subset.rfl Ioo_subset_Icc_self
  have hne : ∀ᶠ N : ℕ in atTop, (countSampleSet N q a (Ioo l u)).Nonempty := by
    filter_upwards [hd.eventually_const_lt (show 0 < (u - l) / (q.val : ℝ) by positivity)]
      with N hN
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hN
  let a' := ScaleReadingsSpec.primitiveSlope s.val
  let b' := ScaleReadingsSpec.primitiveIntercept s.val
  have hsum :
      ∀ᶠ N : ℕ in atTop,
        (∫ n, |(primitiveGaussianPoisson θ N n).1 s.val -
          (truncatedObservation θ N q S n).1 s|
          ∂(countSampleLaw N q a (Ioo l u)).toMeasure) ≤ E N +
          (∑ n ∈ countSampleSet N q a (Ioo l u),
            |truncatedCountSum N q S none v n -
              truncatedCountSum N q S (some (θ : ℝ)) v n|) /
            (countSampleSet N q a (Ioo l u)).card := by
    filter_upwards [hbound, hne, eventually_cellLarge q a (u := u) hl (b'.natAbs + 1)] with N hb hn hp
    rw [integral_countCell N q a _ hn]
    let T := countSampleSet N q a (Ioo l u)
    have hc : (0 : ℝ) < T.card := by exact_mod_cast hn.card_pos
    change (∑ n ∈ T, _) / (T.card : ℝ) ≤ E N + (∑ n ∈ T, _) / (T.card : ℝ)
    have hconst : E N = (∑ _n ∈ T, E N) / (T.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hc.ne']
    nth_rw 1 [hconst]
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hc.le
    refine Finset.sum_le_sum fun n hnt => ?_
    have hpos : 0 < ScaleReadingsSpec.primitiveArgument s.val n :=
      affine_pos_of_large a' b' (hp n hnt).1
    exact (abs_sub_le _ (truncatedCountSum N q S none v n) _).trans
      (add_le_add (hb n (hp n hnt).2 hpos) le_rfl)
  refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun n => abs_nonneg _) hsum ?_
  simpa only [zero_add] using hE.add hband

private theorem primitiveCellLaw (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u) (S : Finset ℚ) :
    Tendsto (fun N => (countSampleLaw N q a (Ioo l u)).map
      (fun n => finiteObservation S (primitiveGaussianPoisson θ N n)))
      atTop (𝓝 (gaussianPoissonTarget S S θ)) := by
  classical
  let μ (N : ℕ) := (countSampleLaw N q a (Ioo l u)).toMeasure
  let X (N : ℕ) (n : ℕ) := finiteObservation S (primitiveGaussianPoisson θ N n)
  let Y (N : ℕ) (n : ℕ) := truncatedObservation θ N q S n
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f hbd ⟨L, hL⟩
  have hf := (tendsto_iff_forall_lipschitz_integral_tendsto.mp
    (truncatedCellLaw θ hθ q a l u hl.le hu hlu S)) f hbd ⟨L, hL⟩
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable] at hf ⊢
  change Tendsto (fun N => ∫ n, f (X N n) ∂μ N) atTop _
  change Tendsto (fun N => ∫ n, f (Y N n) ∂μ N) atTop _ at hf
  refine hf.congr_dist (squeeze_zero
    (g := fun N => (L : ℝ) * ∑ s : S, ∫ n, |(X N n).1 s - (Y N n).1 s| ∂μ N)
    (fun _ => dist_nonneg) ?_ ?_)
  · intro N
    rw [dist_comm, Real.dist_eq, ← integral_sub (integrable_countCell N q a _ _) (integrable_countCell N q a _ _)]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm (μ := μ N) (fun n => f (X N n) - f (Y N n))).trans ?_
    have hpoint (n : ℕ) : ‖f (X N n) - f (Y N n)‖ ≤
        (L : ℝ) * ∑ s : S, |(X N n).1 s - (Y N n).1 s| := by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      apply (hL.dist_le_mul _ _).trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      rw [Prod.dist_eq, max_le_iff]
      have hs : 0 ≤ ∑ s : S, |(X N n).1 s - (Y N n).1 s| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨(dist_pi_le_iff hs).mpr
        (fun s => ?_), ?_⟩
      · rw [Real.dist_eq]
        exact Finset.single_le_sum (f := fun t : S => |(X N n).1 t - (Y N n).1 t|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      · change dist (X N n).2 (X N n).2 ≤ _
        simp only [dist_self]
        positivity
    apply (integral_mono (integrable_countCell N q a _ _) (integrable_countCell N q a _ _) hpoint).trans_eq
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ => integrable_countCell N q a _ _)]
  · simpa only [X, Y, μ, finiteObservation, Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum (Finset.univ : Finset S) (fun s _ =>
        cellTruncationMean θ hθ q a l u hl hu hlu S s)).const_mul (L : ℝ)

open GaussianPoissonLawSpec (Observation MarkedObservation)
open ResidueSpecs (profiniteIntValue)
open OrdinaryV89.ProfiniteInt (continuous_residue residue_compatible haar_residue_mass)
open private uniformPrefix_real_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists

local instance (q : ℕ+) : NeZero q.val := ⟨q.ne_zero⟩

private def countResidueFiber (q : ℕ+) (a : ZMod q.val) : Set profiniteIntValue :=
  {z | OrdinaryV89.ProfiniteInt.residue q.val z = a}

private theorem isClopen_countResidueFiber (q : ℕ+) (a : ZMod q.val) :
    IsClopen (countResidueFiber q a) :=
  (isClopen_discrete ({a} : Set (ZMod q.val))).preimage (continuous_residue q.val)

private def countObservationMeasure (θ : ℝ≥0) : Measure Observation :=
  (Measure.infinitePi fun _ : ℚ => gaussianReal 0 1).prod
    (Measure.infinitePi fun _ : ℚ => poissonMeasure θ)

private instance (θ : ℝ≥0) : IsProbabilityMeasure (countObservationMeasure θ) := by
  unfold countObservationMeasure
  infer_instance

private theorem map_countObservationMeasure (θ : ℝ≥0) (S : Finset ℚ) :
    (countObservationMeasure θ).map (finiteObservation S) =
      (gaussianPoissonTarget S S θ).toMeasure := by
  change (countObservationMeasure θ).map (Prod.map S.restrict S.restrict) = _
  rw [countObservationMeasure, ← Measure.map_prod_map _ _
    (Finset.measurable_restrict S) (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  rfl

private theorem markedTarget_rectangle (θ : ℝ≥0) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) (S : Finset ℚ)
    {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D) :
    (markedGaussianPoissonTarget θ).toMeasure.real
      ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D)) =
      ((u - l) / (q.val : ℝ)) *
        (gaussianPoissonTarget S S θ).toMeasure.real D := by
  have hp := (continuous_finiteObservation S).measurable
  change (ResidueSpecs.residuePositionLawValue.toMeasure.prod
    (countObservationMeasure θ)).real _ = _
  rw [measureReal_def, Measure.prod_prod, ← Measure.map_apply hp hD, map_countObservationMeasure]
  change ((ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue)
    (countResidueFiber q a ×ˢ Ioo l u) * _).toReal = _
  let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  rw [Measure.prod_prod]
  change ((OrdinaryV89.ProfiniteInt.haar (countResidueFiber q a) *
    (volume.restrict (Icc 0 1)) (Ioo l u)) * _).toReal = _
  rw [show OrdinaryV89.ProfiniteInt.haar (countResidueFiber q a) = (q.val : ℝ≥0∞)⁻¹
    from haar_residue_mass q.val a, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hu)), Real.volume_Ioo]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlu.le), measureReal_def]
  ring

private theorem markedEmpirical_rectangle (θ : ℝ≥0) (N q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (S : Finset ℚ) {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D)
    (hn : (countSampleSet N q a (Ioo l u)).Nonempty) :
    (markedGaussianPoisson θ N).toMeasure.real
      ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D)) =
      ((countSampleSet N q a (Ioo l u)).card : ℝ) / (N : ℕ) *
        (((countSampleLaw N q a (Ioo l u)).map
          (fun n => finiteObservation S (primitiveGaussianPoisson θ N n))).toMeasure.real D) := by
  classical
  let f (n : ℕ) := finiteObservation S (primitiveGaussianPoisson θ N n)
  have hd : MeasurableSet ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ
      (finiteObservation S ⁻¹' D)) :=
    ((isClopen_countResidueFiber q a).2.measurableSet.prod measurableSet_Ioo).prod
      ((continuous_finiteObservation S).measurable hD)
  change ((CoreSpec.uniformPrefix (N : ℕ) N.pos).map _).toMeasure.real _ = _
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete hd]
  let P : Set ℕ := (fun n : ℕ =>
    (((n : profiniteIntValue), (n : ℝ) / (N : ℕ)), primitiveGaussianPoisson θ N n)) ⁻¹'
      ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))
  change (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ).real P = _
  rw [uniformPrefix_real_apply]
  change _ = _ * (Measure.map f (countSampleLaw N q a (Ioo l u)).toMeasure).real D
  rw [measureReal_def, Measure.map_apply (Measurable.of_discrete : Measurable f) hD]
  change _ = _ * (countSampleLaw N q a (Ioo l u)).toMeasure.real (f ⁻¹' D)
  rw [sample_real _ _ _ _ hn]
  have hfilter : ((Finset.Icc 1 (N : ℕ)).filter (· ∈ P)) =
      (countSampleSet N q a (Ioo l u)).filter (· ∈ f ⁻¹' D) := by
    ext n
    simp only [Finset.mem_filter, P, Set.mem_prod, Set.mem_preimage]
    change (_ ∧ (OrdinaryV89.ProfiniteInt.residue q.val (n : profiniteIntValue) = a ∧ _) ∧ _) ↔ _
    rw [map_natCast, mem_countSampleSet]
    simp only [f, Finset.mem_Icc]
    tauto
  rw [hfilter]
  have hc : ((countSampleSet N q a (Ioo l u)).card : ℝ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
  field_simp

private theorem markedRectangleLimit (θ : ℝ≥0) (hθ : 0 < θ) (q : ℕ+) (a : ZMod q.val)
    (l u : ℝ) (hl : 0 < l) (hu : u ≤ 1) (hlu : l < u) (S : Finset ℚ)
    {D : Set ((S → ℝ) × (S → ℕ))} (hD : MeasurableSet D)
    (hnull : (gaussianPoissonTarget S S θ).toMeasure (frontier D) = 0)
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => markedGaussianPoisson θ (N j)
      ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D))) atTop
      (𝓝 (markedGaussianPoissonTarget θ
        ((countResidueFiber q a ×ˢ Ioo l u) ×ˢ (finiteObservation S ⁻¹' D)))) := by
  have hcell := (countCellDensity q a l u (Ioo l u) hl.le hlu hu Subset.rfl Ioo_subset_Icc_self).comp hN
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    ((primitiveCellLaw θ hθ q a l u hl hu hlu S).comp hN) hnull
  have href := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun j => (markedGaussianPoisson θ (N j)).toMeasure.real _) atTop
    (𝓝 ((markedGaussianPoissonTarget θ).toMeasure.real _))
  rw [markedTarget_rectangle θ q a l u hl.le hu hlu S hD]
  refine (hcell.mul href).congr' ?_
  filter_upwards [hcell.eventually_const_lt (show 0 < (u - l) / (q.val : ℝ) by positivity)]
    with j hj
  have hn : (countSampleSet (N j) q a (Ioo l u)).Nonempty := by
    by_contra hn
    change 0 < ((countSampleSet (N j) q a (Ioo l u)).card : ℝ) / (N j : ℕ) at hj
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hj
  exact (markedEmpirical_rectangle θ (N j) q a l u S hD hn).symm

private def factorialModulus (k : ℕ) : ℕ+ := ⟨k.factorial, k.factorial_pos⟩

private def countResidueBasis : Set (Set profiniteIntValue) :=
  {A | ∃ (k : ℕ) (a : ZMod (factorialModulus k).val), A = countResidueFiber (factorialModulus k) a}

private theorem subset_countResidueFiber {q r : ℕ+} (hqr : q.val ∣ r.val) (z : profiniteIntValue) :
    countResidueFiber r (OrdinaryV89.ProfiniteInt.residue r.val z) ⊆
    countResidueFiber q (OrdinaryV89.ProfiniteInt.residue q.val z) := by
  intro w hw
  change OrdinaryV89.ProfiniteInt.residue r.val w = _ at hw
  change OrdinaryV89.ProfiniteInt.residue q.val w = _
  rw [← residue_compatible q.val r.val hqr w, hw, residue_compatible q.val r.val hqr z]

open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

private theorem countResidueBasis_basis : TopologicalSpace.IsTopologicalBasis countResidueBasis := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨k, a, rfl⟩
    exact (isClopen_countResidueFiber _ _).2
  · intro z U hz hU
    obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds (hU.mem_nhds hz)
    let r : ℕ+ := ⟨q.val, Nat.pos_of_ne_zero q.property⟩
    let m := factorialModulus q.val
    let a := OrdinaryV89.ProfiniteInt.residue m.val z
    refine ⟨_, ⟨q.val, a, rfl⟩, rfl, ?_⟩
    exact (subset_countResidueFiber (q := r) (r := m)
      (Nat.dvd_factorial r.pos le_rfl) z).trans hq

private theorem countResidueBasis_pi : IsPiSystem countResidueBasis := by
  rintro _ ⟨k, a, rfl⟩ _ ⟨j, b, rfl⟩ ⟨z, hz, hz'⟩
  change OrdinaryV89.ProfiniteInt.residue (factorialModulus k).val z = a at hz
  change OrdinaryV89.ProfiniteInt.residue (factorialModulus j).val z = b at hz'
  rw [← hz, ← hz']
  rcases le_total k j with h | h
  · rw [inter_eq_right.mpr (subset_countResidueFiber (q := factorialModulus k) (r := factorialModulus j) (Nat.factorial_dvd_factorial h) z)]
    exact ⟨j, _, rfl⟩
  · rw [inter_eq_left.mpr (subset_countResidueFiber (q := factorialModulus j) (r := factorialModulus k) (Nat.factorial_dvd_factorial h) z)]
    exact ⟨k, _, rfl⟩

private def restrictObservation {S T : Finset ℚ} (h : S ⊆ T) :
    ((T → ℝ) × (T → ℕ)) → ((S → ℝ) × (S → ℕ)) :=
  fun x => (fun s => x.1 ⟨s.val, h s.property⟩, fun s => x.2 ⟨s.val, h s.property⟩)

private theorem continuous_restrictObservation {S T : Finset ℚ} (h : S ⊆ T) :
    Continuous (restrictObservation h) :=
  (continuous_pi fun s : S => (continuous_apply (⟨s.val, h s.property⟩ : T)).comp continuous_fst).prodMk
    (continuous_pi fun s : S => (continuous_apply (⟨s.val, h s.property⟩ : T)).comp continuous_snd)

private theorem restrictObservation_comp {S T : Finset ℚ} (h : S ⊆ T) :
    restrictObservation h ∘ finiteObservation T = finiteObservation S := rfl

private theorem target_map_restrictObservation (θ : ℝ≥0) {S T : Finset ℚ} (h : S ⊆ T) :
    (gaussianPoissonTarget T T θ).toMeasure.map (restrictObservation h) =
      (gaussianPoissonTarget S S θ).toMeasure := by
  rw [← map_countObservationMeasure, Measure.map_map
    (continuous_restrictObservation h).measurable (continuous_finiteObservation T).measurable,
    restrictObservation_comp, map_countObservationMeasure]

private def countObservationBasis (θ : ℝ≥0) : Set (Set Observation) :=
  {U | ∃ (S : Finset ℚ) (D : Set ((S → ℝ) × (S → ℕ))),
    IsOpen D ∧ (gaussianPoissonTarget S S θ).toMeasure (frontier D) = 0 ∧
      U = finiteObservation S ⁻¹' D}

private theorem countObservationBasis_pi (θ : ℝ≥0) : IsPiSystem (countObservationBasis θ) := by
  classical
  rintro _ ⟨S, A, hA, hA0, rfl⟩ _ ⟨T, B, hB, hB0, rfl⟩ _
  let U := S ∪ T
  let f := restrictObservation (Finset.subset_union_left (s₁ := S) (s₂ := T))
  let g := restrictObservation (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hf := continuous_restrictObservation (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hg := continuous_restrictObservation (Finset.subset_union_right (s₁ := S) (s₂ := T))
  refine ⟨U, f ⁻¹' A ∩ g ⁻¹' B, (hA.preimage hf).inter (hB.preimage hg), ?_, rfl⟩
  apply null_frontier_inter
  · apply measure_mono_null (hf.frontier_preimage_subset A)
    rw [← Measure.map_apply hf.measurable isClosed_frontier.measurableSet,
      target_map_restrictObservation]
    exact hA0
  · apply measure_mono_null (hg.frontier_preimage_subset B)
    rw [← Measure.map_apply hg.measurable isClosed_frontier.measurableSet,
      target_map_restrictObservation]
    exact hB0

private theorem countObservationBasis_basis (θ : ℝ≥0) :
    TopologicalSpace.IsTopologicalBasis (countObservationBasis θ) := by
  classical
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨S, D, hD, -, rfl⟩
    exact hD.preimage (continuous_finiteObservation S)
  · intro x U hx hU
    have hB := (isTopologicalBasis_pi (fun _ : ℚ =>
      TopologicalSpace.isTopologicalBasis_opens (α := ℝ))).prod
      (isTopologicalBasis_pi (fun _ : ℚ =>
        TopologicalSpace.isTopologicalBasis_opens (α := ℕ)))
    obtain ⟨_, ⟨_, ⟨A, S, hA, rfl⟩, _, ⟨B, T, hB, rfl⟩, rfl⟩, hx', hs⟩ :=
      hB.exists_subset_of_mem_open hx hU
    let V := S ∪ T
    let D : Set ((V → ℝ) × (V → ℕ)) :=
      (⋂ s : S, (fun y : (V → ℝ) × (V → ℕ) =>
        y.1 ⟨s.val, Finset.mem_union_left T s.property⟩) ⁻¹' A s) ∩
      (⋂ t : T, (fun y : (V → ℝ) × (V → ℕ) =>
        y.2 ⟨t.val, Finset.mem_union_right S t.property⟩) ⁻¹' B t)
    have ho : IsOpen D := (isOpen_iInter_of_finite fun s : S =>
      (show IsOpen (A s) from hA s s.property).preimage
        ((continuous_apply (⟨s.val, Finset.mem_union_left T s.property⟩ : V)).comp continuous_fst)).inter
      (isOpen_iInter_of_finite fun t : T =>
        (show IsOpen (B t) from hB t t.property).preimage
          ((continuous_apply (⟨t.val, Finset.mem_union_right S t.property⟩ : V)).comp continuous_snd))
    have heq : finiteObservation V ⁻¹' D =
        ((S : Set ℚ).pi A) ×ˢ ((T : Set ℚ).pi B) := by
      ext z
      simp [D, finiteObservation, Set.mem_pi]
    have hxd : x ∈ finiteObservation V ⁻¹' D := by rwa [heq]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ hxd
    obtain ⟨r, hr, hr0⟩ := exists_null_frontier_thickening
      (gaussianPoissonTarget V V θ).toMeasure {finiteObservation V x} hε
    rw [Metric.thickening_singleton] at hr0
    refine ⟨_, ⟨V, _, Metric.isOpen_ball, hr0, rfl⟩, Metric.mem_ball_self hr.1, ?_⟩
    apply (Set.preimage_mono ((Metric.ball_subset_ball hr.2.le).trans hball)).trans
    rwa [heq]

private def interiorPosition : Set MarkedObservation :=
  (univ ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ

private theorem interiorPosition_open : IsOpen interiorPosition :=
  (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ

private theorem interiorPosition_conull (θ : ℝ≥0) :
    (markedGaussianPoissonTarget θ).toMeasure interiorPositionᶜ = 0 := by
  have hp : ResidueSpecs.positionMeasureValue = volume.restrict (Ioo 0 1) :=
    (restrict_Ioo_eq_restrict_Icc (μ := (volume : Measure ℝ))).symm
  have hP : IsProbabilityMeasure ResidueSpecs.positionMeasureValue := by
    refine ⟨?_⟩
    simp [hp, Real.volume_Ioo]
  have hu : (markedGaussianPoissonTarget θ).toMeasure interiorPosition = 1 := by
    change (ResidueSpecs.residuePositionLawValue.toMeasure.prod
      (countObservationMeasure θ)) ((univ ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) = 1
    rw [Measure.prod_prod]
    change (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue)
      (univ ×ˢ Ioo (0 : ℝ) 1) * countObservationMeasure θ univ = 1
    rw [Measure.prod_prod, hp, Measure.restrict_apply measurableSet_Ioo]
    change OrdinaryV89.ProfiniteInt.haar univ *
      volume (Ioo (0 : ℝ) 1 ∩ Ioo 0 1) * countObservationMeasure θ univ = 1
    simp [Real.volume_Ioo]
  rw [measure_compl interiorPosition_open.measurableSet (by finiteness), hu, measure_univ, tsub_self]

private def countPositionCells : Set (Set ℝ) :=
  {I | ∃ l u : ℝ, 0 < l ∧ u ≤ 1 ∧ l < u ∧ Ioo l u = I}

private theorem countPositionCells_pi : IsPiSystem countPositionCells := by
  convert isPiSystem_Ioo_mem (Ioi (0 : ℝ)) (Iic (1 : ℝ)) using 1
  ext I
  simp only [countPositionCells, mem_ofPred_eq, Set.mem_Ioi, Set.mem_Iic]
  constructor
  · rintro ⟨l, u, hl, hu, hlu, rfl⟩
    exact ⟨l, hl, u, hu, hlu, rfl⟩
  · rintro ⟨l, hl, u, hu, hlu, rfl⟩
    exact ⟨l, u, hl, hu, hlu, rfl⟩

private def markedCountCells (θ : ℝ≥0) : Set (Set MarkedObservation) :=
  image2 (· ×ˢ ·) (image2 (· ×ˢ ·) countResidueBasis countPositionCells)
    (countObservationBasis θ)

private theorem markedCountCells_pi (θ : ℝ≥0) : IsPiSystem (markedCountCells θ) :=
  (countResidueBasis_pi.prod countPositionCells_pi).prod (countObservationBasis_pi θ)

private theorem markedCountCells_open {θ : ℝ≥0} {A : Set MarkedObservation}
    (hA : A ∈ markedCountCells θ) : IsOpen A := by
  rcases hA with ⟨_, ⟨_, ⟨k, a, rfl⟩, _, ⟨l, u, -, -, -, rfl⟩, rfl⟩,
    _, hD, rfl⟩
  exact ((isClopen_countResidueFiber _ _).2.prod isOpen_Ioo).prod
    ((countObservationBasis_basis θ).isOpen hD)

private theorem markedCountCells_nhds (θ : ℝ≥0) {G : Set MarkedObservation} (hG : IsOpen G)
    {x : MarkedObservation} (hx : x ∈ G) (hxU : x ∈ interiorPosition) :
    ∃ A ∈ markedCountCells θ, x ∈ A ∧ A ⊆ G := by
  have hB := (countResidueBasis_basis.prod
    (TopologicalSpace.isTopologicalBasis_opens (α := ℝ))).prod (countObservationBasis_basis θ)
  obtain ⟨_, ⟨_, ⟨R, hR, I, hI, rfl⟩, V, hV, rfl⟩, hx', hs⟩ :=
    hB.exists_subset_of_mem_open hx hG
  have hxI : x.1.2 ∈ I := hx'.1.2
  have hx01 : x.1.2 ∈ Ioo (0 : ℝ) 1 := hxU.1.2
  obtain ⟨l₀, u₀, ⟨hl₀, hu₀⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((show IsOpen I from hI).mem_nhds hxI)
  let l := max l₀ (x.1.2 / 2)
  let u := min u₀ 1
  have hl : l < x.1.2 := max_lt hl₀ (by linarith [hx01.1])
  have hu : x.1.2 < u := lt_min hu₀ hx01.2
  refine ⟨(R ×ˢ Ioo l u) ×ˢ V, ⟨_, ⟨R, hR, _, ⟨l, u, ?_, min_le_right _ _,
    hl.trans hu, rfl⟩, rfl⟩, V, hV, rfl⟩, ⟨⟨hx'.1.1, hl, hu⟩, hx'.2⟩, ?_⟩
  · exact (half_pos hx01.1).trans_le (le_max_right _ _)
  · exact (Set.prod_mono (Set.prod_mono Subset.rfl
      ((Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)).trans hsub)) Subset.rfl).trans hs

/-- A family of continuity tests within an open region carrying all the limiting mass
suffices for weak convergence. This allows the empirical endpoints to remain in the sample. -/
private theorem tendsto_of_openCellConvergence {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} {U : Set E}
    (hU : IsOpen U) (hnull : ν.toMeasure Uᶜ = 0) {C : Set (Set E)}
    (hC : IsPiSystem C) (ho : ∀ A ∈ C, IsOpen A)
    (hb : ∀ G : Set E, IsOpen G → ∀ x ∈ G, x ∈ U → ∃ A ∈ C, x ∈ A ∧ A ⊆ G)
    (hm : ∀ A ∈ C, Tendsto (fun n => μ n A) atTop (𝓝 (ν A))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).2 (fun r hr => ?_)
  have hGU : ν (G ∩ U) = ν G := by
    change (ν.toMeasure (G ∩ U)).toNNReal = (ν.toMeasure G).toNNReal
    rw [measure_inter_conull hnull]
  have hx (x : ↥(G ∩ U)) : ∃ A ∈ C, (x : E) ∈ A ∧ A ⊆ G ∩ U :=
    hb (G ∩ U) (hG.inter hU) x x.property x.property.2
  choose A hAC hAx hAs using hx
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable A (fun x => ho _ (hAC x))
  have hcov : (⋃ x ∈ T, A x) = G ∩ U := by
    rw [hcover]
    exact subset_antisymm (iUnion_subset hAs) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, hAx ⟨x, hx⟩⟩)
  have hn : T.Nonempty := by
    by_contra hn
    have hempty : G ∩ U = ∅ := by rw [← hcov, Set.not_nonempty_iff_eq_empty.mp hn]; simp
    rw [← hGU, hempty] at hr
    simp at hr
  obtain ⟨t, ht⟩ := hT.exists_eq_range hn
  let B (n : ℕ) := A (t n)
  have hB : (⋃ n, B n) = G ∩ U := by
    rw [← hcov, ht]
    simp [B]
  have hlim : Tendsto (fun n => ν (accumulate B n)) atTop (𝓝 (ν (G ∩ U))) := by
    rw [← hB]
    exact (ENNReal.tendsto_toNNReal_iff (by finiteness) (fun _ => by finiteness)).mpr
      tendsto_measure_iUnion_accumulate
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt (show r < ν (G ∩ U) by rwa [hGU])).exists
  let L := (Finset.range (n + 1)).image B
  have hL : ∀ b ∈ L, b ∈ C := fun b hb => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hAC (t j)
  have huL : (⋃ b ∈ L, b) = accumulate B n := by
    simp [L, accumulate_def]
  have hlimL := hC.tendsto_probabilityMeasure_biUnion hL (fun a ha => (ho a ha).measurableSet) hm
  rw [huL] at hlimL
  filter_upwards [hlimL.eventually_const_lt hn] with i hi
  apply hi.trans_le (ProbabilityMeasure.apply_mono _ _)
  rw [← huL]
  refine iUnion₂_subset fun b hb => ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact (hAs (t j)).trans inter_subset_left

theorem gaussianPoissonLaw : GaussianPoissonLawSpec.gaussianPoissonLawStatement := by
  intro θ hθ N hN
  apply tendsto_of_openCellConvergence interiorPosition_open (interiorPosition_conull θ)
    (markedCountCells_pi θ) (fun _ => markedCountCells_open)
    (fun _ hG _ hx hU => markedCountCells_nhds θ hG hx hU)
  rintro _ ⟨_, ⟨_, ⟨k, a, rfl⟩, _, ⟨l, u, hl, hu, hlu, rfl⟩, rfl⟩,
    _, ⟨S, D, hD, hnull, rfl⟩, rfl⟩
  exact markedRectangleLimit θ hθ (factorialModulus k) a l u hl hu hlu S
    hD.measurableSet hnull N hN

end
end ArithmeticShiftLaws
