import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SharedSignLaw
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral

open Filter MeasureTheory ProbabilityTheory
open ShiftLimits.MomentsSpec (fourierMoment)
open scoped Topology ComplexConjugate ENNReal

namespace ShiftLimits

noncomputable section

abbrev constantPhaseLaw := SharedSignLawSpec.constantPhaseLaw
abbrev biasedSignLaw := SharedSignLawSpec.biasedSignLaw
abbrev sharedSignLaw := SharedSignLawSpec.sharedSignLaw

private abbrev Bias := Set.Ioo (0 : ℝ) 1

private theorem measurable_constPath {α : Type*} [MeasurableSpace α] :
    Measurable (fun v : α => fun _ : ℤ => v) :=
  measurable_pi_iff.mpr fun _ => measurable_id

theorem constantPhaseStationary : SharedSignLawSpec.constantPhaseStationaryStatement := by
  intro ν
  apply ProbabilityMeasure.toMeasure_injective
  change (((constantPhaseLaw ν).map shift).toMeasure) = (constantPhaseLaw ν).toMeasure
  simp only [constantPhaseLaw, ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_shift measurable_constPath

theorem constantPhaseEntropy : SharedSignLawSpec.constantPhaseEntropyStatement := by
  classical
  intro ν
  unfold EntropySpec.processEntropy
  change (⨆ b : ℕ+, ⨆ Q : {Q : Circle → Fin (b : ℕ) // Measurable Q},
    ENNReal.ofReal (EntropySpec.entropyRate ((constantPhaseLaw ν).map (EntropySpec.symbolCoding Q.val)))) = ⊥
  simp only [iSup_eq_bot]
  intro b Q
  apply ENNReal.ofReal_eq_zero.mpr
  let L := (constantPhaseLaw ν).map (EntropySpec.symbolCoding Q.val)
  change EntropySpec.entropyRate L ≤ 0
  let K : ℝ := (b : ℕ) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound (m : ℕ+) :
      EntropySpec.letterEntropyBits L.toMeasure (ProcessSpec.word (m : ℕ)) ≤ K := by
    let B : Finset (Fin (m : ℕ) → Fin (b : ℕ)) := Finset.univ.image (fun a _ => a)
    let f := OrdinaryV89.ApEntropyDefsSpec.letterLaw L.toMeasure (ProcessSpec.word (m : ℕ))
    have hmap : L.toMeasure = ν.toMeasure.map (fun v _ => Q.val v) := by
      simp only [L, constantPhaseLaw, ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map (measurable_pi_iff.mpr fun i => Q.property.comp (measurable_pi_apply i))
        measurable_constPath
    have hsupp (w : Fin (m : ℕ) → Fin (b : ℕ)) (hw : w ∉ B) : f w = 0 := by
      have he : (fun v : Circle => fun _ : ℤ => Q.val v) ⁻¹'
          (ProcessSpec.word (m : ℕ) ⁻¹' {w}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hw (Finset.mem_image.mpr ⟨Q.val v, Finset.mem_univ _, hv⟩)
      unfold f OrdinaryV89.ApEntropyDefsSpec.letterLaw
      rw [hmap, Measure.map_apply (measurable_pi_iff.mpr fun _ => Q.property)
        (measurable_word _ (measurableSet_singleton _)), he]
      simp
    have hsum :
        (∑' w, ENNReal.ofReal (Real.negMulLog (f w))) ≤ (b : ℕ) := by
      rw [tsum_eq_sum (s := B) (fun w hw => by simp [hsupp w hw])]
      calc
        _ ≤ ∑ _w ∈ B, (1 : ℝ≥0∞) := Finset.sum_le_sum fun w _ => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            ((Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg).trans (by
              have : 0 ≤ f w := ENNReal.toReal_nonneg
              exact sub_le_self _ this))
        _ = (B.card : ℝ≥0∞) := by simp
        _ ≤ (b : ℕ) := by
          have hcard : B.card ≤ (b : ℕ) := by
            simpa [B] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (b : ℕ))))
              (f := fun a : Fin (b : ℕ) => fun _ : Fin (m : ℕ) => a))
          exact_mod_cast hcard
    exact div_le_div_of_nonneg_right
      (by
        change (∑' w, ENNReal.ofReal (Real.negMulLog (f w))).toReal ≤ (b : ℕ)
        simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hsum) hlog.le
  have hnonneg (m : ℕ+) :
      0 ≤ EntropySpec.letterEntropyBits L.toMeasure (ProcessSpec.word (m : ℕ)) / (m : ℕ) :=
    div_nonneg (div_nonneg ENNReal.toReal_nonneg hlog.le) (Nat.cast_nonneg _)
  have hInf (m : ℕ+) : EntropySpec.entropyRate L ≤ K / (m : ℕ) := by
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr hnonneg⟩ m).trans
      (div_le_div_of_nonneg_right (hbound m) (Nat.cast_nonneg _))
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (K / EntropySpec.entropyRate L)
  let m : ℕ+ := ⟨n + 1, by omega⟩
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.property
  have hnm : K / EntropySpec.entropyRate L < (m : ℕ) := by
    change _ < ((n + 1 : ℕ) : ℝ)
    push_cast
    linarith
  have hz := (div_lt_iff₀ hp).mp hnm
  have hw := (le_div_iff₀ hm).mp (hInf m)
  linarith [mul_comm (EntropySpec.entropyRate L) ((m : ℕ) : ℝ)]

private theorem sharedSign_representation (c : Bias) :
    IsNoiseRepresentation (sharedSignLaw c) (constantPhaseLaw circleHaar) (biasedSignLaw c) :=
  ⟨constantPhaseStationary _, constantPhaseEntropy _, rfl⟩

theorem sharedSignStationary : SharedSignLawSpec.sharedSignStationaryStatement :=
  fun c => (sharedSign_representation c).stationary

private theorem signMean (c : Bias) : fourierMoment (biasedSignLaw c) 1 = (c : ℝ) := by
  change (∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂(biasedSignLaw c).toMeasure) = _
  simp only [zpow_one]
  rw [show (biasedSignLaw c).toMeasure =
    bernoulliMeasure (1 : Circle) (-1) ⟨(1 + (c : ℝ)) / 2, by
      exact ⟨by linarith [c.property.1], by linarith [c.property.2]⟩⟩ from rfl,
    integral_bernoulliMeasure]
  simp [Complex.real_smul]
  ring

theorem sharedSignConditionalMean : SharedSignLawSpec.sharedSignConditionalMeanStatement := by
  intro c
  filter_upwards [erasureMoments (sharedSign_representation c)] with p hp i past
  simpa [ErasureSpec.phaseMean, signMean, mul_comm] using hp i past 1

theorem sharedSignPredictionNorm : SharedSignLawSpec.sharedSignPredictionNormStatement := by
  intro c
  rw [signMean, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.property.1]

theorem sharedSignSquaredError : SharedSignLawSpec.sharedSignSquaredErrorStatement := by
  intro c i
  dsimp only
  have hG : otherField multiplyPaths i ≤ Prod.instMeasurableSpace :=
    (measurable_observedPath measurable_multiplyPaths).comap_le
  have hs := integral_congr_ae ((erasureSquaredError (sharedSign_representation c)).mono (fun _ h => h i))
  rw [integral_condExp hG] at hs
  refine Eq.trans (integral_congr_ae (g := fun p =>
    ‖(multiplyPaths p i : ℂ) - phaseMean (constantPhaseLaw circleHaar) (biasedSignLaw c) false i p‖ ^ 2)
    ((sharedSignConditionalMean c).mono fun p hp => by dsimp only; rw [hp i true]; rw [show phaseMean (constantPhaseLaw circleHaar) (biasedSignLaw c) false i p = _ from hp i false])) ?_
  simpa [sharedSignPredictionNorm c] using hs

private theorem iidEval (ν : ProbabilityMeasure Circle) (i : ℤ) :
    MeasurePreserving (fun x : Path Circle => x i) (iid ν).toMeasure ν.toMeasure :=
  ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ i⟩

private theorem constantPhaseMarginal (ν : ProbabilityMeasure Circle) (i : ℤ) :
    MeasurePreserving (fun x : Path Circle => x i) (constantPhaseLaw ν).toMeasure ν.toMeasure :=
  ⟨measurable_pi_apply i, by
    rw [constantPhaseLaw, SharedSignLawSpec.constantPhaseLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_pi_apply i) measurable_constPath]
    exact Measure.map_id⟩

private theorem constantPhase_ae_eq (ν : ProbabilityMeasure Circle) (i j : ℤ) :
    ∀ᵐ x ∂(constantPhaseLaw ν).toMeasure, x i = x j := by
  rw [constantPhaseLaw, SharedSignLawSpec.constantPhaseLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff measurable_constPath.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))]
  exact ae_of_all _ fun _ => rfl

private theorem measurePreserving_sharedPaths (c : Bias) :
    MeasurePreserving multiplyPaths
      (productRealization (constantPhaseLaw circleHaar) (biasedSignLaw c)).toMeasure
      (sharedSignLaw c).toMeasure :=
  ⟨measurable_multiplyPaths, rfl⟩

private theorem haarMul (ν : ProbabilityMeasure Circle) :
    MeasurePreserving (fun p : Circle × Circle => p.1 * p.2)
      (circleHaar.toMeasure.prod ν.toMeasure) circleHaar.toMeasure := by
  let : circleHaar.toMeasure.IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  simpa only [Function.comp_def, mul_comm] using
    measurePreserving_snd.comp (measurePreserving_prod_mul_swap circleHaar.toMeasure ν.toMeasure)

theorem sharedSignMarginal : SharedSignLawSpec.sharedSignMarginalStatement := by
  intro c i
  apply ProbabilityMeasure.toMeasure_injective
  change ((marginal i (sharedSignLaw c)).toMeasure) = _
  rw [marginal, ProcessSpec.marginal, ProbabilityMeasure.toMeasure_map]
  have hm := (haarMul (biasedSignLaw c)).comp
    ((constantPhaseMarginal circleHaar i).prod (iidEval (biasedSignLaw c) i))
  rw [← (measurePreserving_sharedPaths c).map_eq,
    Measure.map_map (measurable_pi_apply i) measurable_multiplyPaths]
  exact hm.map_eq

private theorem haarMean : (∫ z : Circle, (z : ℂ) ∂circleHaar.toMeasure) = 0 := by
  let : circleHaar.toMeasure.IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have h := integral_mul_left_eq_self (μ := circleHaar.toMeasure) (fun z : Circle => (z : ℂ)) (-1)
  simp only [Circle.coe_neg, neg_mul, one_mul, integral_neg] at h
  exact (neg_eq_self.mp h)

private theorem iidIndep (ν : ProbabilityMeasure Circle) :
    iIndepFun (fun (i : ℤ) (x : Path Circle) => x i) (iid ν).toMeasure :=
  iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id)

private theorem iidIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : ProbabilityMeasure Circle) (i : ℤ) {f : Circle → F} (hf : StronglyMeasurable f) :
    (∫ x : Path Circle, f (x i) ∂(iid ν).toMeasure) = ∫ z, f z ∂ν.toMeasure := by
  rw [← (iidEval ν i).map_eq, integral_map (iidEval ν i).aemeasurable hf.aestronglyMeasurable]

theorem sharedSignPastAverage : SharedSignLawSpec.sharedSignPastAverageStatement := by
  intro c
  apply ae_all_iff.mpr
  intro i
  let ν := biasedSignLaw c
  let μ := (productRealization (constantPhaseLaw circleHaar) ν).toMeasure
  let j (k : ℕ) := i - ((k : ℤ) + 1)
  let Z (k : ℕ) (x : Path Circle) : ℂ := x (j k)
  have hZ (k : ℕ) : Measurable (Z k) := by fun_prop
  have hd (k : ℕ) : (iid ν).toMeasure.map (Z k) = ν.toMeasure.map (fun z : Circle => (z : ℂ)) := by
    rw [← (iidEval ν (j k)).map_eq, Measure.map_map (show Measurable (fun z : Circle => (z : ℂ)) by fun_prop)
      (measurable_pi_apply (j k))]
    rfl
  have hident (k : ℕ) : IdentDistrib (Z k) (Z 0) (iid ν).toMeasure (iid ν).toMeasure :=
    ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, (hd k).trans (hd 0).symm⟩
  have hinj : Function.Injective j := by
    intro a b hab
    dsimp [j] at hab
    omega
  have hindep : iIndepFun Z (iid ν).toMeasure :=
    ((iidIndep ν).precomp hinj).comp (fun _ z => (z : ℂ)) (fun _ => by fun_prop)
  have hint : Integrable (Z 0) (iid ν).toMeasure :=
    Integrable.of_bound (hZ 0).aestronglyMeasurable 1 (ae_of_all _ fun x => by simp [Z])
  have hmean : (∫ x, Z 0 x ∂(iid ν).toMeasure) = (c : ℂ) := by
    rw [iidIntegral ν (j 0) (f := fun z : Circle => (z : ℂ)) (by fun_prop)]
    simpa [fourierMoment] using signMean c
  have hlimit := strong_law_ae Z hint (fun _ _ h => hindep.indepFun h) hident
  rw [hmean] at hlimit
  have hsnd : MeasurePreserving Prod.snd μ (iid ν).toMeasure := measurePreserving_snd
  have hconst := ae_all_iff.mpr (fun l => constantPhase_ae_eq circleHaar l i)
  have hfst : MeasurePreserving Prod.fst μ (constantPhaseLaw circleHaar).toMeasure :=
    measurePreserving_fst
  filter_upwards [hsnd.quasiMeasurePreserving.ae hlimit, hfst.quasiMeasurePreserving.ae hconst]
    with p hp hc
  have ht := tendsto_const_nhds (x := (p.1 i : ℂ)) |>.mul hp
  convert ht using 1
  · ext n
    simp only [StructureSpec.multiplyPaths, Circle.coe_mul]
    change (∑ k ∈ Finset.range n, (p.1 (j k) : ℂ) * Z k p.2) / (n : ℂ) = _
    simp_rw [hc, ← Finset.mul_sum, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
    ring
  · rw [mul_comm]

theorem iidHaarComparison : SharedSignLawSpec.iidHaarComparisonStatement := by
  refine ⟨stationary_iid _, marginal_iid _, ?_⟩
  intro i past
  let I := ErasureSpec.observedSites past i
  let μ := (iid circleHaar).toMeasure
  let f (x : Path Circle) := x i
  let g (x : Path Circle) (j : I) := x j
  have hf : Measurable f := measurable_pi_apply i
  have hg : Measurable g := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  have hnot : i ∉ I := by cases past <;> simp [I, ErasureSpec.observedSites]
  have hind : IndepFun f g μ := by
    have hp := (iidIndep circleHaar).indepFun_set {i} I
      (Set.disjoint_singleton_left.mpr hnot) (fun j => measurable_pi_apply j)
    let k : ↑({i} : Set ℤ) := ⟨i, by simp⟩
    have heval : Measurable (fun h : ↑({i} : Set ℤ) → Circle => h k) :=
      measurable_pi_apply k
    exact hp.comp heval (measurable_id (α := I → Circle))
  have hsm : StronglyMeasurable[MeasurableSpace.comap f inferInstance]
      (fun x : Path Circle => (f x : ℂ)) :=
    (show Measurable (fun z : Circle => (z : ℂ)) from by fun_prop).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have he := condExp_indep_eq hf.comap_le hg.comap_le hsm hind
  rw [iidIntegral circleHaar i (f := fun z : Circle => (z : ℂ)) (by fun_prop), haarMean] at he
  exact he

private theorem commonPhase_cancels (v a b : Circle) (d : ℕ) :
    ((v * a : Circle) : ℂ) ^ d * conj (((v * b : Circle) : ℂ) ^ d) =
      (a : ℂ) ^ d * conj ((b : ℂ) ^ d) := by
  have hv : (v : ℂ) ^ d * conj ((v : ℂ) ^ d) = 1 := by
    rw [← Circle.coe_pow, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel]
    rfl
  simp only [Circle.coe_mul, mul_pow, map_mul]
  calc
    _ = ((v : ℂ) ^ d * conj ((v : ℂ) ^ d)) * ((a : ℂ) ^ d * conj ((b : ℂ) ^ d)) := by ring
    _ = _ := by rw [hv, one_mul]

private theorem sharedSignCorrelation (c : Bias) (d : ℕ) :
    (∫ x, (x 0 : ℂ) ^ d * conj ((x 1 : ℂ) ^ d) ∂(sharedSignLaw c).toMeasure) =
    let m := ∫ z : Circle, (z : ℂ) ^ d ∂(biasedSignLaw c).toMeasure
    m * conj m := by
  let ν := biasedSignLaw c
  let Y := constantPhaseLaw circleHaar
  let μ := (productRealization Y ν).toMeasure
  let f (x : Path Circle) := (x 0 : ℂ) ^ d * conj ((x 1 : ℂ) ^ d)
  have hf : StronglyMeasurable f := by fun_prop
  have hphase := constantPhase_ae_eq circleHaar 0 1
  have hfst : MeasurePreserving Prod.fst μ Y.toMeasure := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μ (iid ν).toMeasure := measurePreserving_snd
  change (∫ x, f x ∂(sharedSignLaw c).toMeasure) = _
  rw [← (measurePreserving_sharedPaths c).map_eq,
    integral_map measurable_multiplyPaths.aemeasurable hf.aestronglyMeasurable]
  calc
    (∫ p, f (multiplyPaths p) ∂μ) = ∫ p, f p.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfst.quasiMeasurePreserving.ae hphase] with p hp
      change ((p.1 0 * p.2 0 : Circle) : ℂ) ^ d *
        conj (((p.1 1 * p.2 1 : Circle) : ℂ) ^ d) = f p.2
      rw [hp]
      exact commonPhase_cancels _ _ _ _
    _ = ∫ x, f x ∂(iid ν).toMeasure := by
      rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable
        hf.aestronglyMeasurable]
    _ = _ := by
      have hi := (iidIndep ν).indepFun (show (0 : ℤ) ≠ 1 by norm_num)
      have hm := hi.integral_fun_comp_mul_comp (measurable_pi_apply 0).aemeasurable
        (measurable_pi_apply 1).aemeasurable
        (f := fun z : Circle => (z : ℂ) ^ d) (g := fun z : Circle => conj ((z : ℂ) ^ d))
        (Measurable.aestronglyMeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop))
      rw [show (∫ x, f x ∂(iid ν).toMeasure) = _ from hm, integral_conj,
        iidIntegral ν 0 (f := fun z : Circle => (z : ℂ) ^ d) (by fun_prop),
        iidIntegral ν 1 (f := fun z : Circle => (z : ℂ) ^ d) (by fun_prop)]

theorem sharedSignMoments : SharedSignLawSpec.sharedSignMomentsStatement := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · have h : Measure.map (fun x : Path Circle => x 0) (sharedSignLaw c).toMeasure =
        circleHaar.toMeasure := congrArg ProbabilityMeasure.toMeasure (sharedSignMarginal c 0)
    rw [← haarMean, ← h, integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.aestronglyMeasurable (show Measurable (fun z : Circle => (z : ℂ)) by fun_prop))]
  · have h := sharedSignCorrelation c 1
    simp only [pow_one] at h
    have hm : (∫ z : Circle, (z : ℂ) ∂(biasedSignLaw c).toMeasure) = (c : ℝ) := by
      simpa [fourierMoment] using signMean c
    rw [hm, Complex.conj_ofReal] at h
    simpa only [pow_two, Complex.ofReal_mul] using h
  · have h := sharedSignCorrelation c 2
    have hm : (∫ z : Circle, (z : ℂ) ^ 2 ∂(biasedSignLaw c).toMeasure) = 1 := by
      change (∫ z : Circle, (z : ℂ) ^ 2 ∂bernoulliMeasure _ _ _) = _
      rw [integral_bernoulliMeasure]
      simp [Complex.real_smul]
    simpa [hm] using h

end

end ShiftLimits
