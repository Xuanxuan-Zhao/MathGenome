import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignsAndCounts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SignedResidues
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IndependentSigns
open Filter MeasureTheory ProbabilityTheory Set
open ComplexShiftLimits.EntropySpec
open ShiftLimits.ProcessSpec
open scoped Topology NNReal ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

namespace ArithmeticShiftLaws

open SignsAndCountsSpec IndependentSignsSpec GaussianPoissonLawSpec
open ResidueSpecs ScaleReadingsSpec SignedResiduesSpec

noncomputable section

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private primitiveResidue_continuous from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SignedResidues

private theorem signValue_eq_phase (n : ℕ) (s : ℚ) :
    signValue (primitiveSign n s) =
      (CountRowsSpec.liouvillePhase (primitiveArgument s n).toNat : ℂ).re := by
  classical
  set m := (primitiveArgument s n).toNat
  have hpow : ∀ k : ℕ, (-1 : Circle) ^ k = 1 ∨ (-1 : Circle) ^ k = -1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> simp [h]
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have hh := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hh
  change signValue (decide (CountRowsSpec.liouvillePhase m = (-1 : Circle))) = _
  rcases hpow (CountingFunctionsSpec.bigOmega m) with h | h
  · simp [signValue, show CountRowsSpec.liouvillePhase m = 1 from h, hne]
  · simp [signValue, show CountRowsSpec.liouvillePhase m = -1 from h]

private theorem observed_moebius (n : ℕ) (s : ℚ) :
    CoreSpec.signedExtension (0 : ℝ) (fun m => (ArithmeticFunction.moebius m : ℝ))
      (primitiveArgument s n) =
    primitiveMaskSample squarefreeMask s n * signValue (primitiveSign n s) := by
  rw [signValue_eq_phase]
  unfold ArithmeticShiftLaws.primitiveMaskSample SignedResiduesSpec.primitiveMaskSample
    CoreSpec.signedExtension
  split_ifs with h
  · have hp := ArithmeticShiftLaws.moebius_eq_mask_mul (primitiveArgument s n).toNat (by omega)
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.intCast_re] using congrArg Complex.re hp
  · simp

private theorem observed_totient (n : ℕ) (s : ℚ) :
    CoreSpec.signedExtension (0 : ℝ) (fun m => (CountRowsSpec.eulerTotient m : ℝ) / m)
      (primitiveArgument s n) =
    primitiveMaskSample totientMask s n := by
  unfold ArithmeticShiftLaws.primitiveMaskSample SignedResiduesSpec.primitiveMaskSample
    CoreSpec.signedExtension
  split_ifs with h
  · exact ArithmeticShiftLaws.totient_ratio_eq_mask _ (by omega)
  · rfl

private abbrev Unmarked := (ℚ → ℝ) × (ℝ × GaussianPoissonLawSpec.Observation)

private def rearrange (x : SignedObservation) : Unmarked × OrdinaryV89.ProfiniteInt :=
  (((fun s => signValue (x.1 s)), (x.2.1.2, x.2.2)), x.2.1.1)

private def assemble (x : (Unmarked × OrdinaryV89.ProfiniteInt) × (ℚ → ℝ × ℝ)) :
    SignsAndCountsSpec.Observation :=
  ((x.1.2, x.1.1.2.1), fun s =>
    let ε := x.1.1.1 s
    let μ := (x.2 s).1 * ε
    let g := x.1.1.2.2.1 s
    (ε, μ, (x.2 s).2, g, μ * g, x.1.1.2.2.2 s))

private theorem continuous_assemble : Continuous assemble := by
  have hs : Continuous signValue := continuous_of_discreteTopology
  unfold assemble
  fun_prop

private theorem measurable_limitingRows : Measurable limitingRows := by
  apply measurable_pi_iff.mpr
  intro s
  have hz := (primitiveResidue_continuous s).measurable.comp
    (measurable_fst.comp (measurable_fst.comp
      (measurable_snd : Measurable (Prod.snd : SignedObservation → _))))
  have hD := ArithmeticShiftLaws.maskMeasurability.2.1.comp hz
  have hA := ArithmeticShiftLaws.maskMeasurability.2.2.comp hz
  have hε : Measurable (fun x : SignedObservation => signValue (x.1 s)) :=
    (measurable_of_countable signValue).comp ((measurable_pi_apply s).comp measurable_fst)
  have hg : Measurable (fun x : SignedObservation => x.2.2.1 s) := by fun_prop
  have hq : Measurable (fun x : SignedObservation => x.2.2.2 s) := by fun_prop
  exact hε.prodMk ((hD.mul hε).prodMk (hA.prodMk (hg.prodMk
    (((hD.mul hε).mul hg).prodMk hq))))

set_option synthInstance.maxSize 512 in
theorem signsAndCountsLaw_conditional (h : signedCountsLawStatement) :
    signsAndCountsLawStatement := by
  intro hI hsep θ hθ N hN
  let target := markedSignedCountsTarget θ
  let row (j n : ℕ) : Unmarked :=
    ((fun s => signValue (primitiveSign n s)), ((n : ℝ) / (N j : ℕ), primitiveGaussianPoisson θ (N j) n))
  have hr : Continuous rearrange := by
    have hs : Continuous signValue := continuous_of_discreteTopology
    unfold rearrange
    fun_prop
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (h hI hsep θ hθ N hN) hr
  have hrw (j : ℕ) : (markedSignedCounts θ (N j)).map rearrange =
      (CoreSpec.uniformPrefix (N j).val (N j).pos).map
        (fun n : ℕ => (row j n, (n : OrdinaryV89.ProfiniteInt))) := by
    let sample (n : ℕ) : SignedObservation :=
      (primitiveSign n, (((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ)),
        primitiveGaussianPoisson θ (N j) n))
    exact probability_map_comp (CoreSpec.uniformPrefix (N j).val (N j).pos)
      (f := sample) (measurable_of_countable sample) hr.measurable
  simp only [hrw] at hh
  have ha := ArithmeticShiftLaws.adjoinSignedResidueMasks N row (target.map rearrange) hN hh
  have hout := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ha continuous_assemble
  have hseq (j : ℕ) :
      ((CoreSpec.uniformPrefix (N j).val (N j).pos).map
        (fun n : ℕ => ((row j n, (n : OrdinaryV89.ProfiniteInt)), fun s : ℚ =>
          (primitiveMaskSample squarefreeMask s n, primitiveMaskSample totientMask s n)))).map
          assemble = observedLaw θ (N j) := by
    rw [probability_map_comp _ (measurable_of_countable _) continuous_assemble.measurable]
    unfold observedLaw
    apply congrArg ((CoreSpec.uniformPrefix (N j).val (N j).pos).map)
    funext n
    refine Prod.ext ?_ ?_
    · rfl
    funext s
    simp only [Function.comp_apply, assemble, row, observedRows,
      GaussianPoissonLawSpec.primitiveGaussianPoisson,
      observed_moebius, observed_totient]
  let graph (x : Unmarked × OrdinaryV89.ProfiniteInt) :=
    (x, fun s : ℚ => (squarefreeMask (primitiveResidue s x.2),
      totientMask (primitiveResidue s x.2)))
  have hgraph : Measurable graph := by
    apply measurable_id.prodMk
    apply measurable_pi_iff.mpr
    intro s
    have hz := (primitiveResidue_continuous s).measurable.comp
      (measurable_snd : Measurable (Prod.snd : Unmarked × OrdinaryV89.ProfiniteInt → _))
    exact (ArithmeticShiftLaws.maskMeasurability.2.1.comp hz).prodMk
      (ArithmeticShiftLaws.maskMeasurability.2.2.comp hz)
  have hlim : (((target.map rearrange).map graph).map assemble) = limitingLaw θ := by
    rw [probability_map_comp _ hr.measurable hgraph,
      probability_map_comp _ (hgraph.comp hr.measurable) continuous_assemble.measurable]
    rfl
  change Tendsto _ atTop (𝓝 (((target.map rearrange).map graph).map assemble)) at hout
  simpa only [hseq, hlim] using hout

open private tendsto_map_of_ae_continuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor

private theorem primitiveArgument_int (h n : ℤ) :
    primitiveArgument (h : ℚ) n = n + h := by
  simp [ScaleReadingsSpec.primitiveArgument, ScaleReadingsSpec.primitiveSlope,
    ScaleReadingsSpec.primitiveIntercept]

private theorem primitiveResidue_int (h : ℤ) (z : OrdinaryV89.ProfiniteInt) :
    primitiveResidue (h : ℚ) z = translateValue h z := by
  simp [ScaleReadingsSpec.primitiveResidue, ScaleReadingsSpec.primitiveSlope,
    ScaleReadingsSpec.primitiveIntercept]

private theorem measurable_signOfReal : Measurable signOfReal :=
  measurable_const.piecewise measurableSet_Iio measurable_const

private theorem continuousAt_signOfReal {g : ℝ} (hg : g ≠ 0) :
    ContinuousAt signOfReal g := by
  rcases lt_or_gt_of_ne hg with h | h
  · apply continuousAt_const.congr
    filter_upwards [Iio_mem_nhds h] with t ht
    exact (ite_eq_left (show t < 0 from ht)).symm
  · apply continuousAt_const.congr
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (ite_eq_right (not_lt_of_gt (show 0 < t from ht))).symm

private def pairProjection (x : SignsAndCountsSpec.Observation) : Path SignPair :=
  fun h =>
    let r := x.2 (h : ℚ)
    (r.2.1, r.2.1 * signOfReal r.2.2.2.1)

private theorem measurable_pairProjection : Measurable pairProjection := by
  apply measurable_pi_iff.mpr
  intro h
  have hm : Measurable (fun x : SignsAndCountsSpec.Observation => (x.2 (h : ℚ)).2.1) := by
    fun_prop
  have hg : Measurable (fun x : SignsAndCountsSpec.Observation => (x.2 (h : ℚ)).2.2.2.1) := by
    fun_prop
  exact hm.prodMk (hm.mul (measurable_signOfReal.comp hg))

private theorem gaussian_coordinate_ae_ne (s : ℚ) :
    ∀ᵐ x ∂(markedSignedCountsTarget 1 : Measure SignedObservation), x.2.2.1 s ≠ 0 := by
  have hm : Measurable (fun x : SignedObservation => x.2.2.1 s) := by fun_prop
  have he : Measure.map (fun x : SignedObservation => x.2.2.1 s)
      (markedSignedCountsTarget 1 : Measure SignedObservation) = gaussianReal 0 1 := by
    change Measure.map
      ((fun g : ℚ → ℝ => g s) ∘ ((Prod.fst ∘ Prod.snd) ∘ Prod.snd))
      (markedSignedCountsTarget 1 : Measure SignedObservation) = _
    rw [← Measure.map_map (by fun_prop : Measurable (fun g : ℚ → ℝ => g s))
        (by fun_prop : Measurable ((Prod.fst ∘ Prod.snd) ∘ Prod.snd :
          SignedObservation → ℚ → ℝ)),
      ← Measure.map_map (by fun_prop : Measurable (Prod.fst ∘ Prod.snd :
        MarkedObservation → ℚ → ℝ)) measurable_snd,
      ← Measure.map_map measurable_fst measurable_snd]
    simp [IndependentSignsSpec.markedSignedCountsTarget,
      GaussianPoissonLawSpec.markedGaussianPoissonTarget, Measure.infinitePi_map_eval]
  apply (ae_map_iff hm.aemeasurable (measurableSet_singleton (0 : ℝ)).compl).mp
  rw [he]
  letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact (gaussianReal 0 1).ae_ne 0

set_option synthInstance.maxSize 512 in
theorem signsPairShiftLaw_conditional (h : signedCountsLawStatement) :
    signsPairShiftLawStatement := by
  intro hI hsep N hN
  have hm : Measurable (fun x : SignedObservation => (x.2.1, limitingRows x)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_limitingRows
  have hc : ∀ᵐ x ∂(limitingLaw 1 : Measure SignsAndCountsSpec.Observation),
      ContinuousAt pairProjection x := by
    have hk (k : ℤ) : ∀ᵐ x ∂(limitingLaw 1 : Measure SignsAndCountsSpec.Observation),
        (x.2 (k : ℚ)).2.2.2.1 ≠ 0 := by
      rw [limitingLaw, ProbabilityMeasure.toMeasure_map,
        ae_map_iff hm.aemeasurable]
      · exact gaussian_coordinate_ae_ne (k : ℚ)
      · exact (measurableSet_singleton (0 : ℝ)).compl.preimage (by fun_prop)
    filter_upwards [ae_all_iff.mpr hk] with x hx
    apply continuousAt_pi.mpr
    intro k
    have hm' : Continuous (fun y : SignsAndCountsSpec.Observation => (y.2 (k : ℚ)).2.1) := by
      fun_prop
    have hg : Continuous (fun y : SignsAndCountsSpec.Observation => (y.2 (k : ℚ)).2.2.2.1) := by
      fun_prop
    exact hm'.continuousAt.prodMk (hm'.continuousAt.mul
      ((continuousAt_signOfReal (hx k)).comp (f := fun y : SignsAndCountsSpec.Observation =>
        (y.2 (k : ℚ)).2.2.2.1) hg.continuousAt))
  have hl := tendsto_map_of_ae_continuous
    (signsAndCountsLaw_conditional h hI hsep 1 zero_lt_one N hN) measurable_pairProjection hc
  have hemp (j : ℕ) : (observedLaw ((1 : ℝ≥0) : ℝ) (N j)).map pairProjection =
      ShiftLawSpec.ordinaryEmpiricalLaw (0, 0) (pairRow (N j)) (N j) := by
    unfold observedLaw ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
    rw [probability_map_comp _ (measurable_of_countable _) measurable_pairProjection]
    congr 1
    funext n k
    simp only [Function.comp_apply, pairProjection, observedRows, primitiveArgument_int, shiftedRow]
    unfold CoreSpec.signedExtension
    split_ifs <;> simp [pairRow]
  have hlim : (limitingLaw 1).map pairProjection = pairLimit := by
    unfold limitingLaw pairLimit
    rw [probability_map_comp _ hm measurable_pairProjection]
    rfl
  simpa only [hemp, hlim] using hl

private theorem mask_zero_or_one (z : OrdinaryV89.ProfiniteInt) :
    squarefreeMask z = 0 ∨ squarefreeMask z = 1 := by
  change SignedResiduesSpec.squarefreeMask z = 0 ∨ SignedResiduesSpec.squarefreeMask z = 1
  rw [squarefreeMask_eq z]
  split_ifs <;> simp

private theorem visibleMask_pairPath (x : SignedObservation) (h : ℤ) :
    visibleMask (pairPath x) h = squarefreeMask (residuePath x h) := by
  change |squarefreeMask (primitiveResidue (h : ℚ) x.2.1.1) * signValue (x.1 (h : ℚ))| = _
  rw [primitiveResidue_int]
  change |squarefreeMask (residuePath x h) * signValue (x.1 (h : ℚ))| = _
  rcases mask_zero_or_one (residuePath x h) with hz | hz <;>
    cases x.1 (h : ℚ) <;> simp [hz, signValue]

private abbrev PairSample := OrdinaryV89.ProfiniteInt × (ℚ → Bool × ℝ)

private def readSample (x : SignedObservation) : PairSample :=
  (x.2.1.1, fun s => (x.1 s, x.2.2.1 s))

private def boolLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure boolLaw := by unfold boolLaw; infer_instance

private def siteNoise : Measure (Bool × ℝ) := boolLaw.prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure siteNoise := by unfold siteNoise; infer_instance

private def pairSampleLaw : Measure PairSample :=
  haarValue.prod (Measure.infinitePi fun _ : ℚ => siteNoise)

private instance : IsProbabilityMeasure pairSampleLaw := by unfold pairSampleLaw; infer_instance

open private infinitePi_split from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots

private theorem readSample_preserving :
    MeasurePreserving readSample (markedSignedCountsTarget 1 : Measure SignedObservation)
      pairSampleLaw := by
  have hm : Measurable readSample := by unfold readSample; fun_prop
  refine ⟨hm, ?_⟩
  let B := Measure.infinitePi (fun _ : ℚ => boolLaw)
  let G := Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)
  let C := Measure.infinitePi (fun _ : ℚ => poissonMeasure 1)
  let R := residuePositionLawValue.toMeasure
  let e := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ ℚ
  have he : Measure.map e.symm (B.prod G) = Measure.infinitePi (fun _ : ℚ => siteNoise) := by
    apply e.map_measurableEquiv_injective
    rw [MeasurableEquiv.map_map_symm]
    exact (infinitePi_split (fun _ : ℚ => boolLaw) (fun _ : ℚ => gaussianReal 0 1)).symm
  have hb : Measure.map (fun x : SignedObservation => (x.2.1.1, (x.1, x.2.2.1)))
      (B.prod (R.prod (G.prod C))) = haarValue.prod (B.prod G) := by
    apply Measure.ext_prod₃
    intro A B₀ T hA hB hT
    have hs : MeasurableSet (A ×ˢ B₀ ×ˢ T) := hA.prod (hB.prod hT)
    rw [Measure.map_apply (by fun_prop) hs]
    have hpre : (fun x : SignedObservation => (x.2.1.1, (x.1, x.2.2.1))) ⁻¹'
        (A ×ˢ B₀ ×ˢ T) = B₀ ×ˢ (A ×ˢ (univ : Set ℝ)) ×ˢ (T ×ˢ univ) := by
      ext x
      simp [and_left_comm]
    rw [hpre]
    have hpos : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    change (B.prod ((haarValue.prod positionMeasureValue).prod (G.prod C)))
        (B₀ ×ˢ (A ×ˢ (univ : Set ℝ)) ×ˢ (T ×ˢ univ)) = _
    simp only [Measure.prod_prod, measure_univ, mul_one]
    ac_rfl
  change Measure.map (Prod.map id e.symm ∘
      fun x : SignedObservation => (x.2.1.1, (x.1, x.2.2.1))) (B.prod (R.prod (G.prod C))) = _
  rw [← Measure.map_map (by fun_prop : Measurable (Prod.map id e.symm)) (by fun_prop), hb,
    ← Measure.map_prod_map _ _ measurable_id e.symm.measurable, Measure.map_id, he]
  rfl

private def basePath (z : OrdinaryV89.ProfiniteInt) : Path OrdinaryV89.ProfiniteInt :=
  fun h => translateValue h z

private theorem measurable_basePath : Measurable basePath :=
  measurable_pi_iff.mpr fun _ => (continuous_id.add continuous_const).measurable

private def pairFrom (z : OrdinaryV89.ProfiniteInt) (h : ℤ) (v : Bool × ℝ) : SignPair :=
  let m := squarefreeMask (translateValue h z) * signValue v.1
  (m, m * signOfReal v.2)

private theorem measurable_pairFrom (h : ℤ) :
    Measurable (fun x : OrdinaryV89.ProfiniteInt × (Bool × ℝ) => pairFrom x.1 h x.2) := by
  have hd : Measurable (fun x : OrdinaryV89.ProfiniteInt × (Bool × ℝ) =>
      squarefreeMask (translateValue h x.1)) := by
    exact maskMeasurability.2.1.comp
      ((continuous_id.add continuous_const).measurable.comp measurable_fst)
  have hm := hd.mul ((measurable_of_countable signValue).comp (measurable_fst.comp measurable_snd))
  exact hm.prodMk (hm.mul (measurable_signOfReal.comp (measurable_snd.comp measurable_snd)))

private def pairSamplePath (x : PairSample) : Path SignPair :=
  fun h => pairFrom x.1 h (x.2 (h : ℚ))

private theorem measurable_pairSamplePath : Measurable pairSamplePath := by
  apply measurable_pi_iff.mpr
  intro h
  change Measurable ((fun x : OrdinaryV89.ProfiniteInt × (Bool × ℝ) => pairFrom x.1 h x.2) ∘
    (fun x : PairSample => (x.1, x.2 (h : ℚ))))
  exact (measurable_pairFrom h).comp
    (measurable_fst.prodMk ((measurable_pi_apply (h : ℚ)).comp measurable_snd))

private theorem pairSamplePath_readSample (x : SignedObservation) :
    pairSamplePath (readSample x) = pairPath x := by
  funext h
  simp only [pairSamplePath, readSample, pairPath, limitingRows, pairFrom, primitiveResidue_int]

private theorem measurable_pairPath : Measurable pairPath := by
  rw [← show pairSamplePath ∘ readSample = pairPath from funext pairSamplePath_readSample]
  exact measurable_pairSamplePath.comp readSample_preserving.measurable

private theorem measurable_residuePath : Measurable residuePath :=
  measurable_basePath.comp ((measurable_fst : Measurable (Prod.fst : PairSample → _)).comp
    readSample_preserving.measurable)

private theorem gaussian_sign_mass :
    gaussianReal 0 1 (Iio 0) = 1 / 2 ∧ gaussianReal 0 1 (Ici 0) = 1 / 2 := by
  let γ := gaussianReal 0 1
  let : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hn : γ.map (fun x => -x) = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hsym : γ (Iio 0) = γ (Ioi 0) := by
    have he := congrArg (fun m : Measure ℝ => m (Iio 0)) hn
    rw [Measure.map_apply measurable_neg measurableSet_Iio] at he
    convert he.symm using 2
    ext x
    simp
  have hae : Ioi (0 : ℝ) =ᵐ[γ] Ici 0 := by
    filter_upwards [γ.ae_ne 0] with x hx
    simp only [mem_Ioi, mem_Ici]
    exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
  have heq := hsym.trans (measure_congr hae)
  have hadd := measure_add_measure_compl (μ := γ) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio, measure_univ, ← heq] at hadd
  have hh : γ (Iio 0) = 1 / 2 := by
    rw [← two_mul] at hadd
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 hadd
  exact ⟨hh, heq ▸ hh⟩

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfUnit_symm : unitInterval.symm halfUnit = halfUnit := by
  apply Subtype.ext
  norm_num [halfUnit, unitInterval.symm]

private theorem halfUnit_coe : (unitInterval.toNNReal halfUnit : ℝ≥0∞) = 2⁻¹ := by
  rw [← ENNReal.coe_inv_two]
  congr 1
  apply Subtype.ext
  change (1 / 2 : ℝ) = ((2 : ℝ≥0)⁻¹ : ℝ)
  norm_num

private theorem gaussian_sign_law :
    (gaussianReal 0 1).map signOfReal = fairRealSign.toMeasure := by
  classical
  ext A hA
  rw [Measure.map_apply measurable_signOfReal hA]
  change _ = bernoulliMeasure (-1 : ℝ) 1 halfUnit A
  rw [bernoulliMeasure_apply _ hA]
  by_cases h₁ : (-1 : ℝ) ∈ A <;> by_cases h₂ : (1 : ℝ) ∈ A
  · have he : signOfReal ⁻¹' A = univ := by ext x; by_cases hx : x < 0 <;> simp [signOfReal, hx, h₁, h₂]
    simp [he, h₁, h₂]
  · have he : signOfReal ⁻¹' A = Iio 0 := by ext x; by_cases hx : x < 0 <;> simp [signOfReal, hx, h₁, h₂]
    simp [he, h₁, h₂, gaussian_sign_mass.1, halfUnit_coe]
  · have he : signOfReal ⁻¹' A = Ici 0 := by
      ext x
      by_cases hx : x < 0
      · simp [signOfReal, hx, h₁, not_le_of_gt hx]
      · simp [signOfReal, hx, h₂, le_of_not_gt hx]
    simp [he, h₁, h₂, gaussian_sign_mass.2, halfUnit_symm, halfUnit_coe]
  · have he : signOfReal ⁻¹' A = ∅ := by ext x; by_cases hx : x < 0 <;> simp [signOfReal, hx, h₁, h₂]
    simp [he, h₁, h₂]

private theorem fairRealSign_neg :
    fairRealSign.toMeasure.map (fun y : ℝ => -y) = fairRealSign.toMeasure := by
  change (bernoulliMeasure (-1 : ℝ) 1 halfUnit).map _ = bernoulliMeasure (-1 : ℝ) 1 halfUnit
  rw [map_bernoulliMeasure' _ _ measurable_neg]
  simp only [bernoulliMeasure_def, halfUnit_symm, neg_neg]
  exact add_comm _ _

private theorem fairSign_pair_map :
    (fairRealSign.toMeasure.prod fairRealSign.toMeasure).map
      (fun v : SignPair => (v.1, v.1 * v.2)) =
    fairRealSign.toMeasure.prod fairRealSign.toMeasure := by
  apply (MeasurePreserving.skew_product
    (MeasurePreserving.id fairRealSign.toMeasure)
    (by fun_prop : Measurable (Function.uncurry (fun x y : ℝ => x * y))) ?_).map_eq
  have hae : ∀ᵐ x ∂fairRealSign.toMeasure, x = -1 ∨ x = 1 := by
    rw [ae_iff]
    change bernoulliMeasure (-1 : ℝ) 1 _ {x | ¬(x = -1 ∨ x = 1)} = 0
    simp [bernoulliMeasure_def]
  filter_upwards [hae] with x hx
  rcases hx with rfl | rfl
  · simpa only [neg_one_mul] using fairRealSign_neg
  · simp

private def sampleKernel (z : OrdinaryV89.ProfiniteInt) (h : ℤ) : ProbabilityMeasure SignPair :=
  if squarefreeMask (translateValue h z) = 1 then
    ⟨fairRealSign.toMeasure.prod fairRealSign.toMeasure, inferInstance⟩
  else ⟨Measure.dirac (0, 0), inferInstance⟩

private theorem pairFrom_map (z : OrdinaryV89.ProfiniteInt) (h : ℤ) :
    siteNoise.map (pairFrom z h) = (sampleKernel z h : Measure SignPair) := by
  rcases mask_zero_or_one (translateValue h z) with hd | hd
  · have hzero : pairFrom z h = fun _ => (0, 0) := by funext v; simp [pairFrom, hd]
    rw [hzero, Measure.map_const]
    simp [sampleKernel, hd]
  · have hbool : boolLaw.map signValue = fairRealSign.toMeasure := by
      unfold boolLaw fairRealSign
      rw [map_bernoulliMeasure' _ _ (measurable_of_countable signValue)]
      rfl
    have heq : pairFrom z h =
        (fun v : SignPair => (v.1, v.1 * v.2)) ∘ Prod.map signValue signOfReal := by
      funext v
      simp [pairFrom, hd]
    rw [heq, ← Measure.map_map (by fun_prop)
      ((measurable_of_countable signValue).prodMap measurable_signOfReal)]
    unfold siteNoise
    rw [← Measure.map_prod_map _ _ (measurable_of_countable signValue) measurable_signOfReal,
      hbool, gaussian_sign_law, fairSign_pair_map]
    simp [sampleKernel, hd]

private theorem sampleBlock_map (z : OrdinaryV89.ProfiniteInt) (J : Finset ℤ) :
    (Measure.infinitePi fun _ : ℚ => siteNoise).map
      (fun (x : ℚ → Bool × ℝ) (i : J) => pairFrom z i (x ((i : ℤ) : ℚ))) =
      Measure.pi (fun i : J => (sampleKernel z i : Measure SignPair)) := by
  let emb : ℤ ↪ ℚ := ⟨Int.cast, Int.cast_injective⟩
  let e := J.equivMap emb
  let r : (ℚ → Bool × ℝ) → J → Bool × ℝ := fun x i => x ((i : ℤ) : ℚ)
  have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply ((i : ℤ) : ℚ)
  have hrmap : (Measure.infinitePi fun _ : ℚ => siteNoise).map r =
      Measure.pi (fun _ : J => siteNoise) := by
    let E := MeasurableEquiv.piCongrLeft (fun _ : J => Bool × ℝ) e.symm
    have he : E ∘ (J.map emb).restrict = r := by
      funext x i
      simp only [Function.comp_apply, E, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
      rfl
    rw [← he, ← Measure.map_map E.measurable (Finset.measurable_restrict _),
      Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft e.symm (fun _ : J => siteNoise)
  let f (x : J → Bool × ℝ) (i : J) := pairFrom z i (x i)
  have hs (i : J) : Measurable (pairFrom z i) := by
    change Measurable ((fun x : OrdinaryV89.ProfiniteInt × (Bool × ℝ) => pairFrom x.1 i x.2) ∘
      Prod.mk z)
    exact (measurable_pairFrom i).comp measurable_prodMk_left
  have hf : Measurable f := measurable_pi_iff.mpr fun i => (hs i).comp (measurable_pi_apply i)
  change (Measure.infinitePi fun _ : ℚ => siteNoise).map (f ∘ r) = _
  rw [← Measure.map_map hf hr, hrmap, Measure.pi_map_pi (fun i => (hs i).aemeasurable)]
  simp only [pairFrom_map]

open private observed_all transportLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem productConditionalLaw {E : Type*} [MeasurableSpace E]
    (Y : PairSample → E) (hY : Measurable Y)
    (κ : OrdinaryV89.ProfiniteInt → ProbabilityMeasure E)
    (hκ : ∀ z, (κ z : Measure E) =
      (Measure.infinitePi fun _ : ℚ => siteNoise).map (Y ∘ Prod.mk z)) :
    IsConditionalLaw pairSampleLaw (observedField pairSampleLaw (basePath ∘ Prod.fst) univ)
      Y (κ ∘ Prod.fst) := by
  let M := Measure.infinitePi (fun _ : ℚ => siteNoise)
  let P := pairSampleLaw
  have hk : Measurable κ := by
    apply Measurable.subtype_mk
    apply Measure.measurable_measure.mpr
    intro A hA
    convert measurable_measure_prodMk_left (ν := M) (hY hA) using 1
    funext z
    exact (congrArg (fun m : Measure E => m A) (hκ z)).trans
      (Measure.map_apply (hY.comp measurable_prodMk_left) hA)
  let B : PairSample → Path OrdinaryV89.ProfiniteInt := basePath ∘ Prod.fst
  have hraw : Measurable[MeasurableSpace.comap B inferInstance] B :=
    Measurable.of_comap_le le_rfl
  have hle : MeasurableSpace.comap B inferInstance ≤ observedField P B univ :=
    le_eventuallyMeasurableSpace.trans (le_of_eq (observed_all P B).symm)
  let G := observedField P B univ
  have hread : @Measurable PairSample (Path OrdinaryV89.ProfiniteInt) G _ B :=
    fun t ht => hle _ (hraw ht)
  have hread0 : @Measurable PairSample OrdinaryV89.ProfiniteInt G _ (fun x => B x 0) :=
    (measurable_pi_apply (0 : ℤ)).comp hread
  have heval : (fun x => B x 0) = (Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) := by
    funext x
    simp [B, basePath, translateValue, diagonalValue]
  have hz := heval ▸ hread0
  refine ⟨hk.comp hz, fun A hA T hT => ?_⟩
  obtain ⟨T₀, ⟨V, hV, rfl⟩, hT₀⟩ := hT
  let W := (fun z : OrdinaryV89.ProfiniteInt => fun i : (univ : Set ℤ) => basePath z i) ⁻¹' V
  have hBW : Measurable (fun z : OrdinaryV89.ProfiniteInt => fun i : (univ : Set ℤ) => basePath z i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (i : ℤ)).comp measurable_basePath
  have hW : MeasurableSet W := hBW hV
  change T =ᵐ[P] Prod.fst ⁻¹' W at hT₀
  have hTc : T =ᵐ[P.completion] Prod.fst ⁻¹' W := hT₀
  rw [setLIntegral_congr hTc, measure_congr (hTc.inter (Filter.EventuallyEq.rfl))]
  letI : MeasurableSpace PairSample := Prod.instMeasurableSpace
  have hf : Measurable (fun x : PairSample => (κ x.1 : Measure E) A) :=
    (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp (hk.comp
      (measurable_fst : @Measurable PairSample OrdinaryV89.ProfiniteInt Prod.instMeasurableSpace _ Prod.fst)))
  have hS : MeasurableSet ((Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) ⁻¹' W) := measurable_fst hW
  let D := NullMeasurableSpace PairSample P
  let idc : D → PairSample := id
  have hidc : Measurable idc := fun _ hs => hs.nullMeasurableSet
  have hcomp : Measure.map idc P.completion = P :=
    (map_completion P (f := (id : PairSample → PairSample)) measurable_id).trans Measure.map_id
  have hl := setLIntegral_map (g := idc) (μ := P.completion) hS hf hidc
  change (∫⁻ x in Prod.fst ⁻¹' W, (κ x.1 : Measure E) A ∂Measure.map idc P.completion) =
    (∫⁻ x in (Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) ⁻¹' W,
      (κ (Prod.fst (idc x)) : Measure E) A ∂P.completion) at hl
  change (∫⁻ x in (Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) ⁻¹' W,
      (κ (Prod.fst (idc x)) : Measure E) A ∂P.completion) = _
  rw [← hl, hcomp]
  change _ = P.completion ((Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) ⁻¹' W ∩ Y ⁻¹' A)
  rw [Measure.completion_apply]
  change (∫⁻ x in Prod.fst ⁻¹' W, (κ x.1 : Measure E) A ∂haarValue.prod M) =
    (haarValue.prod M) (Prod.fst ⁻¹' W ∩ Y ⁻¹' A)
  rw [show (Prod.fst : PairSample → OrdinaryV89.ProfiniteInt) ⁻¹' W = W ×ˢ univ by ext v; simp,
    ← Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.lintegral_prod _ hf.aemeasurable, Measure.prod_apply ((hW.prod MeasurableSet.univ).inter (hY hA))]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [← lintegral_indicator hW]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ W
  · rw [indicator_of_mem hz, hκ, Measure.map_apply (hY.comp measurable_prodMk_left) hA]
    congr 1
    ext v
    simp [hz]
  · rw [indicator_of_notMem hz]
    have hempty : Prod.mk z ⁻¹' ((W ×ˢ univ) ∩ Y ⁻¹' A) = ∅ := by
      ext v
      simp [hz]
    rw [hempty, measure_empty]

private theorem pairProduct :
    RecoveryBridgeSpecs.RealizationProduct
      (markedSignedCountsTarget 1 : Measure SignedObservation) residuePath pairPath pairKernel := by
  have hb : Measurable (basePath ∘ (Prod.fst : PairSample → _)) :=
    measurable_basePath.comp measurable_fst
  constructor
  · intro h
    have hY : Measurable (fun x => pairSamplePath x h) :=
      (measurable_pi_apply h).comp measurable_pairSamplePath
    have hs (z : OrdinaryV89.ProfiniteInt) : Measurable (pairFrom z h) := by
      change Measurable ((fun x : OrdinaryV89.ProfiniteInt × (Bool × ℝ) => pairFrom x.1 h x.2) ∘ Prod.mk z)
      exact (measurable_pairFrom h).comp measurable_prodMk_left
    have hc := productConditionalLaw _ hY (fun z => sampleKernel z h) (fun z => by
      rw [show (fun x : PairSample => pairSamplePath x h) ∘ Prod.mk z =
          pairFrom z h ∘ (fun x : ℚ → Bool × ℝ => x (h : ℚ)) from rfl,
        ← Measure.map_map (hs z)
          (measurable_pi_apply (h : ℚ)), Measure.infinitePi_map_eval, pairFrom_map])
    have ht := (transportLaw readSample_preserving hb hY hc.1).mpr hc
    have heq : (fun x : PairSample => pairSamplePath x h) ∘ readSample =
        (fun x => pairPath x h) := funext fun x => congrFun (pairSamplePath_readSample x) h
    rwa [heq] at ht
  · intro J
    let Y (x : PairSample) (i : J) := pairSamplePath x i
    have hY : Measurable Y :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply (i : ℤ)).comp measurable_pairSamplePath
    have hc := productConditionalLaw Y hY (fun z => finiteKernelProduct sampleKernel J z)
      (fun z => (sampleBlock_map z J).symm)
    have ht := (transportLaw readSample_preserving hb hY hc.1).mpr hc
    have heq : Y ∘ readSample = fun x (i : J) => pairPath x i :=
      funext fun x => funext fun i => congrFun (pairSamplePath_readSample x) i
    rwa [heq] at ht

private theorem residuePath_map :
    (markedSignedCountsTarget 1).map residuePath = ComplexShiftLimits.ZeroBackgroundSpec.profiniteResidueLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map ((basePath ∘ Prod.fst) ∘ readSample)
    (markedSignedCountsTarget 1 : Measure SignedObservation) = Measure.map basePath haarValue
  rw [← Measure.map_map (measurable_basePath.comp
      (measurable_fst : Measurable (Prod.fst : PairSample → _))) readSample_preserving.measurable,
    readSample_preserving.map_eq, ← Measure.map_map measurable_basePath measurable_fst]
  simp [pairSampleLaw]

open private stationary_of_sample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem pairStationary :
    Stationary ((markedSignedCountsTarget 1).map (fun x => pairPaths (residuePath x) (pairPath x))) := by
  let q : ProbabilityMeasure PairSample := ⟨pairSampleLaw, inferInstance⟩
  let F (x : PairSample) := pairPaths (basePath x.1) (pairSamplePath x)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (((measurable_pi_apply i).comp measurable_basePath).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_pairSamplePath)
  have hmap : (markedSignedCountsTarget 1).map (fun x => pairPaths (residuePath x) (pairPath x)) =
      q.map F := by
    have hm : (markedSignedCountsTarget 1).map readSample = q := by
      apply ProbabilityMeasure.toMeasure_injective
      exact readSample_preserving.map_eq
    rw [← hm, probability_map_comp _ readSample_preserving.measurable hF]
    congr 1
    funext x
    change pairPaths (residuePath x) (pairPath x) =
      pairPaths (residuePath x) (pairSamplePath (readSample x))
    rw [pairSamplePath_readSample]
  rw [hmap]
  let e := (Equiv.addRight (1 : ℚ)).symm
  let S (w : ℚ → Bool × ℝ) := fun s => w (s + 1)
  have hS : MeasurePreserving S (Measure.infinitePi fun _ : ℚ => siteNoise)
      (Measure.infinitePi fun _ : ℚ => siteNoise) := by
    refine ⟨measurable_pi_iff.mpr fun s => measurable_pi_apply (s + 1), ?_⟩
    have hE : (MeasurableEquiv.piCongrLeft (fun _ : ℚ => Bool × ℝ) e :
        (ℚ → Bool × ℝ) → (ℚ → Bool × ℝ)) = S := by
      funext x s
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [← hE]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℚ => siteNoise) e
  have hz : MeasurePreserving (translateValue 1) haarValue haarValue := by
    change MeasurePreserving (fun z : OrdinaryV89.ProfiniteInt => z + diagonalValue 1)
      ComplexShiftLimits.ResidueSpec.residueHaar ComplexShiftLimits.ResidueSpec.residueHaar
    simpa only [add_comm] using
      ComplexShiftLimits.ResidueHaar.translationInvariant (diagonalValue 1)
  apply stationary_of_sample (P := q) (hz.prod hS) hF
  filter_upwards with x
  have htr (i : ℤ) : translateValue i (translateValue 1 x.1) = translateValue (i + 1) x.1 := by
    simp [translateValue, diagonalValue, add_assoc, add_comm (1 : OrdinaryV89.ProfiniteInt)]
  funext i
  refine Prod.ext (htr i) ?_
  change pairFrom (translateValue 1 x.1) i (x.2 ((i : ℚ) + 1)) =
    pairFrom x.1 (i + 1) (x.2 (((i + 1 : ℤ) : ℚ)))
  simp [pairFrom, htr]

private def kernelForMask (d : ℝ) : ProbabilityMeasure SignPair :=
  if d = 1 then ⟨fairRealSign.toMeasure.prod fairRealSign.toMeasure, inferInstance⟩
  else ⟨Measure.dirac (0, 0), inferInstance⟩

private theorem measurable_kernelForMask : Measurable kernelForMask :=
  measurable_const.piecewise (measurableSet_singleton _) measurable_const

private def maskForKernel (k : ProbabilityMeasure SignPair) : ℝ :=
  if (k : Measure SignPair) {(0, 0)} = 0 then 1 else 0

private theorem measurable_maskForKernel : Measurable maskForKernel :=
  measurable_const.piecewise
    ((measurableSet_singleton _).preimage
      ((Measure.measurable_coe (measurableSet_singleton _)).comp measurable_subtype_coe))
    measurable_const

private theorem maskForKernel_kernelForMask (d : ℝ) (hd : d = 0 ∨ d = 1) :
    maskForKernel (kernelForMask d) = d := by
  rcases hd with rfl | rfl
  · norm_num [maskForKernel, kernelForMask, Measure.dirac_apply']
  · have h0 : fairRealSign.toMeasure {(0 : ℝ)} = 0 := by
      simp [fairRealSign]
    have hp : (fairRealSign.toMeasure.prod fairRealSign.toMeasure) {(0, 0)} = 0 := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, h0, zero_mul]
    simp [maskForKernel, kernelForMask, hp]

private theorem measurable_visibleMask : Measurable visibleMask := by
  unfold visibleMask
  fun_prop

private def observedPairKernel (x : Path SignPair) : Path (ProbabilityMeasure SignPair) :=
  fun h => kernelForMask (visibleMask x h)

private theorem measurable_observedPairKernel : Measurable observedPairKernel :=
  measurable_pi_iff.mpr fun h =>
    measurable_kernelForMask.comp ((measurable_pi_apply h).comp measurable_visibleMask)

private theorem pairKernel_observed (x : SignedObservation) :
    observedPairKernel (pairPath x) = pairKernel x := by
  funext h
  simp only [observedPairKernel, visibleMask_pairPath]
  rfl

open private observedCongr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private ae_probability_ext from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge

private theorem pairLimit_kernelField {k : Path SignPair → Path (ProbabilityMeasure SignPair)}
    (hk : Measurable k)
    (he : pairKernel =ᵐ[(markedSignedCountsTarget 1 : Measure SignedObservation)] k ∘ pairPath) :
    kernelField (pairLimit : Measure (Path SignPair)) k =
      observedField (pairLimit : Measure (Path SignPair)) visibleMask univ := by
  let Q : Measure (Path SignPair) := pairLimit
  let P : Measure SignedObservation := markedSignedCountsTarget 1
  have hmap : Measure.map pairPath P = Q := ProbabilityMeasure.toMeasure_map _ |>.symm
  have hae : k =ᵐ[Q] observedPairKernel := by
    apply (ae_all_iff.mpr ?_).mono (fun _ h => funext h)
    intro j
    apply ae_probability_ext Q
    intro A hA
    let eval (y : Path (ProbabilityMeasure SignPair)) := (y j : Measure SignPair) A
    have hm : Measurable eval :=
      (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp (measurable_pi_apply j))
    change ∀ᵐ x ∂Q, eval (k x) = eval (observedPairKernel x)
    exact hmap ▸ (ae_map_iff measurable_pairPath.aemeasurable
      (measurableSet_eq_fun (hm.comp hk) (hm.comp measurable_observedPairKernel))).mpr (by
        filter_upwards [he] with x hx
        exact congrArg eval (hx.symm.trans (pairKernel_observed x).symm))
  change observedField Q k univ = observedField Q visibleMask univ
  rw [observedCongr hae]
  let decode (x : Path (ProbabilityMeasure SignPair)) : Path ℝ := fun h => maskForKernel (x h)
  have hd : Measurable decode :=
    measurable_pi_iff.mpr fun h => measurable_maskForKernel.comp (measurable_pi_apply h)
  have hinv : decode ∘ observedPairKernel =ᵐ[Q] visibleMask := by
    change ∀ᵐ x ∂Q, (decode ∘ observedPairKernel) x = visibleMask x
    rw [← hmap, ae_map_iff measurable_pairPath.aemeasurable
      (measurableSet_eq_fun (hd.comp measurable_observedPairKernel) measurable_visibleMask)]
    filter_upwards with x
    funext h
    change maskForKernel (kernelForMask (visibleMask (pairPath x) h)) = _
    rw [visibleMask_pairPath]
    exact maskForKernel_kernelForMask _ (mask_zero_or_one _)
  have completion_mono {m₁ m₂ : MeasurableSpace (Path SignPair)} (h : m₁ ≤ m₂) :
      @completedField (Path SignPair) MeasurableSpace.pi Q m₁ ≤
      @completedField (Path SignPair) MeasurableSpace.pi Q m₂ := by
    rintro A ⟨B, hB, he⟩
    exact ⟨B, h B hB, he⟩
  apply le_antisymm
  · rw [observed_all, observed_all]
    apply completion_mono
    let f (x : Path ℝ) : Path (ProbabilityMeasure SignPair) := fun h => kernelForMask (x h)
    have hf : Measurable f :=
      measurable_pi_iff.mpr fun h => measurable_kernelForMask.comp (measurable_pi_apply h)
    change MeasurableSpace.comap (f ∘ visibleMask) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  · rw [← observedCongr hinv, observed_all, observed_all, ← MeasurableSpace.comap_comp]
    exact completion_mono (MeasurableSpace.comap_mono hd.comap_le)

private theorem fairPair_entropy :
    atomicEntropy (kernelForMask 1) = 2 := by
  let μ := fairRealSign.toMeasure
  have hsingle (x : ℝ) (hx : x = -1 ∨ x = 1) : μ {x} = 1 / 2 := by
    change bernoulliMeasure (-1 : ℝ) 1 halfUnit {x} = _
    rcases hx with rfl | rfl <;>
      norm_num [bernoulliMeasure_apply, halfUnit_coe, halfUnit_symm]
  have hae : ∀ᵐ x ∂μ, x = -1 ∨ x = 1 := by
    rw [ae_iff]
    change bernoulliMeasure (-1 : ℝ) 1 _ {x | ¬(x = -1 ∨ x = 1)} = 0
    simp [bernoulliMeasure_def]
  let K := kernelForMask 1
  have hK : (K : Measure SignPair) = μ.prod μ := by simp [K, kernelForMask, μ]
  have hmass : ∀ᵐ x ∂(K : Measure SignPair), (K : Measure SignPair) {x} = 1 / 4 := by
    rw [hK]
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hae,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hae] with x hx hy
    change μ.prod μ {x} = 1 / 4
    rw [show {x} = {x.1} ×ˢ {x.2} from Set.singleton_prod_singleton.symm,
      Measure.prod_prod, hsingle _ hx, hsingle _ hy]
    simp only [one_div]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hlog : -Real.logb 2 (1 / 4 : ℝ) = 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ)^2)⁻¹ by norm_num, Real.logb_inv,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  change (∫⁻ x, pointInformation K x ∂(K : Measure SignPair)) = 2
  calc
    _ = ∫⁻ _x, (2 : ℝ≥0∞) ∂(K : Measure SignPair) := by
      apply lintegral_congr_ae
      filter_upwards [hmass] with x hx
      have hnum : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by norm_num
      norm_num [pointInformation, hx, hnum, hlog]
    _ = 2 := by simp

private theorem pairKernel_entropyIntegral :
    let P : Measure SignedObservation := markedSignedCountsTarget 1
    (∫⁻ x, atomicEntropy (pairKernel x 0) ∂P.completion) =
      ENNReal.ofReal (2 * squarefreeDensity) := by
  let P : Measure SignedObservation := markedSignedCountsTarget 1
  let A : Set OrdinaryV89.ProfiniteInt := {z | squarefreeMask z = 1}
  let f (x : SignedObservation) := x.2.1.1
  have hf : MeasurePreserving f P haarValue := by
    have hp : MeasurePreserving (Prod.fst : PairSample → OrdinaryV89.ProfiniteInt)
        pairSampleLaw haarValue := measurePreserving_fst
    exact hp.comp readSample_preserving
  have hA : MeasurableSet A := maskMeasurability.2.1 (measurableSet_singleton _)
  have hpoint (x : SignedObservation) :
      atomicEntropy (pairKernel x 0) = (f ⁻¹' A).indicator (fun _ => 2) x := by
    have h0 : residuePath x 0 = f x := by
      simp [residuePath, translateValue, diagonalValue, f]
    by_cases hx : f x ∈ A
    · have hk : pairKernel x 0 = kernelForMask 1 := by
        simp [pairKernel, kernelForMask, h0, show squarefreeMask (f x) = 1 from hx]
      rw [hk, fairPair_entropy, indicator_of_mem (show x ∈ f ⁻¹' A from hx)]
    · have hk : pairKernel x 0 = kernelForMask 0 := by
        simp [pairKernel, kernelForMask, h0, show squarefreeMask (f x) ≠ 1 from hx]
      rw [hk, indicator_of_notMem (show x ∉ f ⁻¹' A from hx)]
      simp [kernelForMask, atomicEntropy, lintegral_dirac, pointInformation, Measure.dirac_apply', Real.logb_one]
  change (∫⁻ x, atomicEntropy (pairKernel x 0) ∂P.completion) = _
  simp_rw [hpoint]
  have hm : MeasurableSet[NullMeasurableSpace.instMeasurableSpace (μ := P)]
      (f ⁻¹' A) := (hf.measurable hA).nullMeasurableSet
  let T : Set (NullMeasurableSpace SignedObservation P) := f ⁻¹' A
  change (∫⁻ x, T.indicator (fun _ => (2 : ℝ≥0∞)) x ∂P.completion) = _
  rw [lintegral_indicator_const (s := T) hm, Measure.completion_apply]
  change 2 * P (f ⁻¹' A) = _
  rw [hf.measure_preimage hA.nullMeasurableSet]
  have hd : squarefreeDensity = (haarValue A).toReal :=
    squarefreeMask_probability.symm
  rw [hd, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  norm_num

theorem signsPairEntropy_conditional : signsPairEntropyStatement := by
  have hz : processEntropy ((markedSignedCountsTarget 1).map residuePath) = 0 :=
    residuePath_map ▸ ComplexShiftLimits.profiniteResidueEntropyZero
  obtain ⟨k, hk, he, _, _, _, _, _, hent⟩ :=
    KernelRecovery.realizedRecovery (markedSignedCountsTarget 1) residuePath pairPath
      measurable_residuePath measurable_pairPath pairStationary hz pairKernel pairProduct
  have hp := hk.1.2.2.2.2.1
  have hfield := pairLimit_kernelField hk.2.1 he
  exact ⟨pairStationary, hz, pairProduct, visibleMask_pairPath, hfield ▸ hp,
    hent.trans pairKernel_entropyIntegral⟩

end
end ArithmeticShiftLaws

theorem _root_.«ArithmeticShiftLaws».«signsAndCountsLaw» : _root_.«ArithmeticShiftLaws».«SignsAndCountsSpec».«signsAndCountsLawStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsAndCountsLaw_conditional» (@_root_.«ArithmeticShiftLaws».«signedCountsLaw»)
theorem _root_.«ArithmeticShiftLaws».«signsPairEntropy» : _root_.«ArithmeticShiftLaws».«SignsAndCountsSpec».«signsPairEntropyStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsPairEntropy_conditional»
theorem _root_.«ArithmeticShiftLaws».«signsPairShiftLaw» : _root_.«ArithmeticShiftLaws».«SignsAndCountsSpec».«signsPairShiftLawStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsPairShiftLaw_conditional» (@_root_.«ArithmeticShiftLaws».«signedCountsLaw»)
