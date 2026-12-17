import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPredictionLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteFibreEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary firstProcessMarginal secondProcessMarginal iid)

namespace ComplexShiftLimits.JointPredictionLaw

open JointPredictionLawSpec EntropySpec

noncomputable section

set_option maxHeartbeats 900000

variable {s b l : ℕ} (a : JointModelSpec.JointModelData s b l)

private theorem measurableObserve :
    Measurable (fun p : NoiseSpec.Torus (b + l) × Innovation a => observe a p.1 p.2) :=
  ((LatticeKernelSpec.measurable_torusSection a.basis).comp
    (measurable_fst.mul (measurable_fst.comp measurable_snd))).mul
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))

private theorem measurableObserveAt (y : NoiseSpec.Torus (b + l)) : Measurable (observe a y) :=
  (measurableObserve a).comp measurable_prodMk_left

private theorem measurableSiteLaw : Measurable (siteLaw a) := by
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have he (y : NoiseSpec.Torus (b + l)) : (siteLaw a y : Measure _) S =
      (innovationLaw a : Measure _) ((observe a y) ⁻¹' S) :=
    Measure.map_apply (measurableObserveAt a y) hS
  change Measurable (fun y => (siteLaw a y : Measure _) S)
  simp_rw [he]
  exact measurable_measure_prodMk_left (ν := (innovationLaw a : Measure _))
    (measurableObserve a hS)

private theorem translatedNoiseEntropy (y : NoiseSpec.Torus (b + l)) :
    EntropySpec.atomicEntropy (a.ρ.map (fun g => y * jointNoiseEmbedding b g)) = EntropySpec.atomicEntropy a.ρ := by
  apply FiniteFibreEntropy.injectiveObservation
  · exact (measurableJointNoiseEmbedding b l).const_mul _
  · intro g g' h
    have hh := mul_left_cancel h
    funext j
    simpa [jointNoiseEmbedding, JointModelSpec.jointNoiseEmbedding, Fin.append_right] using
      congrFun hh (Fin.natAdd b j)

private theorem siteLift (y : NoiseSpec.Torus (b + l)) :
    siteLaw a y = FiniteFibreEntropy.lift
      (a.ρ.map (fun g => y * jointNoiseEmbedding b g)) (LatticeKernelSpec.torusFibreKernel a.basis) := by
  let g : NoiseSpec.Torus (b + l) → NoiseSpec.Torus (b + l) := fun e => y * e
  have hg : Measurable g := measurable_id.const_mul _
  have he := measurableJointNoiseEmbedding b l
  have hbase :
      (a.ρ.map (fun e => y * jointNoiseEmbedding b e) : Measure _) =
        ((jointNoiseLaw a : Measure _).map g) := by
    change (a.ρ : Measure _).map (g ∘ jointNoiseEmbedding b) =
      ((a.ρ : Measure _).map (jointNoiseEmbedding b)).map g
    exact (Measure.map_map hg he).symm
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  change ((innovationLaw a : Measure _).map (observe a y)) S =
    ((a.ρ.map (fun e => y * jointNoiseEmbedding b e) : ProbabilityMeasure _) : Measure _).bind
      (LatticeKernelSpec.torusFibreKernel a.basis) S
  rw [Measure.map_apply (measurableObserveAt a y) hS, hbase,
    Measure.bind_apply hS (LatticeKernelSpec.torusFibreKernel a.basis).aemeasurable,
    lintegral_map ((LatticeKernelSpec.torusFibreKernel a.basis).measurable_coe hS) hg,
    show (innovationLaw a : Measure (Innovation a)) =
      (jointNoiseLaw a : Measure (NoiseSpec.Torus (b + l))).prod
        (LatticeKernelSpec.torusKernelHaar a.basis : Measure (LatticeSpec.torusKernel a.basis)) from rfl,
    Measure.prod_apply (measurableObserveAt a y hS)]
  congr 1 with e
  change (LatticeKernelSpec.torusKernelHaar a.basis : Measure _) ((fun t => observe a y (e, t)) ⁻¹' S) = _
  have hmul : Measurable (fun t : LatticeSpec.torusKernel a.basis =>
      LatticeKernelSpec.torusSection a.basis (g e) * (t : NoiseSpec.Torus s)) :=
    measurable_subtype_coe.const_mul _
  rw [show LatticeKernelSpec.torusFibreKernel a.basis (g e) =
    (LatticeKernelSpec.torusKernelHaar a.basis : Measure _).map
      (fun t : LatticeSpec.torusKernel a.basis => LatticeKernelSpec.torusSection a.basis (g e) * (t : NoiseSpec.Torus s)) from rfl,
    Measure.map_apply hmul hS]
  rfl

private theorem measurableProjection :
    Measurable (LatticeSpec.torusProjection a.basis) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun z : NoiseSpec.Torus s => ∏ j : Fin s, z j ^ (a.basis i : LatticeSpec.ExponentVector s) j)
  exact (continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _).measurable

theorem siteEntropy : siteEntropyStatement := by
  intro s b l a y
  let ν := a.ρ.map (fun g => y * jointNoiseEmbedding b g)
  have hsec := (canonicalTorusSection a.basis).2
  let p := LatticeSpec.torusProjection a.basis
  let η : ProbabilityMeasure p.ker := LatticeKernelSpec.torusKernelHaar a.basis
  letI : Measure.IsMulLeftInvariant (η : Measure p.ker) := by
    change Measure.IsMulLeftInvariant
      (LatticeKernelSpec.torusKernelHaar a.basis : Measure (LatticeSpec.torusKernel a.basis))
    infer_instance
  have hformula := FiniteFibreEntropy.haarCosets p
    (measurableProjection a) ν (LatticeKernelSpec.torusFibreKernel a.basis) η
    (ae_of_all _ fun w => ⟨LatticeKernelSpec.torusSection a.basis w, hsec w, rfl⟩)
  rw [siteLift]
  change EntropySpec.atomicEntropy (FiniteFibreEntropy.lift ν _) = entropyValue a
  unfold entropyValue
  obtain ⟨hle, r, c, F, _, _, hindex⟩ := torusKernelProduct a.basis
  split_ifs with h
  · have hpos : 0 < s - (b + l) := Nat.sub_pos_of_lt h
    let j : Fin (s - (b + l)) := ⟨0, hpos⟩
    letI : Infinite Circle := by
      let I := Set.Ioo (0 : ℝ) Real.pi
      letI : Infinite I := (Set.Ioo_infinite Real.pi_pos).to_subtype
      exact Infinite.of_injective (fun x : I => Circle.exp x) (by
        intro x z hx
        apply Subtype.ext
        have hx' : (x : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [x.2.1, Real.pi_pos], x.2.2.le⟩
        have hz' : (z : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [z.2.1, Real.pi_pos], z.2.2.le⟩
        exact (Circle.arg_exp hx'.1 hx'.2).symm.trans
          ((congrArg (fun v : Circle => Complex.arg (v : ℂ)) hx).trans (Circle.arg_exp hz'.1 hz'.2)))
    letI : Infinite (LatticeSpec.torusProjection a.basis).ker :=
      Infinite.of_injective (fun z : Circle => F.symm (1, fun _ => z))
        (fun _ _ hz => congrFun (congrArg Prod.snd (F.symm.injective hz)) j)
    exact hformula.2 Nat.card_eq_zero_of_infinite
  · have heq : b + l = s := by omega
    obtain ⟨e, _⟩ := kernelHaarUniform a.basis heq
    have hc : Nat.card (LatticeSpec.torusProjection a.basis).ker = a.lattice.toAddSubgroup.index :=
      (Nat.card_congr e).symm.trans (Nat.card_fin _)
    have hp : 0 < a.lattice.toAddSubgroup.index := by
      rw [hindex, ite_eq_left heq]
      exact Finset.prod_pos fun i _ => (r i).pos
    rw [(hformula.1 (hc.symm ▸ hp)).2, hc, show EntropySpec.atomicEntropy ν = EntropySpec.atomicEntropy a.ρ from
      translatedNoiseEntropy a y, add_comm]

open private stationary_pushforward probability_map_comp measurable_profiniteResiduePath
  residueTranslationPreserving profiniteResiduePath_translate measurable_pairFstPath
  measurable_pairSndPath pairFstPath pairSndPath
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
open private lowerAnglesExp measurable_evaluateLowerPhases
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary

open PolynomialStationarySpec (lowerPhaseHaar translateLowerPhases evaluateLowerPhases)
open PolynomialSpec (unitIntervalUniform)
open ResidueSpec (residueHaar)

private abbrev LatentAngles := ProfiniteInt × ℝ × JointLowerAngles a
private abbrev LatentPhases :=
  ProfiniteInt × ℝ × ((i : Fin l) → Fin (a.degree i : ℕ) → Circle)

private def angleLaw : ProbabilityMeasure (LatentAngles a) :=
  ⟨residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod
    (JointModelSpec.jointLowerAngleLaw a : Measure (JointLowerAngles a))), inferInstance⟩

private def phaseLaw : ProbabilityMeasure (LatentPhases a) :=
  ⟨residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod
    (Measure.pi fun i : Fin l => lowerPhaseHaar (a.degree i))), by
      letI (i : Fin l) : IsProbabilityMeasure (lowerPhaseHaar (a.degree i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
      infer_instance⟩

private def phaseCoordinates (x : LatentAngles a) : LatentPhases a :=
  (x.1, x.2.1, fun i j => Circle.exp (x.2.2 i j))

private theorem phaseCoordinatesPreserving :
    MeasurePreserving (phaseCoordinates a) (angleLaw a : Measure _) (phaseLaw a : Measure _) := by
  letI (i : Fin l) : IsProbabilityMeasure (lowerPhaseHaar (a.degree i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (measurePreserving_pi _ _ (fun i => lowerAnglesExp (a.degree i))))

private def phaseShift (x : LatentPhases a) : LatentPhases a :=
  (ResidueSpec.translate 1 x.1, x.2.1,
    fun i => translateLowerPhases (a.degree i) (a.β i) x.2.1 1 (x.2.2 i))

private theorem phaseShiftPreserving :
    MeasurePreserving (phaseShift a) (phaseLaw a : Measure _) (phaseLaw a : Measure _) := by
  letI (i : Fin l) : IsProbabilityMeasure (lowerPhaseHaar (a.degree i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  refine residueTranslationPreserving.prod
    ((MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).skew_product
      (g := fun u (z : (i : Fin l) → Fin (a.degree i : ℕ) → Circle) i => translateLowerPhases (a.degree i) (a.β i) u 1 (z i)) ?_ ?_)
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    apply Measurable.mul
    · apply Circle.exp.continuous.measurable.comp
      unfold PolynomialSpec.leadingPhaseCoefficient
      exact measurable_const.mul
        (measurable_const.div (measurable_const.mul (measurable_fst.pow_const _)))
    · have hj (k : Fin (a.degree i : ℕ)) :
          Measurable (fun x : ℝ × ((i : Fin l) → Fin (a.degree i : ℕ) → Circle) => x.2 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
      exact (hj j).mul (Finset.measurable_prod _ fun k _ => (hj k).pow_const _)
  · exact ae_of_all _ fun u => (measurePreserving_pi _ _
      (fun i => translateLowerPhasesPreserving (a.degree i) (a.β i) u 1)).map_eq

private def backgroundPath (x : LatentPhases a) : Path (ProfiniteInt × NoiseSpec.Torus (b + l)) :=
  fun h => (profiniteResiduePath x.1 h, Fin.append
    (fun i => PolynomialSpec.fixedPhasePath (a.t i) (a.η i) x.2.1 h)
    (fun i => evaluateLowerPhases (a.degree i) (a.β i) x.2.1 (x.2.2 i) h))

private theorem measurableBackgroundPath : Measurable (backgroundPath a) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.prodMk
  · exact (measurable_pi_apply h).comp (measurable_profiniteResiduePath.comp measurable_fst)
  · apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left j =>
        simp only [Fin.append_left]
        exact (measurable_pi_apply h).comp ((measurable_fixedPhasePath _ _).comp
          (measurable_fst.comp measurable_snd))
    | right j =>
        simp only [Fin.append_right]
        exact (measurable_pi_apply h).comp ((measurable_evaluateLowerPhases _ _).comp
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

private def rawBackground : ProcessLaw (ProfiniteInt × NoiseSpec.Torus (b + l)) :=
  (phaseLaw a).map (backgroundPath a)

private theorem rawBackgroundStationary : Stationary (rawBackground a) := by
  refine stationary_pushforward (phaseLaw a) (phaseShiftPreserving a)
    (measurableBackgroundPath a) ?_
  intro x
  funext h
  apply Prod.ext
  · exact congrFun (profiniteResiduePath_translate x.1) h
  · funext j
    induction j using Fin.addCases with
    | left i =>
      simp only [backgroundPath, phaseShift, ShiftLimits.ProcessSpec.shift, Fin.append_left]
      rfl
    | right i =>
      simpa only [backgroundPath, phaseShift, ShiftLimits.ProcessSpec.shift, Fin.append_right] using
        evaluateTranslateLowerPhases (a.degree i) (a.β i) x.2.1 1 (x.2.2 i) h

private def rateSignal (x : Path (ProfiniteInt × NoiseSpec.Torus (b + l))) : Path (NoiseSpec.Torus (b + l)) :=
  fun h i => ResidueSpec.localFactor (a.χ i) (a.w i) (x h).1 * (x h).2 i

private theorem measurableRateSignal : Measurable (rateSignal a) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro i
  apply Measurable.mul
  · convert ((measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath (a.χ i) (a.w i))).comp
      (measurable_fst.comp (measurable_pi_apply (X := fun _ : ℤ => ProfiniteInt × NoiseSpec.Torus (b + l)) h)) using 1
    funext x
    simp [Function.comp_def, ResidueSpec.localFactorPath, ResidueSpec.translate, ResidueSpec.diagonal]
  · exact (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply h))

private theorem rawBackground_fromAngles :
    rawBackground a = (angleLaw a).map (backgroundPath a ∘ phaseCoordinates a) := by
  rw [← probability_map_comp _ (phaseCoordinatesPreserving a).measurable
    (measurableBackgroundPath a)]
  have h : (angleLaw a).map (phaseCoordinates a) = phaseLaw a := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (phaseCoordinatesPreserving a).map_eq
  rw [h]
  rfl

private theorem signalLaw_eq : signalLaw a = (rawBackground a).map (rateSignal a) := by
  rw [rawBackground_fromAngles,
    probability_map_comp _ ((measurableBackgroundPath a).comp
      (phaseCoordinatesPreserving a).measurable) (measurableRateSignal a)]
  unfold signalLaw
  change (angleLaw a).map _ = _
  congr 1
  funext x h i
  simp only [Function.comp_apply, rateSignal, backgroundPath, phaseCoordinates,
    JointModelSpec.jointSignalWord, JointModelSpec.jointPhaseWord]
  apply congrArg (fun z => ResidueSpec.localFactor (a.χ i) (a.w i)
    (profiniteResiduePath x.1 h) * z)
  induction i using Fin.addCases with
  | left j => simp only [Fin.append_left]
  | right j =>
      simp only [Fin.append_right]
      exact (evaluateLowerPhasesExp (a.degree j) (a.β j) x.2.1 (x.2.2 j) h).symm

private theorem rawResidueMarginal : firstProcessMarginal (rawBackground a) = profiniteResidueLaw := by
  change ((phaseLaw a).map (backgroundPath a)).map pairFstPath = _
  rw [probability_map_comp _ (measurableBackgroundPath a) measurable_pairFstPath]
  change (phaseLaw a).map (profiniteResiduePath ∘ Prod.fst) = _
  rw [← probability_map_comp _ measurable_fst measurable_profiniteResiduePath]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  letI (i : Fin l) : IsProbabilityMeasure (lowerPhaseHaar (a.degree i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  change Measure.map Prod.fst (Measure.prod _ _) = ResidueSpec.residueHaar
  simp

private theorem rawPhaseEntropy :
    EntropySpec.processEntropy (secondProcessMarginal (rawBackground a)) = 0 := by
  let μ := secondProcessMarginal (rawBackground a)
  have hs : Stationary μ := stationary_pushforward _ ((ShiftLimits.stationary_iff_measurePreserving _).mp
    (rawBackgroundStationary a)) measurable_pairSndPath (fun _ => rfl)
  apply processEntropyJoiningZero μ hs
  intro i
  let row (x : Path (NoiseSpec.Torus (b + l))) : Path Circle := fun h => x h i
  have hrow : Measurable row :=
    Measurable.of_eval fun h => (measurable_pi_apply i).comp (measurable_pi_apply h)
  change EntropySpec.processEntropy ((secondProcessMarginal (rawBackground a)).map row) = 0
  rw [rawBackground_fromAngles]
  change EntropySpec.processEntropy
    ((((angleLaw a).map (backgroundPath a ∘ phaseCoordinates a)).map pairSndPath).map row) = 0
  have hp := (measurableBackgroundPath a).comp (phaseCoordinatesPreserving a).measurable
  rw [probability_map_comp _ hp measurable_pairSndPath,
    probability_map_comp _ (measurable_pairSndPath.comp hp) hrow]
  induction i using Fin.addCases with
  | left j =>
      have he :
          row ∘ (pairSndPath ∘ (backgroundPath a ∘ phaseCoordinates a)) =
            PolynomialSpec.fixedPhasePath (a.t j) (a.η j) ∘ (fun x : LatentAngles a => x.2.1) := by
        funext x h
        simp [row, Function.comp_def, pairSndPath, backgroundPath, phaseCoordinates]
      rw [he, ← probability_map_comp _ (show Measurable (fun x : LatentAngles a => x.2.1) from
        measurable_fst.comp measurable_snd) (measurable_fixedPhasePath _ _)]
      have hu : (angleLaw a).map (fun x => x.2.1) = unitIntervalUniform := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        change Measure.map (Prod.fst ∘ Prod.snd) (residueHaar.prod
          ((unitIntervalUniform : Measure ℝ).prod (JointModelSpec.jointLowerAngleLaw a : Measure (JointLowerAngles a)))) = _
        rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod]
        simp
      rw [hu]
      exact fixedPhaseEntropyZero _ _
  | right j =>
      let f (x : LatentAngles a) := (x.2.1, x.2.2 j)
      let F (x : ℝ × (Fin (a.degree j : ℕ) → ℝ)) :=
        PolynomialSpec.polynomialPhasePath (a.degree j) (a.β j) x.1 x.2
      have he : row ∘ (pairSndPath ∘ (backgroundPath a ∘ phaseCoordinates a)) = F ∘ f := by
        funext x h
        simpa only [row, Function.comp_apply, pairSndPath, backgroundPath, phaseCoordinates,
          Fin.append_right, F, f] using
          evaluateLowerPhasesExp (a.degree j) (a.β j) x.2.1 (x.2.2 j) h
      have hf : Measurable f := (measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      rw [he, ← probability_map_comp _ hf (measurable_polynomialPhasePath _ _)]
      have hu : (angleLaw a).map f = PolynomialSpec.polynomialInputLaw (a.degree j) := by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map (Prod.map id (fun θ : JointLowerAngles a => θ j) ∘ Prod.snd)
          (residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod (JointModelSpec.jointLowerAngleLaw a : Measure (JointLowerAngles a)))) =
            (unitIntervalUniform : Measure ℝ).prod (PolynomialSpec.lowerAngleLaw (a.degree j) : Measure _)
        rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
        simp only [measure_univ, one_smul]
        rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j), Measure.map_id]
        congr 1
        exact (measurePreserving_eval _ j).map_eq
      rw [hu]
      exact polynomialPhaseEntropyZero _ _

theorem background : backgroundStatement := by
  intro s b l a
  rw [signalLaw_eq]
  have hs := rawBackgroundStationary a
  have hzero : EntropySpec.processEntropy (rawBackground a) = 0 :=
    processEntropyPairZero _ hs (by rw [rawResidueMarginal a]; exact profiniteResidueEntropyZero)
      (rawPhaseEntropy a)
  exact ⟨stationary_pushforward _ ((ShiftLimits.stationary_iff_measurePreserving _).mp hs)
      (measurableRateSignal a) (fun _ => rfl),
    le_antisymm ((processEntropyFactorLe _ hs _ (measurableRateSignal a)
      (ae_of_all _ fun _ => rfl)).trans_eq hzero) bot_le⟩

private def sampleJoint (x : Path (NoiseSpec.Torus (b + l)) × Path (Innovation a)) :
    Path (NoiseSpec.Torus (b + l) × NoiseSpec.Torus s) :=
  fun h => (x.1 h, observe a (x.1 h) (x.2 h))

private theorem measurableSampleJoint : Measurable (sampleJoint a) := by
  apply Measurable.of_eval
  intro h
  have h₁ : Measurable (fun x : Path (NoiseSpec.Torus (b + l)) × Path (Innovation a) => x.1 h) :=
    (measurable_pi_apply h).comp measurable_fst
  have h₂ : Measurable (fun x : Path (NoiseSpec.Torus (b + l)) × Path (Innovation a) => x.2 h) :=
    (measurable_pi_apply h).comp measurable_snd
  exact h₁.prodMk ((measurableObserve a).comp (h₁.prodMk h₂))

private def sampleInput :
    ProbabilityMeasure (Path (NoiseSpec.Torus (b + l)) × Path (Innovation a)) :=
  ⟨(signalLaw a : Measure (Path (NoiseSpec.Torus (b + l)))).prod (iid (innovationLaw a) : Measure _), inferInstance⟩

private theorem firstMarginal : firstProcessMarginal (signalObservationLaw a) = signalLaw a := by
  change ((sampleInput a).map (sampleJoint a)).map pairFstPath = _
  rw [probability_map_comp _ (measurableSampleJoint a) measurable_pairFstPath]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.fst (Measure.prod _ _) = _
  simp

private theorem jointStationary : Stationary (signalObservationLaw a) := by
  exact stationary_pushforward (sampleInput a)
    (((ShiftLimits.stationary_iff_measurePreserving _).mp (background a).1).prod
      ((ShiftLimits.stationary_iff_measurePreserving _).mp (ShiftLimits.stationary_iid _)))
    (measurableSampleJoint a) (fun _ => rfl)

private theorem mapBlock (J : Finset ℤ) (w : Path (NoiseSpec.Torus (b + l))) :
      (iid (innovationLaw a) : Measure (Path (Innovation a))).map (fun e (i : J) => observe a (w i) (e i)) =
        Measure.pi (fun i : J => (siteLaw a (w i) : Measure _)) := by
    let g (z : J → Innovation a) (i : J) := observe a (w i) (z i)
    change (Measure.infinitePi (fun _ : ℤ => (innovationLaw a : Measure _))).map
      (g ∘ (J.restrict : Path (Innovation a) → (J → Innovation a))) = _
    have hg : Measurable g := Measurable.of_eval fun i =>
      (measurableObserveAt a (w i)).comp (measurable_pi_apply i)
    rw [← Measure.map_map hg (Finset.measurable_restrict J), Measure.infinitePi_map_restrict]
    exact Measure.pi_map_pi (fun i => (measurableObserveAt a (w i)).aemeasurable)

private theorem measurableBlock (J : Finset ℤ) :
    Measurable (fun w : Path (NoiseSpec.Torus (b + l)) =>
      (⟨Measure.pi (fun i : J => (siteLaw a (w i) : Measure _)), inferInstance⟩ :
        ProbabilityMeasure (J → NoiseSpec.Torus s))) := by
  let f (w : Path (NoiseSpec.Torus (b + l))) (e : Path (Innovation a)) (i : J) :=
    observe a (w i) (e i)
  have hf : Measurable (Function.uncurry f) :=
    Measurable.of_eval fun i => (measurable_pi_apply (i : ℤ)).comp
      (measurable_pairSndPath.comp (measurableSampleJoint a))
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  change Measurable (fun w : Path (NoiseSpec.Torus (b + l)) =>
    (Measure.pi (fun i : J => (siteLaw a (w i) : Measure _))) S)
  have he (w : Path (NoiseSpec.Torus (b + l))) : (Measure.pi
      (fun i : J => (siteLaw a (w i) : Measure (NoiseSpec.Torus s)))) S =
      (iid (innovationLaw a) : Measure (Path (Innovation a))) (f w ⁻¹' S) := by
    rw [← mapBlock a J w]
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hS
  simp_rw [he]
  exact measurable_measure_prodMk_left (ν := (iid (innovationLaw a) : Measure _)) (hf hS)

open private measurable_site from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

section

variable {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]

private theorem measurableBackground {P : Measure (Path (A × E))} :
    Measurable[observedField P pairFstPath Set.univ]
      (pairFstPath : Path (A × E) → Path A) :=
  (@measurable_pi_iff _ ℤ _ (observedField P pairFstPath Set.univ) _ _).mpr
    (fun i => measurable_site (P := P) (Y := pairFstPath) (Set.mem_univ i))

private theorem blockSampleIdentity
    (ν : ProcessLaw A) (ξ : ProcessLaw D) (V : Path A × Path D → Path (A × E))
    (hV : Measurable V) (hfirst : ∀ p h, (V p h).1 = p.1 h)
    (J : Finset ℤ) (K : Path A → ProbabilityMeasure (J → E)) (hK : Measurable K)
    (hpush : ∀ w, (ξ : Measure _).map (fun e (i : J) => (V (w,e) i).2) = (K w : Measure _)) :
    IsConditionalLaw (((ν : Measure _).prod (ξ : Measure _)).map V)
      (observedField (((ν : Measure _).prod (ξ : Measure _)).map V) pairFstPath Set.univ)
      (fun x (i : J) => (x i).2) (K ∘ pairFstPath) := by
  let M := (ν : Measure (Path A)).prod (ξ : Measure (Path D))
  let P := M.map V
  let X (x : Path (A × E)) (i : J) := (x i).2
  have hX : Measurable X := Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply (i : ℤ))
  refine ⟨hK.comp (measurableBackground (P := P)), ?_⟩
  intro S hS t ht
  let q (x : Path (A × E)) : ℝ≥0∞ := (K (pairFstPath x) : Measure _) S
  change (∫⁻ x in t, q x ∂P.completion) = P.completion (t ∩ X ⁻¹' S)
  obtain ⟨t', ⟨u, hu, rfl⟩, hae⟩ := ht
  let U : Set (Path A) := (fun w : Path A => fun i : (Set.univ : Set ℤ) => w i) ⁻¹' u
  have huMap : Measurable (fun w : Path A => fun i : (Set.univ : Set ℤ) => w i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have hU : MeasurableSet U := huMap hu
  have ht' : MeasurableSet (pairFstPath ⁻¹' U : Set (Path (A × E))) := measurable_pairFstPath hU
  change t =ᵐ[P] pairFstPath ⁻¹' U at hae
  have hq : Measurable q := (Measure.measurable_coe hS).comp
    ((hK.comp measurable_pairFstPath).subtype_val)
  have hid : @Measurable (NullMeasurableSpace (Path (A × E)) P) (Path (A × E)) _ _ id :=
    fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace _ P) (Path (A × E)) _ _ id P.completion = P :=
    (map_completion P measurable_id).trans Measure.map_id
  have hleft : (∫⁻ x in t, q x ∂P.completion) = ∫⁻ x in pairFstPath ⁻¹' U, q x ∂P := by
    calc
      _ = ∫⁻ x in pairFstPath ⁻¹' U, q x ∂P.completion :=
        congrArg (fun m : Measure (NullMeasurableSpace _ P) => ∫⁻ x, q x ∂m)
          (Measure.restrict_congr_set (μ := P.completion) hae)
      _ = ∫⁻ x in pairFstPath ⁻¹' U, q x ∂P :=
        (setLIntegral_map (μ := P.completion) ht' hq hid).symm.trans
          (congrArg (fun m : Measure (Path (A × E)) => ∫⁻ x in pairFstPath ⁻¹' U, q x ∂m) hmap)
  have hright : P.completion (t ∩ X ⁻¹' S) = P ((pairFstPath ⁻¹' U) ∩ X ⁻¹' S) :=
    measure_congr (μ := P) (hae.inter .rfl)
  refine hleft.trans (?_ : (∫⁻ x in pairFstPath ⁻¹' U, q x ∂P) =
    P ((pairFstPath ⁻¹' U) ∩ X ⁻¹' S)) |>.trans hright.symm
  change (∫⁻ x in pairFstPath ⁻¹' U, q x ∂M.map V) =
    (M.map V) ((pairFstPath ⁻¹' U) ∩ X ⁻¹' S)
  rw [setLIntegral_map ht' hq hV, Measure.map_apply hV (ht'.inter (hX hS))]
  have he : pairFstPath ∘ V = Prod.fst := funext fun p => funext fun h => hfirst p h
  rw [Set.preimage_inter, ← Set.preimage_comp, ← Set.preimage_comp, he]
  let f := X ∘ V
  have hf : Measurable f := hX.comp hV
  change (∫⁻ p in Prod.fst ⁻¹' U, q (V p) ∂M) = M (Prod.fst ⁻¹' U ∩ f ⁻¹' S)
  rw [← lintegral_indicator (measurable_fst hU)]
  change (∫⁻ p, (Prod.fst ⁻¹' U).indicator (q ∘ V) p ∂M) = _
  rw [show M = (ν : Measure (Path A)).prod (ξ : Measure (Path D)) from rfl,
    Measure.prod_apply ((measurable_fst hU).inter (hf hS)),
    lintegral_prod _ ((hq.comp hV).indicator (measurable_fst hU)).aemeasurable]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ U
  · have hqval (e : Path D) : q (V (w,e)) = (K w : Measure _) S :=
      congrArg (fun z => (K z : Measure _) S) (congrFun he (w,e))
    have hval (e : Path D) : (Prod.fst ⁻¹' U).indicator (q ∘ V) (w,e) = (K w : Measure _) S :=
      (Set.indicator_of_mem (show (w,e) ∈ Prod.fst ⁻¹' U from hw) _).trans (hqval e)
    simp_rw [hval, lintegral_const, measure_univ, mul_one]
    have hset : Prod.mk w ⁻¹' (Prod.fst ⁻¹' U ∩ f ⁻¹' S) =
        (fun e => f (w,e)) ⁻¹' S := by ext e; simp [hw]
    rw [hset]
    have hm : Measurable (fun e => f (w,e)) := hf.comp measurable_prodMk_left
    exact (congrArg (fun m : Measure (J → E) => m S) (hpush w).symm).trans
      (Measure.map_apply hm hS)
  · have hval (e : Path D) : (Prod.fst ⁻¹' U).indicator (q ∘ V) (w,e) = 0 :=
      Set.indicator_of_notMem (show (w,e) ∉ Prod.fst ⁻¹' U from hw) _
    simp_rw [hval, lintegral_zero]
    have hset : Prod.mk w ⁻¹' (Prod.fst ⁻¹' U ∩ f ⁻¹' S) = ∅ := by
      ext e
      simp [hw]
    rw [hset, measure_empty]

private theorem measurableKernelPath (P : Measure (Path (A × E)))
    (k : A → ProbabilityMeasure E) (hk : Measurable k) :
    Measurable[observedField P pairFstPath Set.univ]
      (fun (x : Path (A × E)) h => k (x h).1) :=
  (@measurable_pi_iff _ ℤ _ (observedField P pairFstPath Set.univ) _ _).mpr
    (fun i => hk.comp (measurable_site (P := P) (Y := pairFstPath) (Set.mem_univ i)))

end

private theorem blockIntegral (J : Finset ℤ) :
    IsConditionalLaw (signalObservationLaw a : Measure _)
      (observedField (signalObservationLaw a : Measure _) pairFstPath Set.univ)
      (fun x (i : J) => (x i).2) (finiteKernelProduct (siteLaws a) J) :=
  blockSampleIdentity (signalLaw a) (iid (innovationLaw a)) (sampleJoint a)
    (measurableSampleJoint a) (fun _ _ => rfl) J
    (fun w => ⟨Measure.pi (fun i : J => (siteLaw a (w i) : Measure (NoiseSpec.Torus s))), inferInstance⟩)
    (measurableBlock a J) (mapBlock a J)

theorem conditionalProduct : conditionalProductStatement := by
  intro s b l a
  refine ⟨jointStationary a, ?_, ?_, ae_of_all _ (fun _ => rfl), blockIntegral a⟩
  · rw [firstMarginal]
    exact (background a).2
  · exact measurableKernelPath (signalObservationLaw a : Measure _)
      (siteLaw a) (measurableSiteLaw a)

theorem prediction : predictionStatement := by
  intro s b l a
  obtain ⟨hp, hf, ht, hK, ho, hJ, _⟩ :=
    Recovery.recovery (signalObservationLaw a) (siteLaws a) (conditionalProduct a)
  exact ⟨hp, hf, ht, hK, ho, hJ⟩

open private sampleWith from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeKernel

private theorem sampleKernelComp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : ProbabilityMeasure A) (ξ : ProbabilityMeasure B)
    (f : A × B → C) (hf : Measurable f) :
    sampleWith ξ f hf ∘ₘ (ν : Measure A) =
      ((ν : Measure A).prod (ξ : Measure B)).map f := by
  ext S hS
  rw [Measure.bind_apply hS (sampleWith ξ f hf).aemeasurable,
    Measure.map_apply hf hS, Measure.prod_apply (hf hS)]
  congr 1 with x
  change ((ξ : Measure B).map (fun y => f (x, y))) S =
    (ξ : Measure B) (Prod.mk x ⁻¹' (f ⁻¹' S))
  exact Measure.map_apply (show Measurable (fun y => f (x,y)) from
    hf.comp measurable_prodMk_left) hS

private theorem iidPairMap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : ProbabilityMeasure A) (ξ : ProbabilityMeasure B) :
    ((iid ν : Measure _).prod (iid ξ : Measure _)).map
      (fun p : Path A × Path B => fun h => (p.1 h, p.2 h)) =
    Measure.infinitePi (fun _ : ℤ => (ν : Measure A).prod (ξ : Measure B)) := by
  apply Measure.eq_infinitePi
  intro J S hS
  have hzip : Measurable (fun p : Path A × Path B => fun h => (p.1 h, p.2 h)) :=
    ShiftLimits.measurable_pairPaths
  rw [Measure.map_apply hzip
    (MeasurableSet.pi J.countable_toSet (fun i _ => hS i))]
  -- Measurable boxes in the pair-valued alphabet need not be rectangles.
  -- First check each finite joint marginal by uniqueness on coordinate rectangles.
  let zip (p : Path A × Path B) (h : ℤ) := (p.1 h, p.2 h)
  let zipJ (p : (J → A) × (J → B)) (i : J) := (p.1 i, p.2 i)
  have hzJ : Measurable zipJ := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hz :
      ((Measure.pi (fun _ : J => (ν : Measure A))).prod
        (Measure.pi (fun _ : J => (ξ : Measure B)))).map zipJ =
      Measure.pi (fun _ : J => (ν : Measure A).prod (ξ : Measure B)) := by
      have he := (measurePreserving_arrowProdEquivProdArrow A B J
        (fun _ => (ν : Measure A)) (fun _ => (ξ : Measure B))).symm
      exact he.map_eq
  let R : Set (J → A × B) := (Set.univ : Set J).pi (fun i => S i)
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i => hS i
  have hpre : zip ⁻¹' ((J : Set ℤ).pi S) =
      (zipJ ∘ Prod.map (J.restrict : Path A → (J → A))
        (J.restrict : Path B → (J → B))) ⁻¹' R := by
    ext p
    simp [zip, zipJ, R, Finset.restrict, Set.mem_pi]
  rw [hpre, ← Measure.map_apply (hzJ.comp ((Finset.measurable_restrict J).prodMap
      (Finset.measurable_restrict J))) hR,
    ← Measure.map_map hzJ ((Finset.measurable_restrict J).prodMap
      (Finset.measurable_restrict J)),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict J) (Finset.measurable_restrict J)]
  change ((((Measure.infinitePi (fun _ : ℤ => (ν : Measure A))).map J.restrict).prod
    ((Measure.infinitePi (fun _ : ℤ => (ξ : Measure B))).map J.restrict)).map zipJ) R = _
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, hz, Measure.pi_pi]
  exact Finset.prod_attach J (fun i : ℤ => ((ν : Measure A).prod (ξ : Measure B)) (S i))

private def splitInnovation (x : Path (Innovation a)) :
    Path (NoiseSpec.Torus (b + l)) × Path (LatticeSpec.torusKernel a.basis) :=
  (pairFstPath x, pairSndPath x)

private theorem measurableSplitInnovation : Measurable (splitInnovation a) :=
  measurable_pairFstPath.prodMk measurable_pairSndPath

private theorem splitInnovation_map :
    (iid (innovationLaw a) : Measure _).map (splitInnovation a) =
      (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l)))).prod
        (iid (LatticeKernelSpec.torusKernelHaar a.basis) : Measure _) := by
  change (Measure.infinitePi
    (fun _ : ℤ => (jointNoiseLaw a : Measure (NoiseSpec.Torus (b + l))).prod
      (LatticeKernelSpec.torusKernelHaar a.basis : Measure (LatticeSpec.torusKernel a.basis)))).map
        (splitInnovation a) = _
  rw [← iidPairMap (jointNoiseLaw a) (LatticeKernelSpec.torusKernelHaar a.basis),
    Measure.map_map (measurableSplitInnovation a)
      (show Measurable (fun p : Path (NoiseSpec.Torus (b + l)) × Path (LatticeSpec.torusKernel a.basis) =>
        fun h => (p.1 h, p.2 h)) from ShiftLimits.measurable_pairPaths)]
  exact Measure.map_id

private def multiplyPaths {m : ℕ} (x : Path (NoiseSpec.Torus m) × Path (NoiseSpec.Torus m)) : Path (NoiseSpec.Torus m) :=
  x.1 * x.2

private theorem measurableMultiplyPaths {m : ℕ} : Measurable (@multiplyPaths m) :=
  measurable_fst.mul measurable_snd

private def projectedWordLaw : ProcessLaw (NoiseSpec.Torus (b + l)) :=
  (jointProjectedMarkedLaw a).map (fun x => x.2.2)

private theorem projectedWordLaw_measure :
    (projectedWordLaw a : Measure _) =
      ((signalLaw a : Measure (Path (NoiseSpec.Torus (b + l)))).prod (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l))))).map multiplyPaths := by
  have hs : Measurable (fun x : LatentAngles a => jointSignalWord a x.1 x.2.1 x.2.2) := by
    have h := (measurableJointProjectedSample a).comp
      (show Measurable (fun x : LatentAngles a =>
        (x.1, x.2, 1) : LatentAngles a → JointModelSample a) from
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hh := (measurable_snd.comp measurable_snd).comp h
    simpa [Function.comp_def, jointProjectedSample, JointModelSpec.jointProjectedSample] using hh
  have hπ : Measurable (fun x : ProfiniteInt × ℝ × Path (NoiseSpec.Torus (b + l)) => x.2.2) :=
    measurable_snd.comp measurable_snd
  rw [projectedWordLaw, jointProjectedMarkedLaw, JointModelSpec.jointProjectedMarkedLaw,
    probability_map_comp _ (measurableJointProjectedSample a) hπ, ProbabilityMeasure.toMeasure_map]
  change ((residueHaar.prod
    (((unitIntervalUniform : Measure ℝ).prod (JointModelSpec.jointLowerAngleLaw a : Measure (JointLowerAngles a))).prod
      (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l))))))).map
        ((fun x => x.2.2) ∘ jointProjectedSample a) = _
  rw [← Measure.prodAssoc_prod, Measure.map_map (hπ.comp (measurableJointProjectedSample a))
    MeasurableEquiv.prodAssoc.measurable]
  change (((angleLaw a : Measure _).prod (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l)))))).map
    (multiplyPaths ∘ Prod.map (fun x : LatentAngles a => jointSignalWord a x.1 x.2.1 x.2.2) id) = _
  rw [← Measure.map_map measurableMultiplyPaths (hs.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hs measurable_id, Measure.map_id]
  rfl

private def liftSample (x : Path (NoiseSpec.Torus (b + l)) × Path (LatticeSpec.torusKernel a.basis)) :
    Path (NoiseSpec.Torus s) :=
  fun h => LatticeKernelSpec.torusSection a.basis (x.1 h) * (x.2 h : NoiseSpec.Torus s)

private theorem measurableLiftSample : Measurable (liftSample a) :=
  Measurable.of_eval fun h =>
    ((LatticeKernelSpec.measurable_torusSection a.basis).comp
      ((measurable_pi_apply h).comp measurable_fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))

theorem observedLaw : observedLawStatement := by
  intro s b l a
  have hobs : JointModelSpec.jointModelLaw a = LatticeKernelSpec.torusLiftLaw a.basis (projectedWordLaw a) :=
    liftJointMarkedObserved a.basis (jointProjectedMarkedLaw a)
  rw [hobs]
  change ((sampleInput a).map (sampleJoint a)).map pairSndPath = _
  rw [probability_map_comp _ (measurableSampleJoint a) measurable_pairSndPath]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change ((signalLaw a : Measure (Path (NoiseSpec.Torus (b + l)))).prod (iid (innovationLaw a) : Measure _)).map
    (pairSndPath ∘ sampleJoint a) =
      sampleWith (iid (LatticeKernelSpec.torusKernelHaar a.basis)) (liftSample a) (measurableLiftSample a) ∘ₘ
        (projectedWordLaw a : Measure _)
  rw [sampleKernelComp, projectedWordLaw_measure]
  let ξ := (iid (LatticeKernelSpec.torusKernelHaar a.basis) : Measure (Path (LatticeSpec.torusKernel a.basis)))
  let ν := (iid (jointNoiseLaw a) : Measure (Path (NoiseSpec.Torus (b + l))))
  let σ := (signalLaw a : Measure (Path (NoiseSpec.Torus (b + l))))
  have hσ : IsProbabilityMeasure σ := inferInstance
  change (σ.prod (iid (innovationLaw a) : Measure _)).map (pairSndPath ∘ sampleJoint a) =
    (((σ.prod ν).map multiplyPaths).prod ξ).map (liftSample a)
  have hξ : IsProbabilityMeasure ξ := inferInstance
  have hν : IsProbabilityMeasure ν := inferInstance
  have hassoc := (measurePreserving_prodAssoc σ ν ξ).symm
  let F := liftSample a ∘ Prod.map (@multiplyPaths (b + l)) (id : Path (LatticeSpec.torusKernel a.basis) → _)
  have hF : Measurable F := (measurableLiftSample a).comp (measurableMultiplyPaths.prodMap measurable_id)
  have hsplit := measurableSplitInnovation a
  have hright : (((σ.prod ν).map multiplyPaths).prod ξ).map (liftSample a) =
      ((σ.prod ν).prod ξ).map F := by
    have hinner : ((σ.prod ν).map multiplyPaths).prod ξ =
        ((σ.prod ν).prod ξ).map (Prod.map (@multiplyPaths (b + l)) id) := by
      calc
        _ = ((σ.prod ν).map multiplyPaths).prod (ξ.map id) :=
          congrArg _ (Measure.map_id (μ := ξ)).symm
        _ = _ := Measure.map_prod_map _ _ measurableMultiplyPaths measurable_id
    rw [hinner, Measure.map_map (measurableLiftSample a)
      (measurableMultiplyPaths.prodMap measurable_id)]
  rw [hright, ← hassoc.map_eq, Measure.map_map hF hassoc.measurable]
  have hprod : σ.prod (ν.prod ξ) = (σ.prod (iid (innovationLaw a) : Measure (Path (Innovation a)))).map
      (Prod.map id (splitInnovation a)) := by
    rw [← splitInnovation_map a]
    exact (congrArg (fun μ => μ.prod
      ((iid (innovationLaw a) : Measure (Path (Innovation a))).map (splitInnovation a)))
        (Measure.map_id (μ := σ)).symm).trans (Measure.map_prod_map _ _ measurable_id hsplit)
  rw [hprod, Measure.map_map (hF.comp hassoc.measurable) (measurable_id.prodMap hsplit)] <;> rfl

theorem processEntropy : processEntropyStatement := by
  intro s b l a
  obtain ⟨_, _, _, _, _, _, h⟩ :=
    Recovery.recovery (signalObservationLaw a) (siteLaws a) (conditionalProduct a)
  rw [observedLaw a] at h
  rw [h]
  simp only [siteLaws, siteEntropy a, lintegral_const]
  let P : Measure (Path (NoiseSpec.Torus (b + l) × NoiseSpec.Torus s)) := signalObservationLaw a
  change entropyValue a * P Set.univ = entropyValue a
  exact (congrArg (fun x : ℝ≥0∞ => entropyValue a * x)
    (show P Set.univ = 1 from measure_univ)).trans (mul_one _)


end
end ComplexShiftLimits.JointPredictionLaw
