import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RealizeProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomFibres
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

set_option maxHeartbeats 800000

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Positive MarkedLaw Path ProcessLaw extend IsCompletelyMultiplicative
  IsMarkedShiftLimitAlong)
open NoiseSpec (Torus)
open LatticeSpec (ExponentVector)
open JointModelSpec (JointModelData IsAdmissibleJointModel jointProjectedMarkedLaw
  jointModelMarkedLaw jointModelLaw)
open SimultaneousStageSpec (phaseRow fixedPhase)
open private samplingMarks measurableSamplingMarks attachWord measurableAttachWord
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel

/-- The kernel lift and the explicit Haar-tag sampling have the same marked law. -/
private theorem markedLifts_eq {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (basis : Module.Basis (Fin m) ℤ Λ) (W : MarkedLaw (Torus m)) :
    RandomFibresSpec.markedLift basis W = JointModelSpec.liftJointMarked basis W := by
  apply ProbabilityMeasure.toMeasure_injective
  ext U hU
  change (W.toMeasure.prod _).map _ U =
    (((Kernel.deterministic _ measurableSamplingMarks ×ₖ
       (LatticeKernelSpec.torusLiftKernel basis).comap _ (measurable_snd.comp measurable_snd)).map
         attachWord) ∘ₘ W.toMeasure) U
  let tag (x : Path (Torus m) × Path (LatticeSpec.torusKernel basis)) :
      Path (Torus s) :=
    fun h => LatticeKernelSpec.torusSection basis (x.1 h) * (x.2 h : Torus s)
  have ht : Measurable tag := Measurable.of_eval fun h =>
    ((LatticeKernelSpec.measurable_torusSection basis).comp (measurable_fst.eval (a := h))).mul
      (measurable_subtype_coe.comp (measurable_snd.eval (a := h)))
  let f (x : (ResidueSpec.ProfiniteInt × ℝ × Path (Torus m)) ×
      Path (LatticeSpec.torusKernel basis)) :=
    (x.1.1, x.1.2.1, tag (x.1.2.2, x.2))
  have hf : Measurable f := measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (ht.comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  rw [Measure.map_apply hf hU, Measure.prod_apply (hf hU), Measure.bind_apply hU (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply' _ measurableAttachWord _ hU,
    Kernel.deterministic_prod_apply' _ _ _ (measurableAttachWord hU),
    Kernel.comap_apply]
  change _ = ((ShiftLimits.ProcessSpec.iid (LatticeKernelSpec.torusKernelHaar basis)).toMeasure.map
    (fun e => tag (x.2.2, e))) (Prod.mk (samplingMarks x) ⁻¹' (attachWord ⁻¹' U))
  have htag : Measurable (fun e : Path (LatticeSpec.torusKernel basis) => tag (x.2.2, e)) :=
    ht.comp measurable_prodMk_left
  rw [Measure.map_apply htag]
  · rfl
  · exact measurable_prodMk_left (measurableAttachWord hU)

theorem realizeJointModelAlong : JointRealizationSpec.realizeJointModelAlongStatement := by
  intro s b l a N ha hN hη
  obtain ⟨g, φ, hφ, hproj⟩ :=
    realizeProjection a N ha.1.1 ha.1.2.2.1 ha.1.2.2.2 hN hη
  let F (n : Positive) : Torus (b + l) :=
    Fin.append (fun i => fixedPhase a i (n : ℕ)) (fun i => g i (n : ℕ))
  have hF : IsCompletelyMultiplicative F := by
    intro n k
    funext i
    induction i using Fin.addCases with
    | left i =>
        simpa only [F, Pi.mul_apply, Fin.append_left, PNat.mul_coe] using
          (fixedPhase a i).map_mul n.pos k.pos
    | right i =>
        simpa only [F, Pi.mul_apply, Fin.append_right, PNat.mul_coe] using (g i).map_mul n.pos k.pos
  have hrow : extend F = phaseRow (fixedPhase a) g := by
    funext h i
    by_cases hh : 0 < h
    · induction i using Fin.addCases with
      | left i =>
          simpa only [ShiftSpec.extend, hh, dite_true, F, Fin.append_left, phaseRow] using
            congrFun (phaseExtension (fixedPhase a i)) h
      | right i =>
          simpa only [ShiftSpec.extend, hh, dite_true, F, Fin.append_right, phaseRow] using
            congrFun (phaseExtension (g i)) h
    · induction i using Fin.addCases with
      | left i =>
          simpa only [ShiftSpec.extend, hh, dite_false, Pi.one_apply, Fin.append_left, phaseRow] using
            congrFun (phaseExtension (fixedPhase a i)) h
      | right i =>
          simpa only [ShiftSpec.extend, hh, dite_false, Pi.one_apply, Fin.append_right, phaseRow] using
            congrFun (phaseExtension (g i)) h
  rw [← hrow] at hproj
  let : IsProbabilityMeasure (RandomFibresSpec.primeTagMeasure a.basis) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨e, he⟩ :=
    (RandomFibres.primeLiftMarkedConvergence a.basis F (N ∘ φ)
      (jointProjectedMarkedLaw a) hF hproj).exists
  rw [markedLifts_eq] at he
  exact ⟨RandomFibresSpec.primeLift a.basis F e, φ,
    (RandomFibres.primeLiftProjection a.basis F hF e).1, hφ, he⟩

theorem realizeJointModel : JointRealizationSpec.realizeJointModelStatement := by
  intro s b l a ha
  obtain ⟨N, hN, hη⟩ := ha.1.2.1
  obtain ⟨f, φ, hf, _, hlim⟩ := realizeJointModelAlong a N ha hN hη
  exact ⟨f, N ∘ φ, hf, hlim⟩

open ShiftLimits.ProcessSpec (Stationary iid firstProcessMarginal secondProcessMarginal)
open EntropySpec (processEntropy)
open ResidueSpec (ProfiniteInt translate residueHaar)
open JointModelSpec (JointLowerAngles jointLowerAngleLaw jointNoiseLaw jointNoiseEmbedding
  jointSignalWord jointPhaseWord)
open PolynomialSpec (unitIntervalUniform)
open private map_comp_probability from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RealizeProjection
open private stationary_map continuous_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private entropy_of_polynomial_support polynomial_support
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SimultaneousStage
open private polynomialFromCircle polynomialFromCircle_exp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private abbrev SignalInput {s b l : ℕ} (a : JointModelData s b l) :=
  ProfiniteInt × (ℝ × JointLowerAngles a)

private def signalInputLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProbabilityMeasure (SignalInput a) :=
  ⟨residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod
    (jointLowerAngleLaw a).toMeasure), inferInstance⟩

private def markedSignal {s b l : ℕ} (a : JointModelData s b l) (x : SignalInput a) :
    ProfiniteInt × ℝ × Path (Torus (b + l)) :=
  (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2)

private theorem measurable_markedSignal {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (markedSignal a) := by
  let assoc : SignalInput a × Path (Torus (b + l)) ≃ᵐ JointModelSpec.JointModelSample a :=
    MeasurableEquiv.prodAssoc
  have hi : Measurable (fun x : SignalInput a => assoc (x, (1 : Path (Torus (b + l))))) :=
    assoc.measurable.comp (measurable_id.prodMk measurable_const)
  have he : markedSignal a = fun x : SignalInput a =>
      JointModelSpec.jointProjectedSample a (assoc (x, (1 : Path (Torus (b + l))))) := by
    funext x
    change (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2) =
      (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2 * 1)
    rw [mul_one]
  rw [he]
  exact (measurableJointProjectedSample a).comp hi

private abbrev withoutNoise {s b l : ℕ} (a : JointModelData s b l) : JointModelData s b l :=
  { a with ρ := ⟨Measure.dirac 1, inferInstance⟩ }

private theorem noiseless_mem (l : ℕ) :
    (⟨Measure.dirac (1 : Torus l), inferInstance⟩ : ProbabilityMeasure (Torus l)) ∈
      NoiseSpec.torusNoise l := by
  apply subset_closure (s := {ρ : ProbabilityMeasure (Torus l) |
    ∃ K : NoiseSpec.PartSize → Torus l, NoiseSpec.IsIntervalStepMark K ∧
      NoiseSpec.stepNoiseLaw K = ρ})
  refine ⟨fun _ => 1, ⟨⟨∅, fun _ _ _ => rfl⟩, ⟨1, zero_lt_one, fun _ _ => rfl⟩⟩, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [NoiseSpec.stepNoiseLaw, ProbabilityMeasure.toMeasure_map]
  have he : NoiseSpec.stepProduct (fun _ => (1 : Torus l)) = fun _ => 1 := by
    funext p
    have h (i : ℕ) : NoiseSpec.extendMark (fun _ => (1 : Torus l)) (p i) = 1 := by
      unfold NoiseSpec.extendMark
      split <;> rfl
    simp [NoiseSpec.stepProduct, h]
  rw [he, Measure.map_const, measure_univ, one_smul]
  rfl

private theorem projected_noiseless {s b l : ℕ} (a : JointModelData s b l) :
    jointProjectedMarkedLaw (withoutNoise a) = (signalInputLaw a).map (markedSignal a) := by
  have he : JointModelSpec.jointNoiseEmbedding b (1 : Torus l) = 1 := by
    funext i
    induction i using Fin.addCases <;> simp [JointModelSpec.jointNoiseEmbedding]
  have hν : (iid (jointNoiseLaw (withoutNoise a))).toMeasure =
      Measure.dirac 1 := by
    change Measure.infinitePi (fun _ : ℤ =>
      ((Measure.dirac (1 : Torus l)).map (jointNoiseEmbedding b))) = _
    rw [Measure.map_dirac' (measurableJointNoiseEmbedding b l), he]
    exact Measure.infinitePi_dirac (1 : Path (Torus (b + l)))
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (JointModelSpec.jointProjectedSample (withoutNoise a))
    (residueHaar.prod (((unitIntervalUniform : Measure ℝ).prod
      (jointLowerAngleLaw a).toMeasure).prod
      (iid (jointNoiseLaw (withoutNoise a))).toMeasure)) =
      (signalInputLaw a).toMeasure.map (markedSignal a)
  let ν := (iid (jointNoiseLaw (withoutNoise a))).toMeasure
  have hassoc : Measure.map MeasurableEquiv.prodAssoc ((signalInputLaw a).toMeasure.prod ν) =
      residueHaar.prod (((unitIntervalUniform : Measure ℝ).prod
        (jointLowerAngleLaw a).toMeasure).prod ν) := Measure.prodAssoc_prod
  rw [← hassoc, Measure.map_map (measurableJointProjectedSample _)
    MeasurableEquiv.prodAssoc.measurable, show ν = Measure.dirac 1 from hν, Measure.prod_dirac,
    Measure.map_map ((measurableJointProjectedSample _).comp MeasurableEquiv.prodAssoc.measurable)
      measurable_prodMk_right]
  congr 1
  funext x
  change (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2 * 1) =
    (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2)
  rw [mul_one]

private def residuePhaseWord {s b l : ℕ} (a : JointModelData s b l) (x : SignalInput a) :
    Path (ProfiniteInt × Torus (b + l)) :=
  fun h => (translate h x.1, jointPhaseWord a x.2.1 x.2.2 h)

private def recoverResiduePhase {s b l : ℕ} (a : JointModelData s b l)
    (x : ProfiniteInt × ℝ × Path (Torus (b + l))) :
    Path (ProfiniteInt × Torus (b + l)) :=
  fun h => (translate h x.1,
    fun i => (ResidueSpec.localFactorPath (a.χ i) (a.w i) x.1 h)⁻¹ * x.2.2 h i)

private theorem measurable_recoverResiduePhase {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (recoverResiduePhase a) := Measurable.of_eval fun h =>
  ((continuous_translate h).measurable.comp measurable_fst).prodMk
    (Measurable.of_eval fun i =>
      (((measurableLocalFactorPath (a.χ i) (a.w i)).comp measurable_fst).eval (a := h)).inv.mul
        ((measurable_snd.snd.eval (a := h)).eval (a := i)))

private theorem recoverResiduePhase_markedSignal {s b l : ℕ} (a : JointModelData s b l) :
    recoverResiduePhase a ∘ markedSignal a = residuePhaseWord a := by
  funext x h
  simp [recoverResiduePhase, markedSignal, residuePhaseWord, JointModelSpec.jointSignalWord,
    JointModelSpec.jointPhaseWord]

/-- Realize the model with identity noise to obtain stationarity of the joint
residue and phase path. Dividing out the local factor commutes with translation. -/
private theorem residuePhase_stationary {s b l : ℕ} (a : JointModelData s b l)
    (ha : IsAdmissibleJointModel a) :
    Stationary ((signalInputLaw a).map (residuePhaseWord a)) := by
  obtain ⟨N, hN, hη⟩ := ha.1.2.1
  obtain ⟨g, φ, _, hlim⟩ := realizeProjection (withoutNoise a) N ha.1.1 ha.1.2.2.1
    (noiseless_mem l) hN hη
  let : PolishSpace Circle := (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let μ := jointProjectedMarkedLaw (withoutNoise a)
  have hm : μ.map BackgroundJoining.markedShift = μ :=
    BackgroundJoining.markedStationary _ _ μ hlim
  have hshift : Measurable (BackgroundJoining.markedShift (A := Torus (b + l))) :=
    ((continuous_translate 1).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd.snd))
  have he (x : ProfiniteInt × ℝ × Path (Torus (b + l))) :
      recoverResiduePhase a (BackgroundJoining.markedShift x) =
        ShiftSpec.shift (recoverResiduePhase a x) := by
    have hz (h : ℤ) : translate h (translate 1 x.1) = translate (h + 1) x.1 := by
      simp only [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add]
      ac_rfl
    funext h
    simp [recoverResiduePhase, BackgroundJoining.markedShift, BackgroundJoiningSpec.markedShift,
      ShiftSpec.shift, ShiftLimits.ProcessSpec.shift, ResidueSpec.localFactorPath, hz]
  have hmap : μ.map (recoverResiduePhase a) = (signalInputLaw a).map (residuePhaseWord a) := by
    rw [show μ = _ from projected_noiseless a, map_comp_probability _ (measurable_markedSignal a)
      (measurable_recoverResiduePhase a), recoverResiduePhase_markedSignal]
  rw [← hmap]
  change (μ.map _).map ShiftSpec.shift = μ.map _
  rw [map_comp_probability _ (measurable_recoverResiduePhase a) ShiftLimits.measurable_shift,
    show ShiftSpec.shift ∘ recoverResiduePhase a =
        recoverResiduePhase a ∘ BackgroundJoining.markedShift from funext fun x => (he x).symm,
    ← map_comp_probability _ hshift (measurable_recoverResiduePhase a), hm]


private theorem measurable_residuePhaseWord {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (residuePhaseWord a) := by
  rw [← recoverResiduePhase_markedSignal]
  exact (measurable_recoverResiduePhase a).comp (measurable_markedSignal a)

private theorem residuePhase_entropy {s b l : ℕ} (a : JointModelData s b l)
    (hs : Stationary ((signalInputLaw a).map (residuePhaseWord a))) :
    processEntropy ((signalInputLaw a).map (residuePhaseWord a)) = 0 := by
  let μ := (signalInputLaw a).map (residuePhaseWord a)
  apply processEntropyPairZero μ hs
  · change processEntropy (μ.map (fun x h => (x h).1)) = 0
    have hm : Measurable (fun (x : Path (ProfiniteInt × Torus (b + l))) h => (x h).1) :=
      Measurable.of_eval fun h => (measurable_pi_apply h).fst
    have he : μ.map (fun x h => (x h).1) = ZeroBackgroundSpec.profiniteResidueLaw := by
      change ((signalInputLaw a).map (residuePhaseWord a)).map _ = _
      rw [map_comp_probability _ (measurable_residuePhaseWord a) hm]
      apply ProbabilityMeasure.toMeasure_injective
      change (signalInputLaw a).toMeasure.map
        (ZeroBackgroundSpec.profiniteResiduePath ∘ Prod.fst) = residueHaar.map _
      have hz : Measurable ZeroBackgroundSpec.profiniteResiduePath :=
        Measurable.of_eval fun h => (continuous_translate h).measurable
      rw [← Measure.map_map hz measurable_fst, show (signalInputLaw a).toMeasure.map Prod.fst =
        residueHaar from by simp [signalInputLaw]]
    rw [he]
    exact profiniteResidueEntropyZero
  · let f (x : Path (ProfiniteInt × Torus (b + l))) (h : ℤ) := (x h).2
    have hf : Measurable f := Measurable.of_eval fun h => (measurable_pi_apply h).snd
    apply processEntropyJoiningZero (μ.map f) (stationary_map μ hs f hf fun _ => rfl)
    intro i
    let π (x : Path (Torus (b + l))) (h : ℤ) := x h i
    have hπ : Measurable π := Measurable.of_eval fun h => (measurable_pi_apply h).eval (a := i)
    let n : ℕ := Fin.addCases (fun _ : Fin b => 0) (fun j : Fin l => (a.degree j : ℕ)) i
    change processEntropy ((μ.map f).map π) = 0
    apply entropy_of_polynomial_support _ (stationary_map _ (stationary_map μ hs f hf fun _ =>
      rfl) π hπ fun _ => rfl) (n := n)
    have hsample : (μ.map f).map π =
        (signalInputLaw a).map (π ∘ f ∘ residuePhaseWord a) := by
      rw [map_comp_probability _ hf hπ, map_comp_probability _ (measurable_residuePhaseWord a)
        (hπ.comp hf)]
      rfl
    rw [hsample, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (hπ.comp (hf.comp (measurable_residuePhaseWord a))).aemeasurable
        (p := fun x => x ∈ Set.range (polynomialFromCircle n)) polynomial_support]
    apply Eventually.of_forall
    intro x
    dsimp only [n]
    induction i using Fin.addCases with
    | left j =>
        rw [Fin.addCases_left]
        refine ⟨fun _ => PolynomialSpec.fixedPhasePath (a.t j) (a.η j) x.2.1 0, ?_⟩
        funext h
        simp [polynomialFromCircle, π, f, residuePhaseWord, JointModelSpec.jointPhaseWord,
          PolynomialSpec.fixedPhasePath]
    | right j =>
        rw [Fin.addCases_right]
        let c : Fin ((a.degree j : ℕ) + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (x.2.2 j)
          (PolynomialSpec.leadingPhaseCoefficient (a.degree j) (a.β j) x.2.1)
        refine ⟨fun k => Circle.exp (c k), ?_⟩
        funext h
        rw [polynomialFromCircle_exp, Fin.sum_univ_castSucc]
        simp [c, π, f, residuePhaseWord, JointModelSpec.jointPhaseWord, PolynomialSpec.polynomialPhasePath]

private def signalLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProcessLaw (Torus (b + l)) :=
  (signalInputLaw a).map (fun x => (markedSignal a x).2.2)

private theorem signal_stationary_entropy {s b l : ℕ} (a : JointModelData s b l)
    (ha : IsAdmissibleJointModel a) :
    Stationary (signalLaw a) ∧ processEntropy (signalLaw a) = 0 := by
  let μ := (signalInputLaw a).map (residuePhaseWord a)
  let f (x : Path (ProfiniteInt × Torus (b + l))) (h : ℤ) (i : Fin (b+l)) :=
    ResidueSpec.localFactorPath (a.χ i) (a.w i) (x h).1 0 * (x h).2 i
  have hf : Measurable f := Measurable.of_eval fun h => Measurable.of_eval fun i =>
    (((measurableLocalFactorPath (a.χ i) (a.w i)).comp (measurable_pi_apply h).fst).eval (a := 0)).mul
      ((measurable_pi_apply h).snd.eval (a := i))
  have he : f ∘ residuePhaseWord a = (fun x => (markedSignal a x).2.2) := by
    funext x h i
    change (ResidueSpec.localFactorPath (a.χ i) (a.w i) (translate h x.1) 0) *
      jointPhaseWord a x.2.1 x.2.2 h i = jointSignalWord a x.1 x.2.1 x.2.2 h i
    simp [JointModelSpec.jointSignalWord, ResidueSpec.localFactorPath,
      ResidueSpec.translate, ResidueSpec.diagonal]
  have hmap : μ.map f = signalLaw a := by
    change ((signalInputLaw a).map (residuePhaseWord a)).map f =
      (signalInputLaw a).map (fun x => (markedSignal a x).2.2)
    rw [map_comp_probability _ (measurable_residuePhaseWord a) hf, he]
  have hs : Stationary μ := residuePhase_stationary a ha
  rw [← hmap]
  refine ⟨stationary_map μ hs f hf (fun _ => rfl), le_antisymm ?_ bot_le⟩
  exact (processEntropyFactorLe μ hs f hf (Eventually.of_forall fun _ => rfl)).trans
    (residuePhase_entropy a hs).le

private theorem projected_observation {s b l : ℕ} (a : JointModelData s b l) :
    (jointProjectedMarkedLaw a).map (fun x => x.2.2) =
      secondProcessMarginal (VectorSupportSpec.signalObservationLaw (signalLaw a) (jointNoiseLaw a)) := by
  let B := SignalInput a
  let W := Path (Torus (b + l))
  let ν := (iid (jointNoiseLaw a)).toMeasure
  let f (x : B) : W := (markedSignal a x).2.2
  have hf : Measurable f := (measurable_markedSignal a).snd.snd
  apply ProbabilityMeasure.toMeasure_injective
  change (((JointModelSpec.jointModelInputLaw a).map (JointModelSpec.jointProjectedSample a)).map
    (fun x => x.2.2)).toMeasure = _
  rw [map_comp_probability _ (measurableJointProjectedSample a) measurable_snd.snd]
  change (residueHaar.prod (((unitIntervalUniform : Measure ℝ).prod
    (jointLowerAngleLaw a).toMeasure).prod ν)).map
    (fun x : JointModelSpec.JointModelSample a => f (x.1, x.2.1) * x.2.2) = _
  let obs (x : W × W) : Path (Torus (b + l) × Torus (b + l)) :=
    fun h => (x.1 h, x.1 h * x.2 h)
  have hobs : Measurable obs := Measurable.of_eval fun h =>
    (measurable_fst.eval (a := h)).prodMk ((measurable_fst.eval (a := h)).mul (measurable_snd.eval (a := h)))
  have hsecond : Measurable (fun (x : Path (Torus (b + l) × Torus (b + l))) h =>
      (x h).2) := Measurable.of_eval fun h => (measurable_pi_apply h).snd
  change _ = (((signalInputLaw a : Measure B).map f).prod ν |>.map obs).map _
  rw [Measure.map_map hsecond hobs]
  have hp : ((signalInputLaw a : Measure B).map f).prod ν =
      ((signalInputLaw a : Measure B).prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (signalInputLaw a : Measure B) ν hf measurable_id)
  rw [hp, Measure.map_map (hsecond.comp hobs) (hf.prodMap measurable_id)]
  have hassoc : Measure.map MeasurableEquiv.prodAssoc ((signalInputLaw a).toMeasure.prod ν) =
      residueHaar.prod (((unitIntervalUniform : Measure ℝ).prod
        (jointLowerAngleLaw a).toMeasure).prod ν) := Measure.prodAssoc_prod
  rw [← hassoc, Measure.map_map _ MeasurableEquiv.prodAssoc.measurable]
  · rfl
  · exact Measurable.of_eval fun h =>
      ((hf.comp (measurable_fst.prodMk measurable_snd.fst)).eval (a := h)).mul (measurable_snd.snd.eval (a := h))

open NoiseSpec (torusCharacter torusFourierMoment)
open LatticeSpec (characterLattice survivingExponents latticeRowMap)
open private character_continuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

private theorem embeddedNoise_fourier {s b l : ℕ} (a : JointModelData s b l)
    (v : ExponentVector (b + l)) :
    torusFourierMoment (jointNoiseLaw a) v =
      torusFourierMoment a.ρ (fun i => v (Fin.natAdd b i)) := by
  change NoiseSpec.torusFourierMoment (a.ρ.map (JointModelSpec.jointNoiseEmbedding b)) v =
    NoiseSpec.torusFourierMoment a.ρ _
  unfold NoiseSpec.torusFourierMoment
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (measurableJointNoiseEmbedding b l).aemeasurable]
  · congr 1
    funext z
    congr 1
    simp [NoiseSpec.torusCharacter, Fin.prod_univ_add, JointModelSpec.jointNoiseEmbedding]
    rfl
  · exact (continuous_subtype_val.comp (character_continuous v)).aestronglyMeasurable

/-- The moving Fourier support spans its entire block, and every exponent
supported in the fixed block has Fourier coefficient one. -/
private theorem embeddedNoise_span {s b l : ℕ} (a : JointModelData s b l)
    (ha : IsAdmissibleJointModel a) :
    Submodule.span ℤ {v | torusFourierMoment (jointNoiseLaw a) v ≠ 0} = ⊤ := by
  let L := Submodule.span ℤ {v | torusFourierMoment (jointNoiseLaw a) v ≠ 0}
  let R : ExponentVector l →ₗ[ℤ] ExponentVector (b+l) :=
    { toFun := Fin.append (0 : ExponentVector b)
      map_add' := fun x y => by
        funext i
        induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      map_smul' := fun r x => by
        funext i
        induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right] }
  have hspan := (torusStabilizerTrivial a.ρ).mp ha.2
  have hr : ∀ w : ExponentVector l, R w ∈ L := by
    have hle : Submodule.span ℤ {w | torusFourierMoment a.ρ w ≠ 0} ≤ L.comap R := by
      apply Submodule.span_le.mpr
      intro w hw
      apply Submodule.subset_span
      simpa [embeddedNoise_fourier, R, Fin.append_right] using hw
    rw [hspan] at hle
    exact fun w => hle Submodule.mem_top
  apply top_unique
  intro v _
  have hleft : Fin.append (fun i => v (Fin.castAdd l i)) (0 : ExponentVector l) ∈ L := by
    apply Submodule.subset_span
    simp only [Set.mem_ofPred_eq, embeddedNoise_fourier, Fin.append_right]
    change NoiseSpec.torusFourierMoment a.ρ (0 : ExponentVector l) ≠ 0
    simp [NoiseSpec.torusFourierMoment, NoiseSpec.torusCharacter]
  have hm := L.add_mem hleft (hr (fun i => v (Fin.natAdd b i)))
  convert hm using 1
  funext i
  induction i using Fin.addCases <;> simp [R, Fin.append_left, Fin.append_right]

theorem jointModelCharacterLattice : JointRealizationSpec.jointModelCharacterLatticeStatement := by
  intro s b l a ha
  let W := (jointProjectedMarkedLaw a).map (fun x => x.2.2)
  have hs := signal_stationary_entropy a ha
  have hW : characterLattice W = ⊤ := by
    change Submodule.span ℤ (LatticeSpec.survivingExponents W) = ⊤
    rw [show W = _ from projected_observation a,
      (VectorSupport.survivingExponents_eq_fourierSupport (signalLaw a) (jointNoiseLaw a)
        hs.1 hs.2).1]
    exact embeddedNoise_span a ha
  change characterLattice (((JointModelSpec.liftJointMarked a.basis
    (jointProjectedMarkedLaw a))).map (fun x => x.2.2)) = a.lattice
  rw [liftJointMarkedObserved]
  let X := LatticeKernelSpec.torusLiftLaw a.basis W
  change characterLattice X = a.lattice
  apply le_antisymm
  · change Submodule.span ℤ (LatticeSpec.survivingExponents X) ≤ a.lattice
    apply Submodule.span_le.mpr
    rintro u ⟨F, v, j, hj, hm, rfl⟩
    exact by_contra fun h =>
      hm (torusLiftOffLatticeMoment a.basis W F v ⟨j, hj, h⟩)
  · rw [← latticeRowMap_range a.basis, ← Submodule.map_top, ← hW]
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro u ⟨F, v, j, hj, hm, rfl⟩
    apply Submodule.subset_span
    exact ⟨F, fun h => latticeRowMap a.basis (v h), j, hj,
      fun h => hm ((torusLiftOnLatticeMoment a.basis W F v).symm.trans h), rfl⟩

end
end ComplexShiftLimits
