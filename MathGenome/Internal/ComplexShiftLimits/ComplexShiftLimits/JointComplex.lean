import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointComplex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedClassification
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorObservable
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorEquivalence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteInvariant
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.JointComplex

open ShiftSpec (Path shift ProcessLaw MarkedLaw processMarginal)
open NoiseSpec (Torus)
open ResidueSpec (ProfiniteInt translate residueHaar)
open JointMaskedSpec MaskedKernelSpec VectorObservableSpec VectorEquivalenceSpec
open JointComplexSpec
open JointErgodicSpec (FullDepth rawLaw liftedRawLaw rawShift topLaw row inputTops)
open CharacterOrbitsSpec (Lower LowerIndex coefficients backgroundShift backgroundMeasure)
open TopLawSpec (PhaseModel)
open ShiftLimits.ProcessSpec (iid)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

noncomputable section

variable {s b l : ℕ}

open private frozenSample_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorEquivalence
open private measurable_word measurable_top sample_geometry top_shift from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorObservable
open private joint_stationary iid_pairNoise from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private coefficients_eq_snoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic
open private continuous_project from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier

private theorem degrees_eq (d : JointMaskedModelData s b l) :
    VectorAmbiguitySpec.degrees d = JointErgodicSpec.degrees d.phase := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [VectorAmbiguitySpec.degrees, JointErgodicSpec.degrees, row, PhaseModel.degree]
  | right i => simp [VectorAmbiguitySpec.degrees, JointErgodicSpec.degrees, row, PhaseModel.degree]

private theorem observation_map (d : JointMaskedModelData s b l) :
    (jointLaw d : Measure (Sample s b l)).map observation = (jointMaskedLaw d : Measure _) := by
  have h := congrArg (fun p : MarkedLaw (Fin s → ℂ) => p.map (fun x => x.2.2))
    (MaskedKernel.markedMarginal d)
  -- Forget both sampling marks.
  have hm : Measurable (fun x : Sample s b l => ((x 0).1.1, (x 0).1.2.1, observation x)) :=
    (((measurable_pi_apply (0 : ℤ)).fst.fst).prodMk
      (((measurable_pi_apply (0 : ℤ)).fst.snd.fst).prodMk measurable_word))
  have hh := congrArg (fun m : ProcessLaw (Fin s → ℂ) => (m : Measure (Path (Fin s → ℂ)))) h
  simp only [jointMaskedLaw, ProbabilityMeasure.toMeasure_map] at hh ⊢
  exact (Measure.map_map measurable_snd.snd hm).symm.trans hh

open private pairNoise measurable_pairNoise from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private frozenSample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorEquivalence
open private flattenLower frozenWord_shift measurableFrozenFamily from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic

private abbrev Raw (d : JointMaskedModelData s b l) :=
  JointErgodicSpec.Raw d.phase × Path (JointErgodicSpec.Tag d.phase)

private abbrev FrozenInput (d : JointMaskedModelData s b l) :=
  ProfiniteInt × ApproximateSelectorSpec.LowerCoefficients (VectorAmbiguitySpec.degrees d) ×
    Path (JointMaskedSiteNoise d)

private abbrev frozenInputLaw (d : JointMaskedModelData s b l) : Measure (FrozenInput d) :=
  residueHaar.prod ((lowerLaw d).prod (iid (jointMaskedSiteNoiseLaw d) : Measure _))

private instance frozenInputProbability (d : JointMaskedModelData s b l) :
    IsProbabilityMeasure (frozenInputLaw d) := by
  unfold frozenInputLaw lowerLaw
  infer_instance

private theorem unflatten_preserving (d : JointMaskedModelData s b l) :
    ∃ f : Lower (JointErgodicSpec.degrees d.phase) →
        ApproximateSelectorSpec.LowerCoefficients (VectorAmbiguitySpec.degrees d),
      MeasurePreserving f (Measure.pi fun _ => TopLawSpec.haar) (lowerLaw d) ∧
      ∀ T x i, ApproximateSelectorSpec.fixedTopPaths T (f x) i =
        TopCoordinatesSpec.binomialPhase (coefficients T x i) := by
  unfold lowerLaw
  rw [degrees_eq d]
  let f : Lower (JointErgodicSpec.degrees d.phase) →
      ApproximateSelectorSpec.LowerCoefficients (JointErgodicSpec.degrees d.phase) :=
    fun c i j => c ⟨i, j⟩
  have hf : Measurable f := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => measurable_pi_apply (⟨i, j⟩ : LowerIndex (JointErgodicSpec.degrees d.phase))
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · rw [← (flattenLower d.phase).map_eq, Measure.map_map hf (flattenLower d.phase).measurable]
    exact Measure.map_id
  · intro T c i
    rw [coefficients_eq_snoc]
    unfold ApproximateSelectorSpec.fixedTopPaths
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp [f]

private def emit (d : JointMaskedModelData s b l)
    (x : ProfiniteInt × Path (Torus (b + l)) × Path (JointErgodicSpec.Tag d.phase)) :
    Path (Fin s → ℂ) :=
  fun h => jointMaskedLetter d (translate h x.1)
    (LatticeKernelSpec.torusSection d.phase.basis (x.2.1 h) * (x.2.2 h : Torus s))

open private measurableLetter measurableTranslate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked

attribute [local irreducible] JointMaskedSpec.jointMaskedLetter ResidueSpec.translate

private theorem measurable_emit (d : JointMaskedModelData s b l) : Measurable (emit d) := by
  apply Measurable.of_eval
  intro h
  let Ω := ProfiniteInt × Path (Torus (b + l)) × Path (JointErgodicSpec.Tag d.phase)
  have hz : Measurable (fun x : Ω => translate h x.1) :=
    (measurableTranslate h).comp measurable_fst
  have hw : Measurable (fun x : Ω => x.2.1 h) :=
    (measurable_pi_apply h).comp measurable_snd.fst
  have ht : Measurable (fun x : Ω => (x.2.2 h : Torus s)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd.snd)
  let F : Ω → ProfiniteInt × Torus s := fun x =>
    (translate h x.1, LatticeKernelSpec.torusSection d.phase.basis (x.2.1 h) * (x.2.2 h : Torus s))
  have hF : Measurable F := hz.prodMk
    (((LatticeKernelSpec.measurable_torusSection d.phase.basis).comp hw).mul ht)
  change Measurable ((fun p : ProfiniteInt × Torus s => jointMaskedLetter d p.1 p.2) ∘ F)
  exact (measurableLetter d).comp hF

attribute [local semireducible] JointMaskedSpec.jointMaskedLetter ResidueSpec.translate

private def frozenRawWord (d : JointMaskedModelData s b l)
    (e : ResidueFourierSpec.Residues FullDepth → ProfiniteInt)
    (T : Torus (b + l)) (x : Raw d) : Path (Fin s → ℂ) :=
  emit d (e x.1.1.1, JointErgodicSpec.frozenWord d.phase e T x.1, x.2)

private theorem measurable_frozenRawWord (d : JointMaskedModelData s b l)
    {e : ResidueFourierSpec.Residues FullDepth → ProfiniteInt} (he : Measurable e) :
    Measurable (fun x : Torus (b + l) × Raw d => frozenRawWord d e x.1 x.2) :=
  (measurable_emit d).comp ((he.comp measurable_snd.fst.fst.fst).prodMk
    (((measurableFrozenFamily d.phase he).snd.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))

private theorem frozenRaw_map (d : JointMaskedModelData s b l)
    (e : ResidueFourierSpec.Residues FullDepth → ProfiniteInt)
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) residueHaar)
    (T : Torus (b + l)) :
    (liftedRawLaw d.phase).map (frozenRawWord d e T) = (frozenLaw d T : Measure _) := by
  obtain ⟨f, hf, hpoly⟩ := unflatten_preserving d
  let bg := backgroundMeasure FullDepth (JointErgodicSpec.degrees d.phase)
  let G : Measure (Path (Torus (b + l))) := iid (JointModelSpec.jointNoiseLaw d.phase)
  let H : Measure (Path (JointErgodicSpec.Tag d.phase)) := iid (LatticeKernelSpec.torusKernelHaar d.phase.basis)
  let B : Measure (Path (JointMaskedSiteNoise d)) := iid (jointMaskedSiteNoiseLaw d)
  let Z := ResidueFourierSpec.haar FullDepth
  let L : Measure (Lower (JointErgodicSpec.degrees d.phase)) := Measure.pi fun _ => TopLawSpec.haar
  have hp : MeasurePreserving pairNoise (G.prod H) B :=
    ⟨measurable_pairNoise, iid_pairNoise _ _⟩
  let F : Raw d → FrozenInput d := fun x => (e x.1.1.1, f x.1.1.2, pairNoise (x.1.2, x.2))
  have hF : MeasurePreserving F (liftedRawLaw d.phase) (frozenInputLaw d) := by
    have h₁ := measurePreserving_prodAssoc bg G H
    have h₂ := measurePreserving_prodAssoc Z L (G.prod H)
    exact (he.prod (hf.prod hp)).comp (h₂.comp h₁)
  change (liftedRawLaw d.phase).map _ = (frozenInputLaw d).map (frozenSample d T)
  rw [← hF.map_eq, Measure.map_map (frozenSample_measurable d T) hF.measurable]
  congr 1
  funext x h
  simp only [frozenRawWord, emit, frozenSample, Function.comp_apply, F, siteObservation,
    frozenSignal, pairNoise, hpoly]
  rfl

set_option maxHeartbeats 600000 in
theorem frozenMaskedErgodic : frozenMaskedErgodicStatement := by
  intro s b l d hd
  obtain ⟨e, _, _, he, hei⟩ := ResidueFourier.profiniteModel
  filter_upwards [JointErgodic.frozenErgodicity d.phase hd.2.1.1 e he hei] with T hT
  let F := frozenRawWord d e T
  have hF : Measurable F := by
    let f : Raw d → Torus (b + l) × Raw d := fun x => (T, x)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    change Measurable ((fun y : Torus (b + l) × Raw d => frozenRawWord d e y.1 y.2) ∘ f)
    exact (measurable_frozenRawWord d (e := e) he.measurable).comp hf
  let R := IidErgodicProduct.Specs.shift (A := JointErgodicSpec.Tag d.phase) (rawShift d.phase T)
  have hc : Semiconj F R shift := by
    intro x
    funext h
    have hz : translate h (e (R x).1.1.1) = translate (h + 1) (e x.1.1.1) := by
      change translate h (e (x.1.1.1 + ResidueFourierSpec.allOnes FullDepth)) = _
      rw [map_add, ResidueFourierSpec.allOnes, hei]
      change (e x.1.1.1 + ((1 : ℤ) : ProfiniteInt)) + (h : ProfiniteInt) =
        e x.1.1.1 + ((h + 1 : ℤ) : ProfiniteInt)
      rw [Int.cast_add, add_assoc]
      exact congrArg (e x.1.1.1 + ·) (add_comm _ _)
    have hw := congrFun (frozenWord_shift d.phase e hei T x.1) h
    simp only [F, frozenRawWord, emit, hz, shift]
    rw [show JointErgodicSpec.frozenWord d.phase e T (R x).1 h =
      JointErgodicSpec.frozenWord d.phase e T x.1 (h + 1) from hw]
    rfl
  have hmp : MeasurePreserving F (liftedRawLaw d.phase) (frozenLaw d T : Measure (Path (Fin s → ℂ))) :=
    ⟨hF, frozenRaw_map d e he T⟩
  exact hmp.ergodic_of_ergodic_semiconj hT.2.2.1 ShiftLimits.measurable_shift hc

open private baseLaw applySignal rawBackground backgroundLaw_eq measurable_applySignal
  measurable_rawBackground observe measurable_observe jointInput from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private originalRearrangement anglesOf frozenEmbedding seedRearrangement extrasLaw
  measurableTops from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic
open private measurable_modelCoordinates measurable_sampleTop from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw

private abbrev Original (d : JointMaskedModelData s b l) :=
  JointModelSpec.JointModelSample d.phase × Path (JointErgodicSpec.Tag d.phase)

private abbrev originalLaw (d : JointMaskedModelData s b l) : Measure (Original d) :=
  (JointModelSpec.jointModelInputLaw d.phase : Measure _).prod
    (iid (LatticeKernelSpec.torusKernelHaar d.phase.basis) : Measure _)

private def originalSample (d : JointMaskedModelData s b l) (x : Original d) : Sample s b l :=
  observe d (applySignal d (rawBackground d (x.1.1, x.1.2.1)), pairNoise (x.1.2.2, x.2))

private theorem original_preserving (d : JointMaskedModelData s b l) :
    MeasurePreserving (originalSample d) (originalLaw d) (jointLaw d : Measure (Sample s b l)) := by
  let base := (baseLaw d : Measure (JointMaskedBackground d))
  let G : Measure (Path (Torus (b + l))) := iid (JointModelSpec.jointNoiseLaw d.phase)
  let H : Measure (Path (JointErgodicSpec.Tag d.phase)) :=
    iid (LatticeKernelSpec.torusKernelHaar d.phase.basis)
  have hp : MeasurePreserving pairNoise (G.prod H)
      (iid (jointMaskedSiteNoiseLaw d) : Measure _) :=
    ⟨measurable_pairNoise, iid_pairNoise _ _⟩
  let F := applySignal d ∘ rawBackground d
  have hF : MeasurePreserving F base (backgroundLaw d : Measure _) := by
    refine ⟨(measurable_applySignal d).comp (measurable_rawBackground d), ?_⟩
    rw [← Measure.map_map (measurable_applySignal d) (measurable_rawBackground d)]
    exact congrArg (fun m : ProcessLaw (BackgroundLetter b l) =>
      (m : Measure (Path (BackgroundLetter b l)))) (backgroundLaw_eq d).symm
  have h₁ := measurePreserving_prodAssoc residueHaar
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (JointModelSpec.jointLowerAngleLaw d.phase : Measure (JointModelSpec.JointLowerAngles d.phase))) G
  have h₂ := measurePreserving_prodAssoc base G H
  have hi : MeasurePreserving (observe d) (jointInput d : Measure _) (jointLaw d : Measure _) :=
    ⟨measurable_observe d, rfl⟩
  exact hi.comp ((hF.prod hp).comp (h₂.comp ((h₁.symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id H))))

private theorem original_top (d : JointMaskedModelData s b l) (x : Original d) :
    topVector d (originalSample d x) = inputTops d.phase x.1 := by
  have hp (i : Fin (b + l)) : polynomialPath d (originalSample d x) i =
      fun h => JointModelSpec.jointPhaseWord d.phase x.1.2.1.1 x.1.2.1.2 h i := by
    funext h
    let v := ResidueSpec.localFactor (d.phase.χ i) (d.phase.w i) (translate h x.1.1)
    change (v * _) / v = _
    simp
    rfl
  funext i
  change TopCoordinatesSpec.leadingDifference (VectorAmbiguitySpec.degrees d i)
    (polynomialPath d (originalSample d x) i) = _
  rw [hp i, degrees_eq]
  rfl

private theorem original_word (d : JointMaskedModelData s b l) (x : Original d) :
    observation (originalSample d x) =
      emit d (x.1.1, (JointModelSpec.jointProjectedSample d.phase x.1).2.2, x.2) := rfl

set_option maxHeartbeats 1400000 in
private theorem topWord_map (d : JointMaskedModelData s b l)
    (e : ResidueFourierSpec.Residues FullDepth ≃+ ProfiniteInt) (he : Measurable e)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) :
    (jointLaw d : Measure (Sample s b l)).map (fun x => (topVector d x, observation x)) =
      ((topLaw d.phase).prod (liftedRawLaw d.phase)).map
        (fun x => (x.1, frozenRawWord d e x.1 x.2)) := by
  let a := d.phase
  let H : Measure (Path (JointErgodicSpec.Tag a)) :=
    iid (LatticeKernelSpec.torusKernelHaar a.basis)
  let R := ProfiniteInt × Path (Torus (b + l))
  let base := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (extrasLaw a : Measure R)
  let A := (i : Fin (b + l)) → Fin (row a i).angleCount → ℝ
  let C := (i : Fin (b + l)) → Circle × (Fin (JointErgodicSpec.degrees a i) → Circle)
  let rearrange (x : JointModelSpec.JointModelSample a) : (ℝ × R) × A :=
    ((x.2.1.1, (x.1, x.2.2)), anglesOf a x.2.1.2)
  let ins (x : (ℝ × R) × A) : (ℝ × R) × C :=
    (x.1, fun i => (row a i).coordinates x.1.1 (x.2 i))
  let seed (x : (ℝ × R) × C) : (ℝ × R) × C :=
    (x.1, fun i => ((row a i).sampleTop x.1.1 (x.2 i).1, (x.2 i).2))
  let group (x : (ℝ × R) × C) : (ℝ × Torus (b + l)) × JointErgodicSpec.Raw a :=
    ((x.1.1, fun i => (x.2 i).1),
      ((ResidueFourierSpec.project FullDepth x.1.2.1, fun j => (x.2 j.1).2 j.2), x.1.2.2))
  let assign (x : (ℝ × Torus (b + l)) × JointErgodicSpec.Raw a) :
      Torus (b + l) × JointErgodicSpec.Raw a :=
    (JointErgodicSpec.sampleTops a x.1, x.2)
  let B := (Torus (b + l) × JointErgodicSpec.Raw a) × Path (JointErgodicSpec.Tag a)
  let finish (x : B) := (x.1.1, frozenRawWord d e x.1.1 (x.1.2, x.2))
  let encode (x : (ℝ × R) × C) : Torus (b + l) × JointErgodicSpec.Raw a :=
    (fun i => (x.2 i).1,
      ((ResidueFourierSpec.project FullDepth x.1.2.1, fun j => (x.2 j.1).2 j.2), x.1.2.2))
  let out := finish ∘ Prod.map encode (id : Path (JointErgodicSpec.Tag a) → _)
  have hmFinish : Measurable finish := by
    let f : B → Torus (b + l) × Raw d := fun x => (x.1.1, x.1.2, x.2)
    have hf : Measurable f :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have hg := (measurable_frozenRawWord d (e := e) he).comp hf
    exact (measurable_fst.fst : Measurable (fun x : B => x.1.1)).prodMk hg
  have hmOut : Measurable out := by
    have hcoord (i : Fin (b + l)) : Measurable (fun x : (ℝ × R) × C => x.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hz : Measurable (fun x : (ℝ × R) × C => ResidueFourierSpec.project FullDepth x.1.2.1) :=
      (continuous_project FullDepth).measurable.comp measurable_fst.snd.fst
    have hlower : Measurable (fun x : (ℝ × R) × C =>
        fun j : LowerIndex (JointErgodicSpec.degrees a) => (x.2 j.1).2 j.2) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.2).comp (hcoord j.1).snd
    have hencode : Measurable encode :=
      (Measurable.of_eval fun i => (hcoord i).fst).prodMk
        ((hz.prodMk hlower).prodMk measurable_fst.snd.snd)
    exact hmFinish.comp (hencode.prodMap measurable_id)
  have hmIns : Measurable ins := by
    let Ω := (ℝ × R) × A
    have hc (i : Fin (b + l)) :
        Measurable (fun x : Ω => (x.1.1, x.2 i)) :=
      measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hcoord (i : Fin (b + l)) :
        Measurable (fun x : Ω => (row a i).coordinates x.1.1 (x.2 i)) := by
      let f : Ω → ℝ × (Fin (row a i).angleCount → ℝ) := fun x => (x.1.1, x.2 i)
      let g : ℝ × (Fin (row a i).angleCount → ℝ) → Circle ×
          (Fin (row a i).degree → Circle) := fun x => (row a i).coordinates x.1 x.2
      have hg : Measurable g := measurable_modelCoordinates (row a i)
      change Measurable (g ∘ f)
      exact hg.comp (hc i)
    exact measurable_fst.prodMk (Measurable.of_eval hcoord)
  have hmSeed : Measurable seed := by
    let Ω := (ℝ × R) × C
    have hc (i : Fin (b + l)) : Measurable (fun x : Ω => x.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hseed (i : Fin (b + l)) : Measurable (fun x : Ω =>
        (row a i).sampleTop x.1.1 (x.2 i).1) := by
      let f : Ω → ℝ × Circle := fun x => (x.1.1, (x.2 i).1)
      let g : ℝ × Circle → Circle := fun x => (row a i).sampleTop x.1 x.2
      have hg : Measurable g := measurable_sampleTop (row a i)
      have hf : Measurable f := measurable_fst.fst.prodMk (hc i).fst
      change Measurable (g ∘ f)
      exact hg.comp hf
    exact measurable_fst.prodMk (Measurable.of_eval fun i => (hseed i).prodMk (hc i).snd)
  have hmAssign : Measurable assign := (measurableTops a).prodMap measurable_id
  let outFinal : Torus (b + l) × Raw d → Torus (b + l) × Path (Fin s → ℂ) :=
    fun x => (x.1, frozenRawWord d e x.1 x.2)
  have hmFinal : Measurable outFinal :=
    (measurable_fst : Measurable (fun x : Torus (b + l) × Raw d => x.1)).prodMk
      (measurable_frozenRawWord d (e := e) he)
  have heq : (base.prod (Measure.pi fun i => (row a i).angleMeasure)).map ins =
      (base.prod (Measure.pi fun i => TopLawSpec.haar.prod (row a i).lowerMeasure)).map seed :=
    jointPhaseModelCoefficientLaw (b + l) (row a) R (extrasLaw a)
  have hseed : out ∘ Prod.map seed id = finish ∘ Prod.map (assign ∘ group) id := rfl
  let fromSeed : Measure ((ℝ × R) × C) :=
    base.prod (Measure.pi fun i => TopLawSpec.haar.prod (row a i).lowerMeasure)
  have htopProb : IsProbabilityMeasure (JointErgodicSpec.topSeeds a) := by
    unfold JointErgodicSpec.topSeeds
    infer_instance
  have hgroup : MeasurePreserving group fromSeed ((JointErgodicSpec.topSeeds a).prod (rawLaw a)) :=
    seedRearrangement a
  have hfromSeed : IsProbabilityMeasure fromSeed := by
    have hp : IsProbabilityMeasure (fromSeed.map group) := by
      rw [hgroup.map_eq]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map hgroup.measurable.aemeasurable
  have hg := hgroup.prod (MeasurePreserving.id H)
  have hr : MeasurePreserving (Prod.map rearrange id) (originalLaw d)
      ((base.prod (Measure.pi fun i => (row a i).angleMeasure)).prod H) :=
    (originalRearrangement a).prod (MeasurePreserving.id H)
  have h0 := original_preserving d
  rw [← h0.map_eq, Measure.map_map ((measurable_top d).prodMk measurable_word) h0.measurable]
  have hfun : (fun x : Sample s b l => (topVector d x, observation x)) ∘ originalSample d =
      out ∘ Prod.map ins id ∘ Prod.map rearrange id := by
    funext x
    rw [Function.comp_apply, original_top, original_word]
    have hemb := frozenEmbedding a e hei x.1
    have ht := congrArg Prod.fst hemb
    have hw := congrArg Prod.snd hemb
    apply Prod.ext
    · exact ht
    · refine (congrArg (fun w => emit d (x.1.1, w, x.2)) hw).trans ?_
      dsimp [out, encode, ins, finish, frozenRawWord, rearrange]
      rw [hei]
  rw [hfun]
  change (originalLaw d).map ((out ∘ Prod.map ins id) ∘ Prod.map rearrange id) = _
  rw [← Measure.map_map (hmOut.comp (hmIns.prodMap measurable_id)) hr.measurable,
    hr.map_eq, ← Measure.map_map hmOut (hmIns.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hmIns measurable_id, Measure.map_id]
  change (((base.prod (Measure.pi fun i => (row a i).angleMeasure)).map ins).prod H).map out = _
  have hseed_map := Measure.map_prod_map fromSeed H hmSeed (measurable_id (α := Path (JointErgodicSpec.Tag a)))
  rw [Measure.map_id] at hseed_map
  rw [heq]
  change ((fromSeed.map seed).prod H).map out = _
  rw [hseed_map, Measure.map_map hmOut (hmSeed.prodMap measurable_id), hseed]
  rw [show Prod.map (assign ∘ group) (id : Path (JointErgodicSpec.Tag a) → _) =
      Prod.map assign id ∘ Prod.map group id from rfl]
  change (fromSeed.prod H).map ((finish ∘ Prod.map assign id) ∘ Prod.map group id) = _
  rw [← Measure.map_map (hmFinish.comp (hmAssign.prodMap measurable_id)) hg.measurable, hg.map_eq]
  have hassign : ((JointErgodicSpec.topSeeds a).prod (rawLaw a)).map assign =
      (topLaw a).prod (rawLaw a) := by
    have hm := Measure.map_prod_map (JointErgodicSpec.topSeeds a) (rawLaw a) (measurableTops a)
      (measurable_id (α := JointErgodicSpec.Raw a))
    rw [Measure.map_id] at hm
    exact hm.symm
  have hp := Measure.map_prod_map ((JointErgodicSpec.topSeeds a).prod (rawLaw a)) H hmAssign
    (measurable_id (α := Path (JointErgodicSpec.Tag a)))
  rw [Measure.map_id, hassign] at hp
  have hfinal := measurePreserving_prodAssoc (topLaw a) (rawLaw a) H
  rw [← Measure.map_map hmFinish (hmAssign.prodMap measurable_id), ← hp]
  rw [show finish = outFinal ∘ MeasurableEquiv.prodAssoc from rfl,
    ← Measure.map_map hmFinal hfinal.measurable, hfinal.map_eq]
  rfl

private theorem independentKernel {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : Measure B) [IsProbabilityMeasure ν]
    (F : A × B → C) (hF : Measurable F) :
    ∃ K : Kernel A C, IsMarkovKernel K ∧
      (∀ a, K a = ν.map (fun b => F (a, b))) ∧
      ∀ (μ : Measure A) [IsFiniteMeasure μ],
        μ ⊗ₘ K = (μ.prod ν).map (fun x => (x.1, F x)) := by
  have hsection (a : A) : Measurable (fun b : B => F (a, b)) :=
    hF.comp measurable_prodMk_left
  let K : Kernel A C := ⟨fun a => ν.map (fun b => F (a, b)), by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp_rw [Measure.map_apply (hsection _) hS]
    exact measurable_measure_prodMk_left (hF hS)⟩
  have hK : IsMarkovKernel K := ⟨fun a =>
    (Measure.isProbabilityMeasure_map_iff (hsection a).aemeasurable).2 inferInstance⟩
  refine ⟨K, hK, fun _ => rfl, ?_⟩
  intro μ _
  ext S hS
  rw [Measure.compProd_apply hS, Measure.map_apply (measurable_fst.prodMk hF) hS,
    Measure.prod_apply ((measurable_fst.prodMk hF) hS)]
  apply lintegral_congr
  intro a
  change ν.map (fun b => F (a, b)) (Prod.mk a ⁻¹' S) = _
  rw [Measure.map_apply (hsection a) (measurable_prodMk_left hS)]
  rfl

private instance rawMaskedProbability (d : JointMaskedModelData s b l) :
    IsProbabilityMeasure (liftedRawLaw d.phase) := by
  unfold liftedRawLaw rawLaw IidErgodicProduct.Specs.law backgroundMeasure
  infer_instance

theorem frozenDisintegration : frozenDisintegrationStatement := by
  intro s b l d
  obtain ⟨e, _, _, he, hei⟩ := ResidueFourier.profiniteModel
  let μ : Measure (Sample s b l) := jointLaw d
  let ν := topLaw d.phase
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurableTops d.phase).aemeasurable).2 (by
      unfold JointErgodicSpec.topSeeds
      infer_instance)
  obtain ⟨K, hK, hKev, hprod⟩ := independentKernel (liftedRawLaw d.phase)
    (fun x => frozenRawWord d e x.1 x.2) (measurable_frozenRawWord d he.measurable)
  have hm := (measurable_top d).prodMk (@measurable_word s b l)
  have hj := topWord_map d e he.measurable hei
  have hμ : μ.map (topVector d) = ν := by
    have h := congrArg (Measure.map (Prod.fst : Torus (b + l) × Path (Fin s → ℂ) → _)) hj
    rw [Measure.map_map measurable_fst hm,
      Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_frozenRawWord d he.measurable))] at h
    change μ.map (topVector d) = (ν.prod (liftedRawLaw d.phase)).map Prod.fst at h
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  refine ⟨K, hK, fun T => (hKev T).trans (frozenRaw_map d e he T), hμ, ?_⟩
  unfold Disintegrates
  rw [hμ, hprod ν]
  exact hj.symm

private theorem quotientMeasurable_eq (d : JointMaskedModelData s b l) :
    QuotientGroup.measurableSpace (ambiguityGroup d) =
      (instMeasurableSpaceTopQuotient d) := by
  let : IsClosed (ambiguityGroup d : Set (Torus (b + l))) :=
    Subgroup.isClosed_topologicalClosure _
  change MeasurableSpace.map (QuotientGroup.mk : Torus (b + l) → TopQuotient d)
    (inferInstance : MeasurableSpace (Torus (b + l))) = borel _
  exact QuotientGroup.continuous_mk.map_eq_borel QuotientGroup.mk_surjective
private theorem quotient_dichotomy {n : ℕ}
    (d : JointMaskedModelData s b l) [Finite (ambiguityGroup d)]
    (μ : Measure (Path (Fin n → ℂ))) [IsProbabilityMeasure μ]
    (hS : MeasurePreserving shift μ μ)
    (g : Path (Fin n → ℂ) → TopQuotient d) (hg : Measurable g)
    (hgen : ErgodicComponents.Specs.GeneratesInvariant μ shift g)
    (hlaw : μ.map g = (topLaw d.phase).map QuotientGroup.mk) :
    (Ergodic shift μ ↔ l = 0 ∧ ∀ i, d.phase.t i = 0) ∧
    (¬ (l = 0 ∧ ∀ i, d.phase.t i = 0) →
      (∀ q, μ.map g {q} = 0) ∧
      ∀ {V : Type} [MeasurableSpace V] (v : Path (Fin n → ℂ) → V)
        (κ : Kernel V (Path (Fin n → ℂ))) [IsMarkovKernel κ],
        AEMeasurable v μ → Disintegrates μ v id κ →
        ¬ ErgodicComponents.Specs.hasAtomValue shift
          (ErgodicComponents.Specs.componentDistributionValue μ v κ)) := by
  let : StandardBorelSpace (Path (Fin n → ℂ)) :=
    StandardBorelSpace.pi_countable (ι := ℤ) (α := fun _ => Fin n → ℂ)
  let := FiniteInvariant.quotientStandardBorel (ambiguityGroup d)
  rw [← quotientMeasurable_eq d] at hg hgen hlaw ⊢
  let : MeasurableSpace (TopQuotient d) := QuotientGroup.measurableSpace (ambiguityGroup d)
  have hd := JointErgodic.topDichotomy d.phase
  have h := FiniteInvariant.finiteLabelDichotomy (ambiguityGroup d) hS hg hgen hlaw
  have hdiff (hn : ¬ (l = 0 ∧ ∀ i, d.phase.t i = 0)) := h.1 (hd.2 hn).measure_singleton
  refine ⟨⟨?_, fun hp => h.2 (hd.1 hp)⟩, fun hn => ?_⟩
  · intro he
    by_contra hn
    obtain ⟨q, hq⟩ := (FiniteInvariant.ergodicIffConstant μ shift hS g hg hgen).1 he
    have hm := (ae_iff_prob_eq_one (hg (measurableSet_singleton q)).mem).1 hq
    change μ (g ⁻¹' {q}) = 1 at hm
    rw [← Measure.map_apply hg (measurableSet_singleton q), (hdiff hn).1 q] at hm
    exact zero_ne_one hm
  · exact ⟨(hdiff hn).1, fun v κ => (hdiff hn).2 v κ⟩

theorem invariant : invariantStatement := by
  intro s b l d hd
  let P : Measure (Sample s b l) := jointLaw d
  let μ : Measure (Path (Fin s → ℂ)) := jointMaskedLaw d
  let X := @observation s b l
  have hx : Measurable X := measurable_word
  have hmap : P.map X = μ := observation_map d
  let : StandardBorelSpace (BackgroundLetter b l × (Fin s → ℂ)) :=
    @StandardBorelSpace.prod _ _ _ _ (inferInstanceAs (StandardBorelSpace (BackgroundLetter b l))) inferInstance
  let : StandardBorelSpace (Sample s b l) :=
    StandardBorelSpace.pi_countable (ι := ℤ) (α := fun _ => BackgroundLetter b l × (Fin s → ℂ))
  let : StandardBorelSpace (Path (Fin s → ℂ)) :=
    StandardBorelSpace.pi_countable (ι := ℤ) (α := fun _ => Fin s → ℂ)
  have hR : MeasurePreserving shift P P :=
    (ShiftLimits.stationary_iff_measurePreserving _).1 (joint_stationary d)
  have hS : MeasurePreserving shift (P.map X) (P.map X) :=
    (hx.measurePreserving P).of_semiconj hR (fun _ => rfl) ShiftLimits.measurable_shift
  obtain ⟨hE, g, hg, hag⟩ := VectorObservable.observableQuotient d hd
  have hfinite : (ambiguityGroup d : Set (Torus (b + l))).Finite :=
    hE.symm ▸ VectorFinite.finiteAmbiguity d hd
  let : Finite (ambiguityGroup d) := hfinite.to_subtype
  obtain ⟨K, hK, hKev, htoplaw, hdis⟩ := frozenDisintegration d
  have herg : ∀ᵐ t ∂P.map (topVector d), Ergodic shift (K t) := by
    rw [htoplaw]
    filter_upwards [frozenMaskedErgodic d hd] with t ht
    rwa [hKev]
  have hcoset (t : Torus (b + l)) (q : ambiguityGroup d) : K (t * (q : Torus (b + l))) = K t := by
    have hq : (t * (q : Torus (b + l))) / t ∈ VectorAmbiguitySpec.ambiguity d := by
      rw [← hE]
      simp [mul_comm t]
    rw [hKev, hKev, VectorEquivalence.frozenLawEq d t _ hq]
  obtain ⟨κ, η, hκ, hη, hk, hηlaw, hprod⟩ :=
    StationaryCoupling.commonLawCoupling P P X X hx.aemeasurable hx.aemeasurable rfl
  obtain ⟨_, hfst, hsnd, heq, _⟩ := hprod
  have hsame : κ =ᵐ[P.map X] η := Kernel.ae_eq_of_compProd_eq (hk.trans hηlaw.symm)
  have hπeq : StationaryCoupling.Specs.relativeProduct (P.map X) κ κ =
      StationaryCoupling.Specs.relativeProduct (P.map X) κ η := by
    apply Measure.comp_congr
    filter_upwards [hsame] with x hx
    simp only [Kernel.prod_apply, hx]
  change quotientTop d =ᵐ[P] g ∘ X at hag
  have hagree : ∀ᵐ p ∂StationaryCoupling.Specs.relativeProduct (P.map X) κ κ,
      quotientTop d p.1 = quotientTop d p.2 := by
    rw [hπeq]
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hag),
      ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hag), heq] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg g h₃).trans h₂.symm)
  have ht : topVector d ∘ shift =ᵐ[P] topVector d := by
    filter_upwards [sample_geometry d] with x hx
    exact top_shift d x hx.2
  obtain ⟨v, hv, hvtop, hvgen, hvlaw⟩ := FiniteInvariant.invariantDescription
    (ambiguityGroup d) P shift shift X (topVector d) K κ hR hS
    hx.aemeasurable (measurable_top d).aemeasurable EventuallyEq.rfl ht
    hdis hk herg hcoset hagree
  rw [hmap] at hS hvgen hvlaw
  rw [htoplaw] at hvlaw
  rw [quotientMeasurable_eq d] at hv hvgen hvlaw
  obtain ⟨hi, hn⟩ := quotient_dichotomy d μ hS v hv hvgen hvlaw
  exact ⟨hfinite, v, hv, hvtop, hvgen, hvlaw, hi, hn⟩

theorem restoredInvariant : restoredInvariantStatement := by
  intro s k b l X e d hd hX
  let μ : Measure (Path (Fin k → ℂ)) := jointMaskedLaw d
  let R := MaskedNecessitySpec.restoreMaskedWord e
  let F : Path (Fin s → ℂ) → Path (Fin k → ℂ) := fun x h i => x h (e i).val
  have hr : Measurable R := by
    classical
    apply Measurable.of_eval
    intro h
    apply Measurable.of_eval
    intro j
    by_cases hj : processMarginal j X ≠ BadPrimesSpec.zeroLaw
    · have hm : Measurable (fun w : Path (Fin k → ℂ) => w h (e.symm ⟨j, hj⟩)) :=
        (measurable_pi_apply (e.symm ⟨j, hj⟩)).comp (measurable_pi_apply h)
      convert hm using 1
      funext w
      simp [R, MaskedNecessitySpec.restoreMaskedWord, hj]
    · simp [R, MaskedNecessitySpec.restoreMaskedWord, hj]
  have hf : Measurable F := Measurable.of_eval fun h =>
    Measurable.of_eval fun i => (measurable_pi_apply (e i).val).comp (measurable_pi_apply h)
  have hfr : ∀ x, F (R x) = x := by
    intro x
    funext h i
    simp [F, R, MaskedNecessitySpec.restoreMaskedWord]
  have hmap : μ.map R = (X : Measure (Path (Fin s → ℂ))) :=
    congrArg (fun p : ProcessLaw (Fin s → ℂ) => (p : Measure (Path (Fin s → ℂ)))) hX
  have hstationary : MeasurePreserving shift μ μ := by
    dsimp [μ]
    rw [← observation_map d]
    exact (measurable_word.measurePreserving _).of_semiconj
      ((ShiftLimits.stationary_iff_measurePreserving _).1 (joint_stationary d))
      (fun _ => rfl) ShiftLimits.measurable_shift
  have hsX : MeasurePreserving shift (X : Measure (Path (Fin s → ℂ))) X :=
    (MeasurePreserving.mk hr hmap).of_semiconj hstationary (fun _ => rfl) ShiftLimits.measurable_shift
  obtain ⟨hfin, g, hg, _, hgen, hgLaw, _, _⟩ := invariant d hd
  let : Finite (ambiguityGroup d) := hfin.to_subtype
  have hstd := FiniteInvariant.quotientStandardBorel (ambiguityGroup d)
  rw [quotientMeasurable_eq d] at hstd
  let : StandardBorelSpace (TopQuotient d) := hstd
  have hgS := FiniteInvariant.generatorInvariant hstationary hgen
  have hgFS : (g ∘ F) ∘ shift =ᵐ[(X : Measure (Path (Fin s → ℂ)))] g ∘ F := by
    rw [← hmap]
    apply (ae_map_iff hr.aemeasurable
      (measurableSet_eq_fun ((hg.comp hf).comp ShiftLimits.measurable_shift) (hg.comp hf))).2
    filter_upwards [hgS] with x hx
    change g (F (R (shift x))) = g (F (R x))
    simpa only [hfr, Function.comp_apply] using hx
  have hgenF : ErgodicComponents.Specs.GeneratesInvariant (X : Measure _) shift (g ∘ F) := by
    refine ⟨?_, ?_⟩
    · apply Measurable.eventuallyMeasurable
      intro S hS
      exact ⟨(hg.comp hf) hS, hgFS.preimage S⟩
    · intro A hA
      have hpre : MeasurableSet[MeanProjection.Specs.invariantFieldValue μ shift] (R ⁻¹' A) := by
        refine ⟨hr hA.1, ?_⟩
        have ha : (shift ⁻¹' A) =ᵐ[μ.map R] A := hmap.symm ▸ hA.2
        exact ae_of_ae_map hr.aemeasurable ha
      obtain ⟨B, hB, heq⟩ := hgen.2 _ hpre
      refine ⟨B, hB, ?_⟩
      rw [← hmap]
      apply (ae_map_iff hr.aemeasurable (measurableSet_eq_fun hA.1.mem ((hg.comp hf) hB).mem)).2
      filter_upwards [heq] with x hx
      simpa only [Set.mem_preimage, Function.comp_apply, hfr] using hx
  have hlabel : (X : Measure _).map (g ∘ F) = (topLaw d.phase).map QuotientGroup.mk := by
    rw [← hmap, Measure.map_map (hg.comp hf) hr]
    simpa only [Function.comp_def, hfr] using hgLaw
  obtain ⟨hi, hn⟩ := quotient_dichotomy d X hsX (g ∘ F) (hg.comp hf) hgenF hlabel
  exact ⟨g ∘ F, hg.comp hf, hgenF, hlabel, hi, hn⟩

theorem classificationAndPrediction : classificationAndPredictionStatement :=
  ⟨ComplexShiftLimits.maskedClassification, ComplexShiftLimits.realizeRestoredJointMaskedAlong,
    ComplexShiftLimits.zeroMaskedClassification, MaskedKernel.liveFourier,
    MaskedKernel.determinedByLiveFourier, MaskedKernel.recoveryHypotheses, MaskedKernel.recovery,
    MaskedKernel.conditionalPath, MaskedKernel.entropy, VectorObservable.observableQuotient⟩

theorem jointComplex : jointComplexStatement :=
  ⟨classificationAndPrediction, invariant, restoredInvariant⟩

end
end ComplexShiftLimits.JointComplex
