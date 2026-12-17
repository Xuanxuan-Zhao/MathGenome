import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadJoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterDecision
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeightedExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeakCompact
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxHeartbeats 500000

namespace ComplexShiftLimits

open ShiftSpec (Phase Positive MarkedLaw Path ProcessLaw)
open ResidueSpec (ProfiniteInt)
open LatticeSpec (ExponentVector)
open ReadJointSpec
open Companion.ArrayDataSpec Companion.AnalyticDataSpec
open ShiftLimits.ProcessSpec (shiftedRow Stationary iid secondProcessMarginal)

noncomputable section

abbrev tupleRow := @ReadJointSpec.tupleRow
abbrev ReadsJoint := @ReadJointSpec.ReadsJoint

private theorem phaseCharacter_eval {s : ℕ} (f : Fin s → Phase)
    (v : ExponentVector s) (n : ℕ) :
    ProjectedWordSpec.phaseCharacter f v n = NoiseSpec.torusCharacter v (fun i => f i n) := by
  let E : Phase →* Circle :=
    { toFun := fun g => g n, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change E (∏ i, f i ^ v i) = _
  simp [NoiseSpec.torusCharacter, map_prod, E, ShiftLimits.Phase.zpow_eval]

private theorem characterPhase_eq {s : ℕ} (f : Fin s → Phase) (v : ExponentVector s) :
    WeightedExclusionSpec.characterPhase f v = ProjectedWordSpec.phaseCharacter f v := by
  apply ShiftLimits.Phase.ext
  intro n
  exact (phaseCharacter_eval f v n).symm

private theorem tupleRow_apply {s : ℕ} (f : Fin s → Phase) (n : ℤ) :
    tupleRow f n = fun i => (f i).circleExtend n := by
  funext i
  change ShiftSpec.extend (fun k : Positive => f i k.val) n = _
  rw [phaseExtension]

private def residueWeight (d : Positive) (r : ZMod d.val) : PeriodicWeight d :=
  fun n => if (n.val : ZMod d.val) = r then ⟨1, by change ‖(1 : ℂ)‖ ≤ 1; simp⟩
    else ⟨0, by change ‖(0 : ℂ)‖ ≤ 1; simp⟩

private theorem weightAt_residueWeight (d : Positive) (r : ZMod d.val) (n : ℕ) :
    weightAt (residueWeight d r) (n : ℤ) = if (n : ZMod d.val) = r then 1 else 0 := by
  let : NeZero d.val := ⟨d.ne_zero⟩
  have hp (a : ZMod d.val) :
      (OrdinaryV89.AffineRecords.positiveRepresentative d a : ZMod d.val) = a := by
    unfold OrdinaryV89.AffineRecords.positiveRepresentative
    split
    · rename_i h
      rw [← ZMod.natCast_zmod_val a, h]
      simp
    · exact ZMod.natCast_zmod_val a
  simp only [weightAt, residueWeight, hp, Int.cast_natCast]
  split <;> rfl

theorem offLatticeWeighted : offLatticeWeightedStatement := by
  classical
  intro s f N Λ hN hdec F v hv d r W hW
  let e := F.equivFin.symm
  let h : Fin F.card → ℤ := fun j => (e j).val
  have hh : Function.Injective h := Subtype.val_injective.comp e.injective
  have hprod (n : ℕ) : LatticeLiftSpec.wordCharacter F v (shiftedRow (tupleRow f) n) =
      ∏ j : Fin F.card, (NoiseSpec.torusCharacter (v (h j))
        (fun i => (f i).circleExtend ((n : ℤ) + h j)) : ℂ) := by
    unfold LatticeLiftSpec.wordCharacter
    rw [← Finset.prod_coe_sort]
    refine Fintype.prod_equiv e.symm _ _ ?_
    intro j
    simp [h, e, shiftedRow, tupleRow_apply]
  simp_rw [hprod, ← weightAt_residueWeight]
  by_contra hlim
  rw [Metric.tendsto_nhds] at hlim
  push Not at hlim
  obtain ⟨δ, hδ, hfreq⟩ := hlim
  have hfreq' : ∃ᶠ j in atTop, δ ≤ dist
      ((∑ n ∈ Finset.Icc 1 (N j : ℕ),
        W ((n : ℝ) / (N j : ℕ)) * (weightAt (residueWeight d r) (n : ℤ) *
          ∏ k : Fin F.card, (NoiseSpec.torusCharacter (v (h k))
            (fun i => (f i).circleExtend ((n : ℤ) + h k)) : ℂ))) / ((N j : ℕ) : ℂ)) 0 := by
    exact hfreq
  have hN' : Tendsto N atTop atTop := tendsto_atTop.mpr fun p =>
    (tendsto_atTop.mp hN p.val).mono fun j hj => hj
  obtain ⟨κ, χ, t, C, hκ, hC, hb⟩ :=
    weightedCharacterApproximation N f h (v ∘ h) (residueWeight d r) W hN' hh hW
      ⟨δ, hδ, by simpa only [dist_zero_right, Function.comp_apply] using hfreq'⟩
  obtain ⟨j, hj, hbad⟩ := hv
  let k := e.symm ⟨j, hj⟩
  have hk : h k = j := congrArg Subtype.val (e.apply_symm_apply _)
  apply hbad
  apply hdec (v j) κ hκ
  refine ⟨χ k, fun m => t m k, hN.comp hκ.tendsto_atTop, max C (F.card + 3), ?_⟩
  have hreal := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hN.comp hκ.tendsto_atTop)
  filter_upwards [tendsto_atTop.mp hreal (max C 1)] with m hm
  have hmC : C ≤ ((N (κ m) : ℕ) : ℝ) := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ ((N (κ m) : ℕ) : ℝ) := (le_max_right _ _).trans hm
  obtain ⟨ht, hd⟩ := hb m k
  dsimp only [Function.comp_apply] at *
  rw [hk, characterPhase_eq] at hd
  refine ⟨hd.trans (le_max_left _ _), ht.trans ?_⟩
  let x := ((N (κ m) : ℕ) : ℝ)
  calc
    C * x ^ max 2 F.card ≤ x ^ (max 2 F.card + 1) := by
      rw [pow_succ, mul_comm (x ^ max 2 F.card) x]
      exact mul_le_mul_of_nonneg_right hmC (by positivity)
    _ ≤ x ^ max C (F.card + 3) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hm1
      apply le_trans _ (le_max_right _ _)
      exact_mod_cast (show max 2 F.card + 1 ≤ F.card + 3 by omega)

open JointModelSpec (JointModelData)
open ScaleBasisSpec (Frequency)
open ProjectedWordSpec (Extracted)
open EntropySpec (processEntropy)

open private ArchInput archInputLaw archSample measurable_archSample backgroundPath continuous_backgroundPath
  background_entropy taylor_from_extraction position_ae from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
open private map_comp stationary_map continuous_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

private def signal {s b l : ℕ} (a : JointModelData s b l) : ProcessLaw (Torus (b + l)) :=
  (archInputLaw a).map (fun x => JointModelSpec.jointSignalWord a x.1 x.2.1 x.2.2)

private def signalLetter {s b l : ℕ} (a : JointModelData s b l)
    (x : (Fin b ⊕ Fin l → Circle) × BackgroundJoiningSpec.Marks) : Torus (b + l) :=
  fun i => ResidueSpec.localFactor (a.χ i) (a.w i) x.2.1 *
    Fin.append (fun k => x.1 (.inl k)) (fun k => x.1 (.inr k)) i

private theorem measurable_signalLetter {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (signalLetter a) := by
  apply Measurable.of_eval
  intro i
  refine Measurable.mul (((measurableLocalCharacter _).mul
    (Circle.exp.continuous.measurable.comp (measurableCentredSeries _))).comp measurable_snd.fst) ?_
  induction i using Fin.addCases with
  | left k =>
      simp only [Fin.append_left]
      exact (measurable_pi_apply (Sum.inl k : Fin b ⊕ Fin l)).comp measurable_fst
  | right k =>
      simp only [Fin.append_right]
      exact (measurable_pi_apply (Sum.inr k : Fin b ⊕ Fin l)).comp measurable_fst

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

/-- The local residue factors and the archimedean phases are letterwise
functions of the stationary zero-entropy background. -/
private theorem signal_properties {s b l D : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (a : JointModelData s b l) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (he : Extracted D f a N τ) :
    Stationary (signal a) ∧ processEntropy (signal a) = 0 := by
  let μ := (archInputLaw a).map (archSample a)
  let ρ := μ.map backgroundPath
  let L := fun x : Path ((Fin b ⊕ Fin l → Circle) × BackgroundJoiningSpec.Marks) =>
    signalLetter a ∘ x
  have hL : Measurable L := Measurable.of_eval fun h =>
    (measurable_signalLetter a).comp (measurable_pi_apply h)
  have hb : Measurable (backgroundPath (F := Fin b ⊕ Fin l → Circle)) :=
    continuous_backgroundPath.measurable
  have hp := taylor_from_extraction f a N τ hN he
  have hz : processEntropy ρ = 0 := background_entropy a N _ hp
  have hm := BackgroundJoining.markedStationary _ N μ hp
  have hs : Stationary ρ := by
    have hshift : Measurable (ShiftLimits.ProcessSpec.shift :
        Path ((Fin b ⊕ Fin l → Circle) × BackgroundJoiningSpec.Marks) → _) :=
      Measurable.of_eval fun h => measurable_pi_apply (h + 1)
    have hms : Measurable (BackgroundJoiningSpec.markedShift (A := Fin b ⊕ Fin l → Circle)) :=
      (continuous_translate 1).measurable.comp measurable_fst |>.prodMk
        (measurable_snd.fst.prodMk (Measurable.of_eval fun h =>
          (measurable_pi_apply (h + 1)).comp measurable_snd.snd))
    have heq : ShiftLimits.ProcessSpec.shift ∘ backgroundPath (F := Fin b ⊕ Fin l → Circle) =
        backgroundPath ∘ BackgroundJoiningSpec.markedShift := by
      funext x h
      change (_, ResidueSpec.translate (h + 1) x.1, _) =
        (_, ResidueSpec.translate h (ResidueSpec.translate 1 x.1), _)
      simp [BackgroundJoiningSpec.markedShift, ShiftLimits.ProcessSpec.shift, ResidueSpec.translate,
        ResidueSpec.diagonal, add_left_comm, add_comm]
    change ρ.map ShiftLimits.ProcessSpec.shift = ρ
    dsimp only [ρ]
    rw [map_comp _ hb hshift, heq, ← map_comp _ hms hb, hm]
  have hsig : ρ.map L = signal a := by
    unfold signal
    change ((μ.map backgroundPath).map L) = _
    rw [map_comp _ hb hL, map_comp _ (measurable_archSample a) (hL.comp hb)]
    congr 1
  rw [← hsig]
  exact ⟨stationary_map ρ hs L hL (fun _ => rfl),
    le_antisymm ((processEntropyFactorLe ρ hs L hL (Eventually.of_forall fun _ => rfl)).trans_eq hz) bot_le⟩

private theorem observation_eq {s b l : ℕ} (a : JointModelData s b l) :
    (JointModelSpec.jointProjectedMarkedLaw a).map (fun x => x.2.2) =
      secondProcessMarginal (VectorSupportSpec.signalObservationLaw (signal a)
        (JointModelSpec.jointNoiseLaw a)) := by
  let g := fun x : ProfiniteInt × ℝ × JointModelSpec.JointLowerAngles a => JointModelSpec.jointSignalWord a x.1 x.2.1 x.2.2
  have hg : Measurable g := by
    have hin : Measurable (fun x : ProfiniteInt × ℝ × JointModelSpec.JointLowerAngles a =>
        (x.1, x.2, (1 : Path (Torus (b + l))))) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hh := (measurable_snd.snd.comp (measurableJointProjectedSample a)).comp hin
    change Measurable (fun x : ProfiniteInt × ℝ × JointModelSpec.JointLowerAngles a =>
      g x * 1) at hh
    simpa only [mul_one] using hh
  let I := iid (JointModelSpec.jointNoiseLaw a)
  let M := (archInputLaw a).prod I
  let mul : Path (Torus (b + l)) × Path (Torus (b + l)) → Path (Torus (b + l)) :=
    fun x => x.1 * x.2
  have hmul : Measurable mul := measurable_fst.mul measurable_snd
  let assoc : (ArchInput a × Path (Torus (b + l))) → JointModelSpec.JointModelSample a :=
    MeasurableEquiv.prodAssoc
  have hassoc : Measurable assoc := MeasurableEquiv.prodAssoc.measurable
  have hM : M.map assoc = JointModelSpec.jointModelInputLaw a := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, M, archInputLaw, ProbabilityMeasure.toMeasure_prod]
    exact (measurePreserving_prodAssoc ResidueSpec.residueHaar
      ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (JointModelSpec.jointLowerAngleLaw a).toMeasure) I.toMeasure).map_eq
  unfold JointModelSpec.jointProjectedMarkedLaw secondProcessMarginal
  rw [← hM, map_comp _ hassoc (measurableJointProjectedSample a),
    map_comp _ ((measurableJointProjectedSample a).comp hassoc) measurable_snd.snd]
  let O (p : Path (Torus (b + l)) × Path (Torus (b + l))) :=
    fun h => (p.1 h, mul p h)
  let S (p : Path (Torus (b + l) × Torus (b + l))) := fun h => (p h).2
  have hO : Measurable O := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).prodMk ((measurable_pi_apply h).comp hmul)
  have hS : Measurable S := Measurable.of_eval fun h =>
    measurable_snd.comp (measurable_pi_apply h)
  change M.map _ = (((signal a).prod I).map O).map S
  rw [map_comp _ hO hS]
  change M.map (mul ∘ Prod.map g id) = ((signal a).prod I).map mul
  rw [← map_comp _ (hg.prodMap measurable_id) hmul, ← ProbabilityMeasure.map_prod_map _ _ hg measurable_id]
  have hid : I.map id = I := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [ProbabilityMeasure.toMeasure_map]
  rw [hid]
  rfl


/-- Lifting preserves every projected moment through its basis exponents. -/
private theorem surviving_lift {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (W : ProcessLaw (Torus m)) :
    LatticeSpec.survivingExponents (LatticeKernelSpec.torusLiftLaw b W) =
      LatticeSpec.latticeRowMap b '' LatticeSpec.survivingExponents W := by
  ext w
  constructor
  · rintro ⟨F, v, j, hj, hne, rfl⟩
    have hv : ∀ h ∈ F, v h ∈ Λ := by
      intro h hh
      by_contra hv
      exact hne (torusLiftOffLatticeMoment b W F v ⟨h, hh, hv⟩)
    obtain ⟨u, hu⟩ := torusLiftMomentCoordinates b F v hv
    refine ⟨u j, ⟨F, u, j, hj, ?_, rfl⟩, hu j hj⟩
    have hm : LatticeSpec.mixedTorusMoment (LatticeKernelSpec.torusLiftLaw b W) F
        (fun i => LatticeSpec.latticeRowMap b (u i)) =
        LatticeSpec.mixedTorusMoment (LatticeKernelSpec.torusLiftLaw b W) F v := by
      unfold LatticeSpec.mixedTorusMoment
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        Finset.prod_congr rfl fun i hi =>
          congrArg (fun r : ExponentVector s => (NoiseSpec.torusCharacter r (x i) : ℂ)) (hu i hi)
    rwa [← torusLiftOnLatticeMoment b W F u, hm]
  · rintro ⟨u, ⟨F, v, j, hj, hne, rfl⟩, rfl⟩
    exact ⟨F, fun h => LatticeSpec.latticeRowMap b (v h), j, hj,
      by rwa [torusLiftOnLatticeMoment b W], rfl⟩

private theorem jointModel_intrinsic {s b l D : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (a : JointModelData s b l) (τ : Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (he : Extracted D f a N τ) :
    LatticeSpec.characterLattice (JointModelSpec.jointModelLaw a) =
      Submodule.span ℤ (LatticeSpec.latticeRowMap a.basis ''
        {u | NoiseSpec.torusFourierMoment (JointModelSpec.jointNoiseLaw a) u ≠ 0}) := by
  obtain ⟨hs, hz⟩ := signal_properties f N a τ hN he
  have h := (VectorSupport.survivingExponents_eq_fourierSupport (signal a) (JointModelSpec.jointNoiseLaw a) hs hz).1
  unfold JointModelSpec.jointModelLaw JointModelSpec.jointModelMarkedLaw
  rw [liftJointMarkedObserved]
  unfold LatticeSpec.characterLattice
  rw [surviving_lift, observation_eq, h]

open private continuous_wordCharacter liftKernel_eq_map
  measurable_sampleWord sampleWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
open private residueSets residueSets_basis residueSets_pi from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
open private samplingMarks measurableSamplingMarks attachWord measurableAttachWord from
  MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
open private markedLiftProduct from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel

/-- Restrict the position to its actual compact range when taking cluster points. -/
private abbrev BoundedMarked (m : ℕ) := Path (Torus m) × (ProfiniteInt × unitInterval)

private def fromBoundedMarks {m : ℕ} (p : BoundedMarked m) :
    ProfiniteInt × ℝ × Path (Torus m) :=
  (p.2.1, p.2.2.val, p.1)

private theorem continuous_fromBoundedMarks {m : ℕ} :
    Continuous (fromBoundedMarks (m := m)) :=
  continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_snd.snd).prodMk continuous_fst)

private def boundedEmpirical {m : ℕ} (a : Path (Torus m)) (N : Positive) :
    ProbabilityMeasure (BoundedMarked m) :=
  (ShiftSpec.uniformPrefix N).map fun n : ℕ =>
    (shiftedRow a n, (n : ProfiniteInt), Set.projIcc 0 1 (by norm_num) ((n : ℝ) / N.val))

private theorem prefix_ae (N : Positive) :
    ∀ᵐ n ∂(ShiftSpec.uniformPrefix N : Measure ℕ), n ∈ Set.Icc 1 N.val := by
  change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N.val), _
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private theorem prefix_position {N : Positive} {n : ℕ} (hn : n ∈ Set.Icc 1 N.val) :
    (n : ℝ) / N.val ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast N.pos)).2 (by exact_mod_cast hn.2)⟩

private theorem boundedEmpirical_map {m : ℕ} (a : Path (Torus m)) (N : Positive) :
    (boundedEmpirical a N).map fromBoundedMarks = ShiftSpec.markedEmpiricalLaw a N := by
  rw [boundedEmpirical, map_comp _ (measurable_of_countable _) continuous_fromBoundedMarks.measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ShiftSpec.markedEmpiricalLaw]
  apply Measure.map_congr
  filter_upwards [prefix_ae N] with n hn
  change (_, ((Set.projIcc 0 1 (by norm_num) ((n : ℝ) / N.val) : unitInterval) : ℝ), _) = _
  rw [Set.projIcc_of_mem _ (prefix_position hn)]

private def onMarkedWords {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (p : ProfiniteInt × ℝ × Path (Torus s)) :
    ProfiniteInt × ℝ × Path (Torus m) :=
  (p.1, p.2.1, LatticeLiftSpec.projectWord b p.2.2)

private theorem continuous_projectWord {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Continuous (LatticeLiftSpec.projectWord b) := by
  refine continuous_pi fun h => continuous_pi fun i => ?_
  change Continuous (fun x : Path (Torus s) => ∏ k, x h k ^ (b i).val k)
  exact continuous_finsetProd _ fun k _ =>
    (((continuous_apply k).comp (continuous_apply h)).zpow _)

private theorem continuous_onMarkedWords {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Continuous (onMarkedWords b) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_projectWord b).comp continuous_snd.snd))

private theorem project_tupleRow {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (f : Fin s → Phase) (n : ℕ) :
    LatticeLiftSpec.projectWord b (shiftedRow (tupleRow f) n) =
      shiftedRow (ProjectedWordSpec.projectedRow f b) n := by
  funext h i
  change NoiseSpec.torusCharacter (b i).val (tupleRow f ((n : ℤ) + h)) =
    ShiftSpec.extend (fun k : Positive => ProjectedWordSpec.phaseCharacter f (b i).val k.val)
      ((n : ℤ) + h)
  rw [tupleRow_apply, phaseExtension]
  exact (phaseCharacter_eval f (b i).val _).symm

private theorem project_markedEmpirical {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (f : Fin s → Phase) (N : Positive) :
    (ShiftSpec.markedEmpiricalLaw (tupleRow f) N).map (onMarkedWords b) =
      ShiftSpec.markedEmpiricalLaw (ProjectedWordSpec.projectedRow f b) N := by
  simp only [ShiftSpec.markedEmpiricalLaw]
  rw [map_comp _ (measurable_of_countable _) (continuous_onMarkedWords b).measurable]
  congr 1
  funext n
  exact Prod.ext rfl (Prod.ext rfl (project_tupleRow b f n))

open Classical in
private def residueIndicator (q : OrdinaryV89.ApResidueLawsSpec.Modulus)
    (A : Set (ZMod q.val)) (z : ProfiniteInt) : ℂ :=
  if ResidueSpec.residue q.val z ∈ A then 1 else 0

private theorem continuous_residueIndicator (q : OrdinaryV89.ApResidueLawsSpec.Modulus)
    (A : Set (ZMod q.val)) : Continuous (residueIndicator q A) := by
  classical
  exact (continuous_of_discreteTopology (f := fun r : ZMod q.val =>
    if r ∈ A then (1 : ℂ) else 0)).comp (OrdinaryV89.ProfiniteInt.continuous_residue q.val)

private theorem offLattice_boundedLimit {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (Λ : Submodule ℤ (ExponentVector s))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hdec : ∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
      ApproximationSpec.HasFixedCharacterApproximation (ProjectedWordSpec.phaseCharacter f v)
        (N ∘ κ) → v ∈ Λ)
    (μ : ProbabilityMeasure (BoundedMarked s))
    (hμ : Tendsto (fun j => boundedEmpirical (tupleRow f) (N j)) atTop (𝓝 μ))
    (F : Finset ℤ) (v : ℤ → ExponentVector s) (hv : ∃ i ∈ F, v i ∉ Λ)
    (q : OrdinaryV89.ApResidueLawsSpec.Modulus) (r : ZMod q.val) (W : C(unitInterval, ℝ)) :
    ∫ p : BoundedMarked s, residueIndicator q {r} p.2.1 * (W p.2.2 : ℂ) *
      LatticeLiftSpec.wordCharacter F v p.1 ∂(μ : Measure _) = 0 := by
  let G : BoundedMarked s → ℂ := fun p => residueIndicator q {r} p.2.1 *
    (W p.2.2 : ℂ) * LatticeLiftSpec.wordCharacter F v p.1
  have hG : Continuous G := (((continuous_residueIndicator q {r}).comp continuous_snd.fst).mul
    (Complex.continuous_ofReal.comp (W.continuous.comp continuous_snd.snd))).mul
      ((continuous_wordCharacter F v).comp continuous_fst)
  let test := BoundedContinuousFunction.mkOfCompact (⟨G, hG⟩ : C(BoundedMarked s, ℂ))
  have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ test
  let W' : ℝ → ℂ := fun x => (W (Set.projIcc 0 1 (by norm_num) x) : ℂ)
  have hW' : Continuous W' := Complex.continuous_ofReal.comp
    (W.continuous.comp continuous_projIcc)
  let d : Positive := ⟨q.val, Nat.pos_of_ne_zero q.property⟩
  have ht := offLatticeWeighted f N Λ hN hdec F v hv d r W' hW'.continuousOn
  have he (j : ℕ) :
      (∫ p, G p ∂(boundedEmpirical (tupleRow f) (N j) : Measure _)) =
        (∑ n ∈ Finset.Icc 1 (N j).val, W' ((n : ℝ) / (N j).val) *
          (residueIndicator q {r} (n : ProfiniteInt) *
            LatticeLiftSpec.wordCharacter F v (shiftedRow (tupleRow f) n))) / ((N j).val : ℂ) := by
    rw [boundedEmpirical, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable hG.aestronglyMeasurable,
      integral_uniformPrefix, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [G, W']
    rw [mul_assoc, mul_left_comm]
  have ht' : Tendsto
      (fun j => (∑ n ∈ Finset.Icc 1 (N j).val, W' ((n : ℝ) / (N j).val) *
        (residueIndicator q {r} (n : ProfiniteInt) *
          LatticeLiftSpec.wordCharacter F v (shiftedRow (tupleRow f) n))) / ((N j).val : ℂ))
      atTop (𝓝 0) := by
    classical
    apply ht.congr'
    filter_upwards with j
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    unfold residueIndicator
    rw [map_natCast]
    split <;> split <;> first | rfl | contradiction
  change Tendsto (fun j => ∫ p, G p ∂(boundedEmpirical (tupleRow f) (N j) : Measure _))
    atTop (𝓝 (∫ p, G p ∂(μ : Measure _))) at htest
  simp_rw [he] at htest
  exact tendsto_nhds_unique htest ht'

private theorem offLattice_residueSets {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (Λ : Submodule ℤ (ExponentVector s))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hdec : ∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
      ApproximationSpec.HasFixedCharacterApproximation (ProjectedWordSpec.phaseCharacter f v)
        (N ∘ κ) → v ∈ Λ)
    (μ : ProbabilityMeasure (BoundedMarked s))
    (hμ : Tendsto (fun j => boundedEmpirical (tupleRow f) (N j)) atTop (𝓝 μ))
    (F : Finset ℤ) (v : ℤ → ExponentVector s) (hv : ∃ i ∈ F, v i ∉ Λ)
    (U : Set ProfiniteInt) (hU : U ∈ residueSets) (W : C(unitInterval, ℝ)) :
    ∫ p : BoundedMarked s, U.indicator (fun _ => (W p.2.2 : ℂ)) p.2.1 *
      LatticeLiftSpec.wordCharacter F v p.1 ∂(μ : Measure _) = 0 := by
  classical
  obtain ⟨q, A, rfl⟩ := hU
  let : NeZero q.val := ⟨q.property⟩
  let T := Finset.univ.filter (fun r : ZMod q.val => r ∈ A)
  let g (r : ZMod q.val) (p : BoundedMarked s) :=
    residueIndicator q {r} p.2.1 * (W p.2.2 : ℂ) * LatticeLiftSpec.wordCharacter F v p.1
  have hg (r : ZMod q.val) : Integrable (g r) (μ : Measure _) :=
    Continuous.integrable_of_hasCompactSupport
      ((((continuous_residueIndicator q {r}).comp continuous_snd.fst).mul
          (Complex.continuous_ofReal.comp (W.continuous.comp continuous_snd.snd))).mul
          ((continuous_wordCharacter F v).comp continuous_fst)) (HasCompactSupport.of_compactSpace _)
  have hs (p : BoundedMarked s) :
      (ResidueSpec.residue q.val ⁻¹' A).indicator (fun _ => (W p.2.2 : ℂ)) p.2.1 *
        LatticeLiftSpec.wordCharacter F v p.1 = ∑ r ∈ T, g r p := by
    rw [show (∑ r ∈ T, g r p) = ∑ r : ZMod q.val, if r ∈ A then g r p else 0 from
      Finset.sum_filter (fun r => r ∈ A) (fun r => g r p)]
    rw [Finset.sum_eq_single (ResidueSpec.residue q.val p.2.1)]
    · by_cases hz : ResidueSpec.residue q.val p.2.1 ∈ A
      · rw [ite_eq_left hz, Set.indicator_of_mem
          (show p.2.1 ∈ ResidueSpec.residue q.val ⁻¹' A from hz)]
        simp [g, residueIndicator]
      · rw [ite_eq_right hz, Set.indicator_of_notMem
          (show p.2.1 ∉ ResidueSpec.residue q.val ⁻¹' A from hz), zero_mul]
    · intro r _ hr
      simp [g, residueIndicator, Ne.symm hr]
    · simp
  simp_rw [hs]
  rw [integral_finsetSum _ (fun r _ => hg r)]
  exact Finset.sum_eq_zero fun r _ => offLattice_boundedLimit f N Λ hN hdec μ hμ F v hv q r W

private def assembleLift {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ)
    (x : (ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel b)) :
    ProfiniteInt × ℝ × Path (Torus s) :=
  (x.1.1, x.1.2.1, sampleWord b (LatticeKernelSpec.torusSection b) x.1.2.2 x.2)

private theorem measurable_assembleLift {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Measurable (assembleLift b) := by
  refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ?_)
  apply Measurable.of_eval
  intro h
  exact ((LatticeKernelSpec.measurable_torusSection b).comp
    ((measurable_pi_apply h).comp measurable_fst.snd.snd)).mul
    (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))

private theorem liftJointMarked_eq_prod {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (ν : MarkedLaw (Torus m)) :
    ((JointModelSpec.liftJointMarked b ν) : Measure _) =
      ((ν : Measure _).prod (iid (torusKernelHaar b) : Measure _)).map (assembleLift b) := by
  ext U hU
  change ((markedLiftProduct b).map (@attachWord s) ∘ₘ (ν : Measure _)) U = _
  rw [Measure.bind_apply hU (Kernel.aemeasurable _), Measure.map_apply (measurable_assembleLift b) hU,
    Measure.prod_apply ((measurable_assembleLift b) hU)]
  apply lintegral_congr
  intro p
  rw [Kernel.map_apply' _ measurableAttachWord _ hU, markedLiftProduct,
    Kernel.deterministic_prod_apply' _ _ _ (measurableAttachWord hU),
    Kernel.comap_apply, liftKernel_eq_map,
    Measure.map_apply (measurable_sampleWord b _ _) (measurable_prodMk_left (measurableAttachWord hU))]
  rfl

/-- The off-lattice tests imply that the Haar tags are independent of the
projected word and both sampling marks. -/
private theorem identify_markedLimit {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (f : Fin s → Phase) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hdec : ∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
      ApproximationSpec.HasFixedCharacterApproximation (ProjectedWordSpec.phaseCharacter f v)
        (N ∘ κ) → v ∈ Λ)
    (μ : ProbabilityMeasure (BoundedMarked s)) (ν : MarkedLaw (Torus m))
    (hμ : Tendsto (fun j => boundedEmpirical (tupleRow f) (N j)) atTop (𝓝 μ))
    (hν : ShiftSpec.IsMarkedShiftLimitAlong (fun _ => ProjectedWordSpec.projectedRow f b) N ν) :
    μ.map fromBoundedMarks = JointModelSpec.liftJointMarked b ν := by
  let Q (p : BoundedMarked s) : BoundedMarked m := (LatticeLiftSpec.projectWord b p.1, p.2)
  have hQ : Measurable Q :=
    ((LatticeLiftSpec.measurable_projectWord b).comp measurable_fst).prodMk measurable_snd
  have hmark := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuous_fromBoundedMarks (m := s))
  simp_rw [boundedEmpirical_map] at hmark
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmark
    (continuous_onMarkedWords b)
  simp_rw [project_markedEmpirical] at hproj
  have hprojEq : (μ.map fromBoundedMarks).map (onMarkedWords b) = ν := by
    have : BorelSpace (ProfiniteInt × ℝ × Path (Torus m)) := Prod.borelSpace
    exact tendsto_nhds_unique hproj hν.2
  have hνmap : (μ : Measure _).map (fromBoundedMarks ∘ Q) = ν.toMeasure := by
    rw [← hprojEq, map_comp _ continuous_fromBoundedMarks.measurable
      (continuous_onMarkedWords b).measurable, ProbabilityMeasure.toMeasure_map]
    rfl
  have hgen : (inferInstance : MeasurableSpace ProfiniteInt) =
      MeasurableSpace.generateFrom residueSets :=
    (BorelSpace.measurable_eq (α := ProfiniteInt)).trans residueSets_basis.borel_eq_generateFrom
  have hU : Set.univ ∈ residueSets := by
    exact ⟨⟨1, by norm_num⟩, Set.univ, Set.preimage_univ.symm⟩
  have hdeterm := residuePositionWeightsDetermine (μ : Measure (BoundedMarked s))
    residueSets hgen residueSets_pi hU
  have he := weightedTorusLiftLaw b (canonicalTorusSection b) μ _ hdeterm (by
    intro F v hv w hw
    obtain ⟨U, hU, W, rfl⟩ := hw
    exact offLattice_residueSets f N Λ hN hdec μ hμ F v hv U hU W)
  let R (p : BoundedMarked m × Path (torusKernel b)) : BoundedMarked s :=
    (sampleWord b (LatticeKernelSpec.torusSection b) p.1.1 p.2, p.1.2)
  have hR : Measurable R := by
    refine Measurable.prodMk ?_ measurable_fst.snd
    exact Measurable.of_eval fun h => ((LatticeKernelSpec.measurable_torusSection b).comp
      ((measurable_pi_apply h).comp measurable_fst.fst)).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
  change (μ : Measure _ ) = (((μ : Measure _).map Q).prod
    (iid (torusKernelHaar b) : Measure _)).map R at he
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, liftJointMarked_eq_prod]
  conv_lhs => rw [he]
  have heq : fromBoundedMarks ∘ R =
      assembleLift b ∘ Prod.map fromBoundedMarks id := rfl
  rw [Measure.map_map continuous_fromBoundedMarks.measurable hR, heq,
    ← Measure.map_map (measurable_assembleLift b)
      (continuous_fromBoundedMarks.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ continuous_fromBoundedMarks.measurable measurable_id,
    Measure.map_id, Measure.map_map continuous_fromBoundedMarks.measurable hQ, hνmap]

private theorem marked_convergence {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (f : Fin s → Phase) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hdec : ∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
      ApproximationSpec.HasFixedCharacterApproximation (ProjectedWordSpec.phaseCharacter f v)
        (N ∘ κ) → v ∈ Λ)
    (ν : MarkedLaw (Torus m))
    (hν : ShiftSpec.IsMarkedShiftLimitAlong (fun _ => ProjectedWordSpec.projectedRow f b) N ν) :
    ShiftSpec.IsMarkedShiftLimitAlong (fun _ => tupleRow f) N (JointModelSpec.liftJointMarked b ν) := by
  refine ⟨hN, ?_⟩
  rw [tendsto_def]
  intro U hU
  by_contra h
  obtain ⟨σ, hσ, hσU⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨μ, κ, hκ, hμ⟩ := probabilityMeasureSubsequence
    (fun j => boundedEmpirical (tupleRow f) (N (σ j)))
  let ψ := σ ∘ κ
  have hψ := hσ.comp hκ
  have hN' : Tendsto (fun j => (N (ψ j) : ℕ)) atTop atTop := hN.comp hψ.tendsto_atTop
  have hν' : ShiftSpec.IsMarkedShiftLimitAlong (fun _ => ProjectedWordSpec.projectedRow f b)
      (N ∘ ψ) ν := ⟨hN', hν.2.comp hψ.tendsto_atTop⟩
  have heq := identify_markedLimit b f (N ∘ ψ) hN'
    (fun v k hk => hdec v (ψ ∘ k) (hψ.comp hk)) μ ν hμ hν'
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fromBoundedMarks
  simp_rw [Function.comp_apply, boundedEmpirical_map, heq] at ht
  obtain ⟨j, hj⟩ := (ht.eventually hU).exists
  exact hσU (κ j) hj

theorem readJoint : readJointStatement := by
  intro s f N hN
  obtain ⟨σ, b, l, D, a, τ, hσ, hD, hdec, he, ha, hp, hsteps⟩ :=
    characterDecision f N hN
  have hN' := hN.comp hσ.tendsto_atTop
  refine ⟨σ, b, l, D, a, τ, hσ, hD, hdec, he, ha, hp, hsteps, ?_,
    jointModel_intrinsic f (N ∘ σ) a τ hN' he⟩
  exact marked_convergence a.basis f (N ∘ σ) hN' (fun v k hk => (hdec v k hk).2) _ hp

theorem readJointComplete : readJointCompleteStatement := by
  intro s f N X hX
  obtain ⟨σ, b, l, D, a, τ, hσ, hread⟩ := readJoint f N hX.1
  refine ⟨σ, b, l, D, a, τ, hσ, hread, ?_⟩
  obtain ⟨_, _, _, _, _, _, hmark, _⟩ := hread
  have h : Tendsto (fun j => (ShiftSpec.markedEmpiricalLaw (tupleRow f) (N (σ j))).map
      (fun p => p.2.2)) atTop (𝓝 (JointModelSpec.jointModelLaw a)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmark.2 continuous_snd.snd
  have hm (j : ℕ) : (ShiftSpec.markedEmpiricalLaw (tupleRow f) (N (σ j))).map
      (fun p => p.2.2) = ShiftSpec.empiricalLaw (tupleRow f) (N (σ j)) :=
    markedMarginal _ _
  simp_rw [hm] at h
  exact tendsto_nhds_unique (hX.2.comp hσ.tendsto_atTop) h

end
end ComplexShiftLimits
