import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots

open Filter MeasureTheory ProbabilityTheory Module
open scoped Topology Asymptotics

namespace ComplexShiftLimits

noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ShiftSpec NoiseSpec LatticeSpec LatticeLiftSpec LatticeKernelSpec
open ResidueSpec JointNecessitySpec ProjectedWordSpec
open ShiftLimits.ProcessSpec (iid firstProcessMarginal secondProcessMarginal Stationary)
open private samplingMarks measurableSamplingMarks attachWord measurableAttachWord
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
open private markedLiftProduct measurableJointWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel

private def liftSample {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L)
    (p : (ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel B)) :
    ProfiniteInt × ℝ × Path (Torus s) :=
  (p.1.1, p.1.2.1, fun h => torusSection B (p.1.2.2 h) * (p.2 h : Torus s))

private theorem measurable_liftSample {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) : Measurable (liftSample B) := by
  apply measurable_fst.fst.prodMk
  apply measurable_fst.snd.fst.prodMk
  exact measurable_pi_iff.mpr fun h =>
    ((measurable_torusSection B).comp
      ((measurable_pi_apply h).comp measurable_fst.snd.snd)).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))

private theorem markedLift_product {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (W : MarkedLaw (Torus m)) :
    (liftJointMarked B W : Measure _) =
      ((W : Measure _).prod (iid (torusKernelHaar B) : Measure (Path (torusKernel B)))).map
        (liftSample B) := by
  change (markedLiftProduct B).map (@attachWord s) ∘ₘ (W : Measure _) = _
  ext U hU
  rw [Measure.bind_apply hU (Kernel.aemeasurable _),
    Measure.map_apply (measurable_liftSample B) hU,
    Measure.prod_apply (measurable_liftSample B hU)]
  apply lintegral_congr
  intro w
  rw [Kernel.map_apply' _ measurableAttachWord _ hU]
  change ((Kernel.deterministic (@samplingMarks m) measurableSamplingMarks) ×ₖ
    (torusLiftKernel B).comap (fun x => x.2.2) measurableJointWord) w
      (attachWord ⁻¹' U) = _
  rw [Kernel.deterministic_prod_apply' _ _ _ (measurableAttachWord hU), Kernel.comap_apply]
  change torusLiftKernelWithSection B (torusSection B) (measurable_torusSection B) w.2.2
    (Prod.mk (samplingMarks w) ⁻¹' (attachWord ⁻¹' U)) = _
  rw [torusLiftKernelWithSection_apply B _ _, Measure.map_apply]
  · rfl
  · exact measurable_pi_iff.mpr fun h =>
      measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply h))
  · exact measurable_prodMk_left (measurableAttachWord hU)

theorem jointModelIndependentLift : jointModelIndependentLiftStatement := by
  intro s b l a
  rw [show JointModelSpec.jointModelMarkedLaw a =
    liftJointMarked a.basis (jointProjectedMarkedLaw a) from rfl,
    markedLift_product]
  change (((jointModelInputLaw a : Measure _).map (jointProjectedSample a)).prod _).map _ = _
  conv_lhs =>
    rw [← Measure.map_id (μ := (iid (torusKernelHaar a.basis) : Measure (Path (torusKernel a.basis)))),
      Measure.map_prod_map _ _ (measurableJointProjectedSample a) measurable_id,
      Measure.map_map (measurable_liftSample a.basis)
        ((measurableJointProjectedSample a).prodMap measurable_id)]
  rfl

private theorem approximationForProjectedWord {s : ℕ}
    (f : Fin s → Phase) (N : ℕ → Positive) (X : ProcessLaw (Torus s))
    (hX : IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N X) :
    ∃ (σ : ℕ → ℕ) (D m : ℕ) (B : Basis (Fin m) ℤ (characterLattice X))
      (τ : ScaleBasisSpec.Frequency (characterLattice X)),
      StrictMono σ ∧
      (∀ i, ∃ χ, ApproximationSpec.IsFixedCharacterApproximation
        (phaseCharacter f (B i).val) (N ∘ σ) χ (fun j => τ j (B i))) ∧
      (∀ i, ScaleBasisSpec.BoundedAt (fun j => ((N (σ j) : ℕ) : ℝ)) τ D (B i)) := by
  obtain ⟨σ, D, t, hσ, _, ht⟩ := latticeApproximation f N X hX
  obtain ⟨m, ⟨B⟩⟩ := finiteLatticeBasis (characterLattice X)
  let τ : ScaleBasisSpec.Frequency (characterLattice X) := fun j => (t j).toIntLinearMap
  have hN : Tendsto (fun j => (N (σ j) : ℕ)) atTop atTop := hX.1.comp hσ.tendsto_atTop
  refine ⟨σ, D, m, B, τ, hσ, ?_, ?_⟩
  · intro i
    obtain ⟨χ, C, K, hi⟩ := ht (B i)
    refine ⟨χ, hN, max C ((D + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hi, hN.eventually_ge_atTop (max 1 ⌈K⌉₊)] with j hj hK
    let x : ℝ := (N (σ j) : ℕ)
    have hx : 1 ≤ x := Nat.one_le_cast.mpr (N (σ j)).pos
    have hKx : K ≤ x := (Nat.le_ceil K).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hK))
    refine ⟨hj.1.trans (le_max_left _ _), ?_⟩
    calc
      |τ j (B i)| ≤ K * x ^ D := hj.2
      _ ≤ x * x ^ D := mul_le_mul_of_nonneg_right hKx (by positivity)
      _ = x ^ (D + 1) := by rw [pow_succ, mul_comm]
      _ ≤ x ^ max C ((D + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  · intro i
    obtain ⟨χ, C, K, hi⟩ := ht (B i)
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hi] with j hj
    simpa only [τ, AddMonoidHom.coe_toIntLinearMap, Real.norm_eq_abs, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hj.2

open BackgroundJoiningSpec (Marks markedShift)
open private map_comp stationary_map continuous_markedShift continuous_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private ArchAlphabet ArchInput archInputLaw archSample measurable_archSample
  backgroundPath background_entropy taylor_from_extraction
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
open private signal obs pairObservation measurable_signal measurable_obs measurable_pairObservation
  stationary_pair factor_completed from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport

private theorem measurable_modelBackgroundPath {F : Type} [TopologicalSpace F] [MeasurableSpace F] :
    Measurable (backgroundPath (F := F)) := by
  refine measurable_pi_iff.mpr fun h => ?_
  exact ((measurable_pi_apply h).comp measurable_snd.snd).prodMk
    (((continuous_translate h).measurable.comp measurable_fst).prodMk
      (continuous_projIcc.measurable.comp measurable_snd.fst))

private def multiplyLocal {s b l : ℕ} (a : JointModelData s b l)
    (x : Path (ArchAlphabet b l × Marks)) : Path (Torus (b + l)) :=
  fun h i => localFactor (a.χ i) (a.w i) (x h).2.1 *
    Fin.addCases (fun j => (x h).1 (Sum.inl j)) (fun j => (x h).1 (Sum.inr j)) i

private theorem measurable_multiplyLocal {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (multiplyLocal a) := by
  refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun i => ?_
  have hz : Measurable (fun x : Path (ArchAlphabet b l × Marks) => (x h).2.1) :=
    (measurable_pi_apply h).snd.fst
  have hlocal : Measurable (ResidueSpec.localFactor (a.χ i) (a.w i)) := by
    have hzero : (fun z => ResidueSpec.localFactorPath (a.χ i) (a.w i) z 0) =
        ResidueSpec.localFactor (a.χ i) (a.w i) := by
      funext z
      change ResidueSpec.localFactor (a.χ i) (a.w i) (z + (0 : ℤ)) = _
      rw [Int.cast_zero, add_zero]
    rw [← hzero]
    exact (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath (a.χ i) (a.w i))
  refine (hlocal.comp hz).mul ?_
  induction i using Fin.addCases with
  | left j =>
    simpa [Function.comp_def] using (measurable_pi_apply (Sum.inl j)).comp (measurable_pi_apply h).fst
  | right j =>
    simpa [Function.comp_def] using (measurable_pi_apply (Sum.inr j)).comp (measurable_pi_apply h).fst

private theorem multiplyLocal_arch {s b l : ℕ} (a : JointModelData s b l)
    (x : ArchInput a) :
    multiplyLocal a (backgroundPath (archSample a x)) = jointSignalWord a x.1 x.2.1 x.2.2 := by
  funext h i
  induction i using Fin.addCases <;>
    simp [multiplyLocal, backgroundPath, archSample, JointModelSpec.jointSignalWord,
      JointModelSpec.jointPhaseWord, ResidueSpec.localFactorPath]

private def modelSignal {s b l : ℕ} (a : JointModelData s b l) :
    ArchInput a → Path (Torus (b + l)) :=
  multiplyLocal a ∘ backgroundPath ∘ archSample a

private theorem measurable_modelSignal {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (modelSignal a) :=
  (measurable_multiplyLocal a).comp
    (measurable_modelBackgroundPath.comp (measurable_archSample a))

private theorem stationary_modelBackground {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : ScaleBasisSpec.Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (he : Extracted D f a N τ) :
    let μ := ((archInputLaw a).map (archSample a)).map backgroundPath
    Stationary μ ∧ EntropySpec.processEntropy μ = 0 := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let μ := (archInputLaw a).map (archSample a)
  have hp := taylor_from_extraction f a N τ hN he
  have hmark := BackgroundJoining.markedStationary _ _ μ hp
  refine ⟨?_, background_entropy a _ _ hp⟩
  change (μ.map backgroundPath).map ShiftSpec.shift = μ.map backgroundPath
  rw [map_comp _ measurable_modelBackgroundPath ShiftLimits.measurable_shift]
  conv_rhs =>
    rw [← hmark, map_comp _ continuous_markedShift.measurable measurable_modelBackgroundPath]
  congr 1
  funext x h
  have hz : translate h (translate 1 x.1) = translate (h + 1) x.1 := by
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ProfiniteInt)]
  simp [backgroundPath, markedShift, ShiftLimits.ProcessSpec.shift, hz]

private theorem stationary_modelSignal {s b l D : ℕ} (f : Fin s → Phase)
    (a : JointModelData s b l) (N : ℕ → Positive) (τ : ScaleBasisSpec.Frequency a.lattice)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (he : Extracted D f a N τ) :
    let μ := (archInputLaw a).map (modelSignal a)
    Stationary μ ∧ EntropySpec.processEntropy μ = 0 := by
  obtain ⟨hs, hz⟩ := stationary_modelBackground f a N τ hN he
  have hm := measurable_multiplyLocal a
  have heq : (((archInputLaw a).map (archSample a)).map backgroundPath).map (multiplyLocal a) =
      (archInputLaw a).map (modelSignal a) := by
    rw [map_comp _ (measurable_archSample a) measurable_modelBackgroundPath,
      map_comp _ (measurable_modelBackgroundPath.comp (measurable_archSample a)) hm]
    rfl
  rw [← heq]
  refine ⟨stationary_map _ hs _ hm (fun _ => rfl), ?_⟩
  exact le_antisymm ((processEntropyFactorLe _ hs _ hm (Eventually.of_forall fun _ => rfl)).trans
    hz.le) bot_le

private def modelObservedPair {s b l : ℕ} (a : JointModelData s b l)
    (x : JointModelSample a) : Path (Torus (b + l) × Torus (b + l)) :=
  fun h => (modelSignal a (x.1, x.2.1) h, (jointProjectedSample a x).2.2 h)

private def modelInputAssoc {s b l : ℕ} (a : JointModelData s b l) :
    JointModelSample a ≃ᵐ (ArchInput a × Path (Torus (b + l))) :=
  MeasurableEquiv.prodAssoc.symm

private theorem modelInput_assoc {s b l : ℕ} (a : JointModelData s b l) :
    (jointModelInputLaw a).map (modelInputAssoc a) =
      (archInputLaw a).prod (iid (jointNoiseLaw a)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact (measurePreserving_prodAssoc residueHaar
    (PolynomialSpec.unitIntervalUniform.toMeasure.prod (jointLowerAngleLaw a).toMeasure)
    (iid (jointNoiseLaw a)).toMeasure).symm.map_eq

private theorem modelObservedPair_eq {s b l : ℕ} (a : JointModelData s b l) :
    (jointModelInputLaw a).map (modelObservedPair a) =
      VectorSupportSpec.signalObservationLaw ((archInputLaw a).map (modelSignal a))
        (jointNoiseLaw a) := by
  change _ = (((archInputLaw a).map (modelSignal a)).prod
    (iid (jointNoiseLaw a))).map pairObservation
  have hn : (iid (jointNoiseLaw a)).map id = iid (jointNoiseLaw a) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [ProbabilityMeasure.toMeasure_map]
  rw [← hn, ProbabilityMeasure.map_prod_map _ _ (measurable_modelSignal a) measurable_id,
    ← modelInput_assoc, map_comp _ (modelInputAssoc a).measurable
      ((measurable_modelSignal a).prodMap measurable_id),
    map_comp _ (((measurable_modelSignal a).prodMap measurable_id).comp
      (modelInputAssoc a).measurable) measurable_pairObservation]
  congr 1

private theorem modelObservedPair_measurable {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (modelObservedPair a) := by
  refine measurable_pi_iff.mpr fun h => ?_
  exact ((measurable_pi_apply h).comp ((measurable_modelSignal a).comp
    (measurable_fst.prodMk measurable_snd.fst))).prodMk
    ((measurable_pi_apply h).comp (measurableJointProjectedSample a).snd.snd)

private theorem modelObserved_eq {s b l : ℕ} (a : JointModelData s b l) :
    secondProcessMarginal (VectorSupportSpec.signalObservationLaw
      ((archInputLaw a).map (modelSignal a)) (jointNoiseLaw a)) =
      (jointProjectedMarkedLaw a).map (fun x => x.2.2) := by
  rw [← modelObservedPair_eq]
  change ((jointModelInputLaw a).map (modelObservedPair a)).map obs =
    ((jointModelInputLaw a).map (jointProjectedSample a)).map (fun x => x.2.2)
  rw [map_comp _ (modelObservedPair_measurable a) measurable_obs,
    map_comp _ (measurableJointProjectedSample a) measurableJointWord]
  rfl

private theorem embeddedNoise_stabilizer {s b l : ℕ} (a : JointModelData s b l)
    (h : torusStabilizer (jointNoiseLaw a) = {1}) :
    torusStabilizer a.ρ = {1} := by
  have hm := measurableJointNoiseEmbedding b l
  ext g
  change rotateTorusLaw g a.ρ = a.ρ ↔ g ∈ ({1} : Set (Torus l))
  constructor
  · intro hg
    have he : jointNoiseEmbedding b g ∈ torusStabilizer (jointNoiseLaw a) := by
      change (a.ρ.map (jointNoiseEmbedding b)).map (fun z => jointNoiseEmbedding b g * z) =
        a.ρ.map (jointNoiseEmbedding b)
      have hmul (x : Torus l) :
          jointNoiseEmbedding b g * jointNoiseEmbedding b x = jointNoiseEmbedding b (g * x) := by
        funext i
        induction i using Fin.addCases <;>
          simp [JointModelSpec.jointNoiseEmbedding, Pi.mul_apply]
      have ht : Measurable (fun z : Torus (b + l) => jointNoiseEmbedding b g * z) :=
        measurable_const.mul measurable_id
      have hg' : Measurable (fun z : Torus l => g * z) := measurable_const.mul measurable_id
      rw [map_comp _ hm ht]
      rw [show (fun z : Torus (b + l) => jointNoiseEmbedding b g * z) ∘
        jointNoiseEmbedding b = jointNoiseEmbedding b ∘ (fun z : Torus l => g * z) from
        funext hmul]
      rw [← map_comp _ hg' hm]
      exact congrArg (fun ν : ProbabilityMeasure (Torus l) => ν.map (jointNoiseEmbedding b)) hg
    rw [h, Set.mem_singleton_iff] at he
    rw [Set.mem_singleton_iff]
    funext i
    simpa [JointModelSpec.jointNoiseEmbedding] using congrFun he (Fin.natAdd b i)
  · intro hg
    rw [Set.mem_singleton_iff] at hg
    subst g
    apply ProbabilityMeasure.toMeasure_injective
    simp [NoiseSpec.rotateTorusLaw, ProbabilityMeasure.toMeasure_map]

private theorem modelNoiseNormalized {s b l : ℕ} (a : JointModelData s b l)
    (hs : Stationary ((archInputLaw a).map (modelSignal a)))
    (hz : EntropySpec.processEntropy ((archInputLaw a).map (modelSignal a)) = 0)
    (hfull : characterLattice ((jointProjectedMarkedLaw a).map (fun x => x.2.2)) = ⊤) :
    torusStabilizer (jointNoiseLaw a) = {1} := by
  rw [torusStabilizerTrivial]
  obtain ⟨h, _⟩ := VectorSupport.survivingExponents_eq_fourierSupport _ _ hs hz
  rw [← modelObserved_eq a] at hfull
  change Submodule.span ℤ (LatticeSpec.survivingExponents _) = ⊤ at hfull
  rwa [h] at hfull

private theorem observedFull_comap {Ω E : Type*} [MeasurableSpace E] (W : Ω → Path E) :
    MeasurableSpace.comap (fun x (i : (Set.univ : Set ℤ)) => W x i) inferInstance =
      MeasurableSpace.comap W inferInstance := by
  apply le_antisymm
  · exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (w : Path E) (i : (Set.univ : Set ℤ)) => w i)
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ)) rfl
  · let f (w : ↑(Set.univ : Set ℤ) → E) (i : ℤ) := w ⟨i, Set.mem_univ i⟩
    have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    exact MeasurableSpace.comap_le_comap_of_eq_comp f hf rfl

private theorem recover_model {s b l : ℕ} (a : JointModelData s b l)
    (hs : Stationary ((archInputLaw a).map (modelSignal a)))
    (hz : EntropySpec.processEntropy ((archInputLaw a).map (modelSignal a)) = 0)
    (hn : torusStabilizer (jointNoiseLaw a) = {1}) :
    JointModelNoiseRecovered a := by
  let P : Measure (Path (Torus (b + l) × Torus (b + l))) :=
    VectorSupportSpec.signalObservationLaw ((archInputLaw a).map (modelSignal a)) (jointNoiseLaw a)
  let unmix (x : Path (Torus (b + l) × Torus (b + l))) : Path (Torus (b + l)) :=
    fun h => (x h).1⁻¹ * (x h).2
  obtain ⟨_, hS, hG⟩ := VectorSupport.recoverSignalAndNoise _ _ hs hz hn
  change Measurable[EntropySpec.observedField P obs Set.univ] signal at hS
  change Measurable[EntropySpec.observedField P obs Set.univ] unmix at hG
  unfold EntropySpec.observedField at hS hG
  rw [observedFull_comap] at hS hG
  obtain ⟨S, hSm, hS⟩ := factor_completed P hS
  obtain ⟨G, hGm, hG⟩ := factor_completed P hG
  refine ⟨S, G, hSm, hGm, ?_⟩
  have hmap : (jointModelInputLaw a : Measure _).map (modelObservedPair a) = P :=
    congrArg ProbabilityMeasure.toMeasure (modelObservedPair_eq a)
  rw [← hmap] at hS hG
  have hS' := (ae_map_iff (modelObservedPair_measurable a).aemeasurable
    (measurableSet_eq_fun measurable_signal (hSm.comp measurable_obs))).mp hS
  have hm : Measurable unmix := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).fst.inv).mul (measurable_pi_apply h).snd
  have hG' := (ae_map_iff (modelObservedPair_measurable a).aemeasurable
    (measurableSet_eq_fun hm (hGm.comp measurable_obs))).mp hG
  filter_upwards [hS', hG'] with x hx hy
  refine ⟨hx.symm.trans (multiplyLocal_arch a _), hy.symm.trans ?_⟩
  funext h
  change (modelSignal a (x.1, x.2.1) h)⁻¹ *
    (jointSignalWord a x.1 x.2.1.1 x.2.1.2 h * x.2.2 h) = _
  rw [show modelSignal a (x.1, x.2.1) = jointSignalWord a x.1 x.2.1.1 x.2.1.2 from
    multiplyLocal_arch a _]
  exact inv_mul_cancel_left _ _

open private map_empirical from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectedWord
open private continuous_collect collect_expandedEmpiricalLaw
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

private theorem marked_subsequence {s : ℕ} (x : Path (Torus s)) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ μ : MarkedLaw (Torus s), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMarkedShiftLimitAlong (fun _ => x) (N ∘ σ) μ := by
  letI : BorelSpace Marks := Prod.borelSpace
  letI : BorelSpace (Unit × Marks) := Prod.borelSpace
  letI : BorelSpace (Torus s × (Unit × Marks)) := Prod.borelSpace
  letI : BorelSpace (Path (Torus s × (Unit × Marks))) := Pi.borelSpace
  letI : BorelSpace (Torus s × Unit) := Prod.borelSpace
  letI : BorelSpace (Path (Torus s × Unit)) := Pi.borelSpace
  letI : BorelSpace (ℝ × Path (Torus s × Unit)) := Prod.borelSpace
  letI : BorelSpace (ProfiniteInt × ℝ × Path (Torus s × Unit)) := Prod.borelSpace
  let y h := (x h, ())
  let A j := BackgroundJoiningSpec.expandedEmpiricalLaw y (N j)
  obtain ⟨ν, σ, hσ, hν⟩ := probabilityMeasureSubsequence A
  let F (p : Path (Torus s × (Unit × Marks))) :=
    ((p 0).2.2.1, ((p 0).2.2.2 : ℝ), fun h => (p h).1)
  have hF : Continuous F := (continuous_apply (0 : ℤ)).snd.snd.fst.prodMk
    ((continuous_subtype_val.comp (continuous_apply (0 : ℤ)).snd.snd.snd).prodMk
      (continuous_pi fun h => (continuous_apply h).fst))
  refine ⟨ν.map F, σ, hσ, hN.comp hσ.tendsto_atTop, ?_⟩
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hF
  convert hc using 1
  funext j
  have hdrop := map_empirical y (N (σ j)) Prod.fst measurable_fst
  change markedEmpiricalLaw (Prod.fst ∘ y) (N (σ j)) = (A (σ j)).map F
  rw [← hdrop, ← collect_expandedEmpiricalLaw y (N (σ j))]
  have hd : Measurable (fun p : ProfiniteInt × ℝ × Path (Torus s × Unit) =>
      (p.1, p.2.1, Prod.fst ∘ p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_pi_iff.mpr fun h => measurable_fst.comp
        ((measurable_pi_apply h).comp measurable_snd.snd)))
  rw [map_comp _ continuous_collect.measurable hd]
  rfl

private def projectMarked {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (x : ProfiniteInt × ℝ × Path (Torus s)) :
    ProfiniteInt × ℝ × Path (Torus m) :=
  (x.1, x.2.1, projectWord B x.2.2)

private theorem continuous_projectMarked {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) : Continuous (projectMarked B) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_pi fun h => (continuous_torusProjection B).comp (continuous_apply h)).comp
      continuous_snd.snd))

private theorem observed_marked {s : ℕ} {x : Path (Torus s)} {N : ℕ → Positive}
    {μ : MarkedLaw (Torus s)} {X : ProcessLaw (Torus s)}
    (hm : IsMarkedShiftLimitAlong (fun _ => x) N μ)
    (hX : IsShiftLimitAlong (fun _ => x) N X) :
    μ.map (fun p => p.2.2) = X := by
  apply tendsto_nhds_unique _ hX.2
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2
    (continuous_snd.snd : Continuous (fun p : ProfiniteInt × ℝ × Path (Torus s) => p.2.2))
  convert ht using 1
  funext j
  exact (ComplexShiftLimits.markedMarginal x (N j)).symm

open private residueMarginal_eq_haar fstPath sndPath
  measurable_fstPath measurable_sndPath from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private measurable_tagWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
open private infinitePi_split from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots

private theorem ae_of_preserving {A : Type*} [MeasurableSpace A] {P : Measure A}
    {F : A → A} (hF : MeasurePreserving F P P) {p : A → Prop} (hp : ∀ᵐ x ∂P, p x) :
    ∀ᵐ x ∂P, p (F x) := by
  apply ae_of_ae_map hF.measurable.aemeasurable
  simpa only [hF.map_eq] using hp

private theorem noiseSignal_commute {s : ℕ} (M : ProcessLaw (Torus s × Torus s))
    (hs : Stationary M) (K : Path (Torus s × Torus s) → Path (Torus s))
    (_hK : Measurable K) (heq : ∀ x, K (ShiftSpec.shift x) = ShiftSpec.shift (K x))
    (F : Path (Torus s) → Path (Torus s)) (hF : Measurable F)
    (h : K =ᵐ[(M : Measure _)] F ∘ obs) :
    ∀ᵐ w ∂(secondProcessMarginal M : Measure _),
      F (ShiftSpec.shift w) = ShiftSpec.shift (F w) := by
  have hm : MeasurePreserving (ShiftSpec.shift (E := Torus s × Torus s))
      (M : Measure (Path (Torus s × Torus s))) (M : Measure (Path (Torus s × Torus s))) := by
    refine ⟨ShiftLimits.measurable_shift, ?_⟩
    exact congrArg ProbabilityMeasure.toMeasure hs
  have hp : MeasurableSet {w | F (ShiftSpec.shift w) = ShiftSpec.shift (F w)} :=
    measurableSet_eq_fun (hF.comp ShiftLimits.measurable_shift)
      (ShiftLimits.measurable_shift.comp hF)
  change ∀ᵐ w ∂((M : Measure (Path (Torus s × Torus s))).map obs),
    F (ShiftSpec.shift w) = ShiftSpec.shift (F w)
  apply (ae_map_iff measurable_obs.aemeasurable hp).mpr
  filter_upwards [h, ae_of_preserving hm h] with x h₁ h₂
  exact h₂.symm.trans ((heq x).trans (congrArg ShiftSpec.shift h₁))

private theorem iid_pairPaths {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (η : ProbabilityMeasure E) (ν : ProbabilityMeasure F) :
    ((iid η : Measure (Path E)).prod (iid ν : Measure (Path F))).map
      (fun p => ShiftLimits.ProcessSpec.pairPaths p.1 p.2) =
        (iid (η.prod ν) : Measure (Path (E × F))) := by
  let pair : Path E × Path F → Path (E × F) :=
    fun p => ShiftLimits.ProcessSpec.pairPaths p.1 p.2
  let split : Path (E × F) → Path E × Path F := fun x => (fstPath x, sndPath x)
  have hm : Measurable pair := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd)
  have hs : Measurable split := measurable_fstPath.prodMk measurable_sndPath
  change ((Measure.infinitePi (fun _ : ℤ => (η : Measure E))).prod
    (Measure.infinitePi (fun _ : ℤ => (ν : Measure F)))).map pair = _
  rw [← infinitePi_split (fun _ : ℤ => (η : Measure E)) (fun _ : ℤ => (ν : Measure F))]
  change ((iid (η.prod ν) : Measure (Path (E × F))).map split).map pair = _
  rw [Measure.map_map hm hs, show pair ∘ split = id from rfl, Measure.map_id]

private def markedBackground {k s : ℕ} (S : Path (Torus k) → Path (Torus s))
    (x : ProfiniteInt × ℝ × Path (Torus k)) : Path (Torus s × (ProfiniteInt × ℝ)) :=
  fun h => (S x.2.2 h, translate h x.1, x.2.1)

private theorem measurable_markedBackground {k s : ℕ} {S : Path (Torus k) → Path (Torus s)}
    (hS : Measurable S) : Measurable (markedBackground S) :=
  measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp (hS.comp measurableJointWord)).prodMk
      (((continuous_translate h).measurable.comp measurable_fst).prodMk measurable_snd.fst)

private theorem stationarity_from_marked {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : MarkedLaw E) (hμ : μ.map markedShift = μ) (F' : ProfiniteInt × ℝ × Path E → Path F)
    (hF : Measurable F')
    (he : ∀ᵐ x ∂(μ : Measure _), F' (markedShift x) = ShiftSpec.shift (F' x)) :
    Stationary (μ.map F') := by
  have hm : Measurable (markedShift (A := E)) :=
    ((continuous_translate 1).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd.snd))
  change (μ.map F').map ShiftSpec.shift = μ.map F'
  rw [map_comp _ hF ShiftLimits.measurable_shift, ← congrArg (fun ν : MarkedLaw E => ν.map F') hμ,
    map_comp _ hm hF]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (he.mono fun _ hx => hx.symm))

private theorem entropy_markedBackground {k s : ℕ} (μ : MarkedLaw (Torus k))
    (hμ : μ.map markedShift = μ) (S : Path (Torus k) → Path (Torus s)) (hS : Measurable S)
    (hs : Stationary (μ.map (markedBackground S)))
    (hz : EntropySpec.processEntropy ((μ.map (fun x => x.2.2)).map S) = 0) :
    EntropySpec.processEntropy (μ.map (markedBackground S)) = 0 := by
  let B := μ.map (markedBackground S)
  have hm := measurable_markedBackground hS
  have hB₀ : firstProcessMarginal B = (μ.map (fun x => x.2.2)).map S := by
    change (μ.map (markedBackground S)).map fstPath = _
    rw [map_comp _ hm measurable_fstPath, map_comp _ measurableJointWord hS]
    rfl
  apply processEntropyPairZero B hs (hB₀.symm ▸ hz)
  let M := secondProcessMarginal B
  have hM : Stationary M := stationary_map B hs _ measurable_sndPath (fun _ => rfl)
  have heq : M = μ.map (sndPath ∘ markedBackground S) :=
    map_comp _ hm measurable_sndPath
  have hR : firstProcessMarginal M = ZeroBackgroundSpec.profiniteResidueLaw := by
    change M.map fstPath = _
    rw [heq, map_comp _ (measurable_sndPath.comp hm) measurable_fstPath]
    have hp : Measurable ZeroBackgroundSpec.profiniteResiduePath :=
      measurable_pi_iff.mpr fun h => (continuous_translate h).measurable
    rw [show fstPath ∘ (sndPath ∘ markedBackground S) =
      ZeroBackgroundSpec.profiniteResiduePath ∘ Prod.fst from rfl,
      ← map_comp _ measurable_fst hp, residueMarginal_eq_haar μ hμ]
    rfl
  have hU : secondProcessMarginal M =
      (μ.map (fun x => x.2.1)).map (fun z : ℝ => fun _ : ℤ => z) := by
    change M.map sndPath = _
    have hc : Measurable (fun z : ℝ => fun _ : ℤ => z) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    rw [heq, map_comp _ (measurable_sndPath.comp hm) measurable_sndPath,
      map_comp _ measurable_snd.fst hc]
    rfl
  apply processEntropyPairZero M hM
  · rw [hR]
    exact profiniteResidueEntropyZero
  · rw [hU]
    exact constantPathEntropyZero _

private theorem recover_pair {s b l : ℕ} (a : JointModelData s b l)
    (S G : Path (Torus (b + l)) → Path (Torus (b + l))) (hS : Measurable S) (hG : Measurable G)
    (hrec : ∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
      S (jointProjectedSample a x).2.2 = jointSignalWord a x.1 x.2.1.1 x.2.1.2 ∧
      G (jointProjectedSample a x).2.2 = x.2.2) :
    let M := VectorSupportSpec.signalObservationLaw ((archInputLaw a).map (modelSignal a))
      (jointNoiseLaw a)
    (signal =ᵐ[(M : Measure _)] S ∘ obs) ∧
      ((fun x h => (x h).1⁻¹ * (x h).2) =ᵐ[(M : Measure _)] G ∘ obs) := by
  intro M
  have hmap : (M : Measure _) = (jointModelInputLaw a : Measure _).map (modelObservedPair a) :=
    congrArg ProbabilityMeasure.toMeasure (modelObservedPair_eq a).symm
  have hu : Measurable (fun (x : Path (Torus (b + l) × Torus (b + l))) h =>
      (x h).1⁻¹ * (x h).2) := measurable_pi_iff.mpr fun h =>
    (measurable_pi_apply h).fst.inv.mul (measurable_pi_apply h).snd
  rw [hmap]
  constructor
  · apply (ae_map_iff (modelObservedPair_measurable a).aemeasurable
      (measurableSet_eq_fun measurable_signal (hS.comp measurable_obs))).mpr
    filter_upwards [hrec] with x hx
    exact (multiplyLocal_arch a _).trans hx.1.symm
  · apply (ae_map_iff (modelObservedPair_measurable a).aemeasurable
      (measurableSet_eq_fun hu (hG.comp measurable_obs))).mpr
    filter_upwards [hrec] with x hx
    rw [show (G ∘ obs) (modelObservedPair a x) = x.2.2 from hx.2]
    funext h
    change (modelSignal a (x.1, x.2.1) h)⁻¹ *
      (jointSignalWord a x.1 x.2.1.1 x.2.1.2 h * x.2.2 h) = _
    rw [show modelSignal a (x.1, x.2.1) = jointSignalWord a x.1 x.2.1.1 x.2.1.2 from
      multiplyLocal_arch a _]
    exact inv_mul_cancel_left _ _

private theorem recovered_models {s b l : ℕ} (a : JointModelData s b l)
    (S G : Path (Torus (b + l)) → Path (Torus (b + l))) (hS : Measurable S) (hG : Measurable G)
    (hrec : ∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
      S (jointProjectedSample a x).2.2 = jointSignalWord a x.1 x.2.1.1 x.2.1.2 ∧
      G (jointProjectedSample a x).2.2 = x.2.2) :
    let W := (jointProjectedMarkedLaw a).map (fun x => x.2.2)
    W.map S = (archInputLaw a).map (modelSignal a) ∧ W.map G = iid (jointNoiseLaw a) ∧
    ∀ᵐ w ∂(W : Measure _), S w * G w = w := by
  intro W
  have hW : W = (jointModelInputLaw a).map (fun x => (jointProjectedSample a x).2.2) :=
    map_comp _ (measurableJointProjectedSample a) measurableJointWord
  have hw : Measurable (fun x => (jointProjectedSample a x).2.2) :=
    measurableJointWord.comp (measurableJointProjectedSample a)
  have hi₁ : (jointModelInputLaw a).map (fun x => (x.1, x.2.1)) = archInputLaw a := by
    change (jointModelInputLaw a).map (Prod.fst ∘ modelInputAssoc a) = _
    rw [← map_comp _ (modelInputAssoc a).measurable measurable_fst, modelInput_assoc,
      ProbabilityMeasure.map_fst_prod]
  have hi₂ : (jointModelInputLaw a).map (fun x => x.2.2) = iid (jointNoiseLaw a) := by
    change (jointModelInputLaw a).map (Prod.snd ∘ modelInputAssoc a) = _
    rw [← map_comp _ (modelInputAssoc a).measurable measurable_snd, modelInput_assoc,
      ProbabilityMeasure.map_snd_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW, map_comp _ hw hS, ← hi₁,
      map_comp _ (measurable_fst.prodMk measurable_snd.fst) (measurable_modelSignal a)]
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [hrec] with x hx
    change S (jointProjectedSample a x).2.2 = modelSignal a (x.1, x.2.1)
    exact hx.1.trans (multiplyLocal_arch a (x.1, x.2.1)).symm
  · rw [hW, map_comp _ hw hG, ← hi₂]
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_congr (hrec.mono fun _ h => h.2)
  · rw [hW, ProbabilityMeasure.toMeasure_map]
    have hmul : Measurable (fun w => S w * G w) := hS.mul hG
    apply (ae_map_iff hw.aemeasurable (measurableSet_eq_fun hmul measurable_id)).mpr
    filter_upwards [hrec] with x hx
    exact congrArg₂ (· * ·) hx.1 hx.2

private theorem lift_from_tags {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (μ : MarkedLaw (Torus s))
    (h :
      (μ : Measure _).map (fun x => (projectMarked B x,
        tagWord B (torusSection B) (canonicalTorusSection B) x.2.2)) =
      ((μ.map (projectMarked B) : MarkedLaw (Torus m)) : Measure _).prod
        (iid (torusKernelHaar B) : Measure (Path (torusKernel B)))) :
    μ = liftJointMarked B (μ.map (projectMarked B)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [markedLift_product, ← h]
  have hm : Measurable (fun x : ProfiniteInt × ℝ × Path (Torus s) => (projectMarked B x,
      tagWord B (torusSection B) (canonicalTorusSection B) x.2.2)) :=
    (continuous_projectMarked B).measurable.prodMk
      ((measurable_tagWord B (canonicalTorusSection B)).comp measurableJointWord)
  rw [Measure.map_map (measurable_liftSample B) hm]
  have hid : liftSample B ∘ (fun x => (projectMarked B x,
      tagWord B (torusSection B) (canonicalTorusSection B) x.2.2)) = id := by
    funext x
    refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
    change torusSection B (projectWord B x.2.2 h) *
      ((torusSection B (projectWord B x.2.2 h))⁻¹ * x.2.2 h) = x.2.2 h
    exact mul_inv_cancel_left _ _
  rw [hid, Measure.map_id]

private theorem marked_limit_lift {s b l : ℕ} (a : JointModelData s b l)
    (μ : MarkedLaw (Torus s)) (hμ : μ.map markedShift = μ)
    (hproj : μ.map (projectMarked a.basis) = jointProjectedMarkedLaw a)
    (hX : (μ.map (fun x => x.2.2)) =
      torusLiftLaw a.basis (projectedLaw a.basis (μ.map (fun x => x.2.2))))
    (hs : Stationary ((archInputLaw a).map (modelSignal a)))
    (hz : EntropySpec.processEntropy ((archInputLaw a).map (modelSignal a)) = 0)
    (hrec : JointModelNoiseRecovered a) :
    μ = jointModelMarkedLaw a := by
  let B := a.basis
  let X := μ.map (fun x => x.2.2)
  let W := projectedLaw B X
  have hW : W = (jointProjectedMarkedLaw a).map (fun x => x.2.2) := by
    rw [← hproj, map_comp _ (continuous_projectMarked B).measurable measurableJointWord]
    change ((μ.map (fun x => x.2.2)).map (projectWord B)) = _
    exact map_comp _ measurableJointWord (LatticeLiftSpec.measurable_projectWord B)
  obtain ⟨S, G, hS, hG, hrec⟩ := hrec
  obtain ⟨hSlaw, hGlaw, hSG⟩ := recovered_models a S G hS hG hrec
  rw [← hW] at hSlaw hGlaw hSG
  let M := VectorSupportSpec.signalObservationLaw ((archInputLaw a).map (modelSignal a))
    (jointNoiseLaw a)
  obtain ⟨hSae, hGae⟩ := recover_pair a S G hS hG hrec
  have hMs : Stationary M := stationary_pair _ hs
  have hMw : secondProcessMarginal M = W := (modelObserved_eq a).trans hW.symm
  have heS := noiseSignal_commute M hMs signal measurable_signal (fun _ => rfl) S hS hSae
  have heG := noiseSignal_commute M hMs _ (measurable_pi_iff.mpr fun h =>
    (measurable_pi_apply h).fst.inv.mul (measurable_pi_apply h).snd)
    (fun _ => rfl) G hG hGae
  rw [hMw] at heS heG
  let π := projectWord B
  let C := tagWord B (torusSection B) (canonicalTorusSection B)
  let w (x : ProfiniteInt × ℝ × Path (Torus s)) := π x.2.2
  have hπ := LatticeLiftSpec.measurable_projectWord B
  have hC := measurable_tagWord B (canonicalTorusSection B)
  have hw : Measurable w := hπ.comp measurableJointWord
  have hwlaw : (μ : Measure _).map w = (W : Measure _) := by
    change _ = ((μ : Measure (ProfiniteInt × ℝ × Path (Torus s))).map (fun x => x.2.2)).map π
    exact (Measure.map_map hπ measurableJointWord).symm
  rw [← hwlaw] at heS heG hSG
  have heS' := ae_of_ae_map hw.aemeasurable heS
  have heG' := ae_of_ae_map hw.aemeasurable heG
  have hSG' := ae_of_ae_map hw.aemeasurable hSG
  let A := markedBackground (S ∘ π)
  let T (x : ProfiniteInt × ℝ × Path (Torus s)) := fun h => (G (w x) h, C x.2.2 h)
  let J (x : ProfiniteInt × ℝ × Path (Torus s)) := ShiftLimits.ProcessSpec.pairPaths (T x) (A x)
  have hA := measurable_markedBackground (hS.comp hπ)
  have hT : Measurable T := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp (hG.comp hw)).prodMk
      ((measurable_pi_apply h).comp (hC.comp measurableJointWord))
  have hJ : Measurable J := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp hT).prodMk ((measurable_pi_apply h).comp hA)
  have hAe : ∀ᵐ x ∂(μ : Measure _), A (markedShift x) = ShiftSpec.shift (A x) := by
    filter_upwards [heS'] with x hx
    funext h
    have hz' : translate h (translate 1 x.1) = translate (h + 1) x.1 := by
      simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ProfiniteInt)]
    exact Prod.ext (congrFun hx h) (Prod.ext hz' rfl)
  have hJe : ∀ᵐ x ∂(μ : Measure _), J (markedShift x) = ShiftSpec.shift (J x) := by
    filter_upwards [hAe, heG'] with x ha hg
    funext h
    exact Prod.ext (Prod.ext (congrFun hg h) rfl) (congrFun ha h)
  let Q := μ.map J
  have hQs := stationarity_from_marked μ hμ J hJ hJe
  have hQA : secondProcessMarginal Q = μ.map A := map_comp _ hJ measurable_sndPath
  have hAs := stationarity_from_marked μ hμ A hA hAe
  have hAz : EntropySpec.processEntropy (μ.map A) = 0 := by
    apply entropy_markedBackground μ hμ _ (hS.comp hπ) hAs
    rw [← map_comp _ hπ hS]
    change EntropySpec.processEntropy (W.map S) = 0
    rw [hSlaw]
    exact hz
  let κ := torusKernelHaar B
  let ν := jointNoiseLaw a
  let νP : Measure (Path (Torus (b + l))) := iid ν
  let κP : Measure (Path (torusKernel B)) := iid κ
  let AP : Measure (Path (Torus (b + l) × (ProfiniteInt × ℝ))) := μ.map A
  let gC (x : ProfiniteInt × ℝ × Path (Torus s)) := (w x, C x.2.2)
  have hgC : Measurable gC := hw.prodMk (hC.comp measurableJointWord)
  have hTC : (μ : Measure _).map gC = (W : Measure _).prod κP := by
    change (μ : Measure (ProfiniteInt × ℝ × Path (Torus s))).map
      ((fun x => (π x, C x)) ∘ (fun x => x.2.2)) = _
    rw [← Measure.map_map (hπ.prodMk hC) measurableJointWord]
    change (X : Measure _).map (fun x => (π x, C x)) = _
    have ht := torusLiftTagLaw B (canonicalTorusSection B) W
    have hXt : (X : Measure (Path (Torus s))) =
        (torusLiftLaw B W : Measure (Path (Torus s))) :=
      congrArg ProbabilityMeasure.toMeasure hX
    rw [hXt]
    exact ht
  have hQT : firstProcessMarginal Q = iid (ν.prod κ) := by
    rw [show firstProcessMarginal Q = μ.map T from map_comp _ hJ measurable_fstPath]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← iid_pairPaths]
    let F (p : Path (Torus (b + l)) × Path (torusKernel B)) :=
      ShiftLimits.ProcessSpec.pairPaths p.1 p.2
    have hF : Measurable F := measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd)
    let E := Prod.map G (id : Path (torusKernel B) → Path (torusKernel B))
    have hE : Measurable E := hG.prodMap measurable_id
    have hEprod : ((W : Measure _).prod κP).map E = νP.prod κP := by
      rw [← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id]
      exact congrArg (fun V : ProcessLaw (Torus (b + l)) =>
        (V : Measure (Path (Torus (b + l)))).prod κP) hGlaw
    change (μ : Measure _).map ((F ∘ E) ∘ gC) = (νP.prod κP).map F
    rw [← Measure.map_map (hF.comp hE) hgC, hTC, ← Measure.map_map hF hE, hEprod]
  have hprod := iidZeroEntropyJoining Q (ν.prod κ) (μ.map A) ⟨hQs, hQT, hQA⟩ hAz
  have hsplit : (μ : Measure _).map (fun x => (T x, A x)) =
      (iid (ν.prod κ) : Measure _).prod AP := by
    change (μ : Measure _).map ((fun x => (fstPath x, sndPath x)) ∘ J) = _
    rw [← Measure.map_map (measurable_fstPath.prodMk measurable_sndPath) hJ]
    exact hprod
  let split (p : Path (Torus (b + l) × torusKernel B) × Path (Torus (b + l) × (ProfiniteInt × ℝ))) :=
    ((p.2, fstPath p.1), sndPath p.1)
  have hsplitm : Measurable split :=
    (measurable_snd.prodMk (measurable_fstPath.comp measurable_fst)).prodMk
      (measurable_sndPath.comp measurable_fst)
  let AG (x : ProfiniteInt × ℝ × Path (Torus s)) := (A x, G (w x))
  let AGC (x : ProfiniteInt × ℝ × Path (Torus s)) := (AG x, C x.2.2)
  have hAG : Measurable AG := hA.prodMk (hG.comp hw)
  have hAGC : Measurable AGC := hAG.prodMk (hC.comp measurableJointWord)
  have hsplit' : (μ : Measure _).map AGC =
      (AP.prod νP).prod κP := by
    change (μ : Measure _).map (split ∘ (fun x => (T x, A x))) = _
    rw [← Measure.map_map hsplitm (hT.prodMk hA), hsplit, ← Measure.prod_swap,
      Measure.map_map hsplitm measurable_swap]
    let e : (Path (Torus (b + l) × (ProfiniteInt × ℝ)) × Path (Torus (b + l) × torusKernel B)) →
        Path (Torus (b + l) × (ProfiniteInt × ℝ)) ×
          (Path (Torus (b + l)) × Path (torusKernel B)) :=
      Prod.map id (fun p => (fstPath p, sndPath p))
    have hem : Measurable e := measurable_id.prodMap (measurable_fstPath.prodMk measurable_sndPath)
    have he : (AP.prod (iid (ν.prod κ) : Measure _)).map e = AP.prod (νP.prod κP) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_fstPath.prodMk measurable_sndPath),
        Measure.map_id]
      exact congrArg (Measure.prod AP)
        (infinitePi_split (fun _ : ℤ => (ν : Measure (Torus (b + l))))
          (fun _ : ℤ => (κ : Measure (torusKernel B))))
    change Measure.map (MeasurableEquiv.prodAssoc.symm ∘ e)
      (AP.prod (iid (ν.prod κ) : Measure _)) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hem, he]
    exact (measurePreserving_prodAssoc AP νP κP).symm.map_eq
  let R (p : Path (Torus (b + l) × (ProfiniteInt × ℝ)) × Path (Torus (b + l))) :=
    ((p.1 0).2.1, (p.1 0).2.2, fun h => (p.1 h).1 * p.2 h)
  have hR : Measurable R :=
    (((measurable_pi_apply 0).comp measurable_fst).snd.fst).prodMk
      ((((measurable_pi_apply 0).comp measurable_fst).snd.snd).prodMk
        (measurable_pi_iff.mpr fun h =>
          ((measurable_pi_apply h).comp measurable_fst).fst.mul
            ((measurable_pi_apply h).comp measurable_snd)))
  have hRae : R ∘ AG =ᵐ[(μ : Measure _)] projectMarked B := by
    filter_upwards [hSG'] with x hx
    refine Prod.ext ?_ (Prod.ext rfl hx)
    change translate 0 x.1 = x.1
    simp [ResidueSpec.translate, ResidueSpec.diagonal]
  have hRW : (AP.prod νP).map R =
      (jointProjectedMarkedLaw a : Measure _) := by
    have he := congrArg (Measure.map Prod.fst) hsplit'
    rw [Measure.map_map measurable_fst hAGC] at he
    change (μ : Measure _).map AG = ((AP.prod νP).prod κP).fst at he
    rw [Measure.fst_prod] at he
    rw [← he, Measure.map_map hR hAG, Measure.map_congr hRae]
    exact congrArg ProbabilityMeasure.toMeasure hproj
  apply (lift_from_tags B μ ?_).trans
    (congrArg (liftJointMarked B) hproj)
  have he := congrArg (Measure.map (Prod.map R id)) hsplit'
  rw [Measure.map_map (hR.prodMap measurable_id) hAGC,
    ← Measure.map_prod_map _ _ hR measurable_id, Measure.map_id, hRW, ← hproj] at he
  have hc : (fun x : ProfiniteInt × ℝ × Path (Torus s) => (projectMarked B x, C x.2.2))
      =ᵐ[(μ : Measure _)] Prod.map R id ∘ AGC :=
    hRae.mono fun _ hx => Prod.ext hx.symm rfl
  exact (Measure.map_congr hc).trans he

private theorem marked_projected {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (f : Fin s → Phase) (N : ℕ → Positive)
    (μ : MarkedLaw (Torus s)) (W : MarkedLaw (Torus m))
    (hm : IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => f i (n : ℕ))) N μ)
    (hW : IsMarkedShiftLimitAlong (fun _ => projectedRow f B) N W) :
    μ.map (projectMarked B) = W := by
  letI : BorelSpace (ℝ × Path (Torus m)) := Prod.borelSpace
  letI : BorelSpace (ProfiniteInt × ℝ × Path (Torus m)) := Prod.borelSpace
  apply tendsto_nhds_unique _ hW.2
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2
    (continuous_projectMarked B)
  convert ht using 1
  funext j
  rw [ProjectedWord.projectedRow_eq]
  exact (map_empirical _ _ (torusProjection B) (continuous_torusProjection B).measurable).symm

private theorem full_of_intrinsicBasis {s m : ℕ}
    (X : ProcessLaw (Torus s)) {L : Submodule ℤ (ExponentVector s)}
    (hL : L = characterLattice X) (B : Basis (Fin m) ℤ L) :
    characterLattice (projectedLaw B X) = ⊤ := by
  subst L
  exact projectedFullLattice X B

theorem jointNecessity : jointNecessityStatement := by
  intro s f N X hX
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let x := jointRow (fun i n => f i (n : ℕ))
  have hX' : IsShiftLimitAlong (fun _ => x) N X := by
    change IsShiftLimitAlong (fun _ => ShiftSpec.extend (fun n i => f i (n : ℕ))) N X at hX
    rw [show x = ShiftSpec.extend (fun n i => f i (n : ℕ)) from ComplexShiftLimits.jointExtension _]
    exact hX
  obtain ⟨σ, D, m, B, τ, hσ, hχ, hD⟩ := approximationForProjectedWord f N X hX
  obtain ⟨γ, b, l, a, hL, hγ, he, ha, hW⟩ :=
    projectedWord f B (N ∘ σ) τ (hX.1.comp hσ.tendsto_atTop) hχ hD
  let N' := (N ∘ σ) ∘ γ
  obtain ⟨μ, ι, hι, hμ⟩ := marked_subsequence x N' hW.1
  have hcut := (hσ.comp hγ).comp hι
  have hXO : μ.map (fun p => p.2.2) = X := observed_marked hμ
    ⟨hμ.1, hX'.2.comp hcut.tendsto_atTop⟩
  have hp := marked_projected a.basis f (N' ∘ ι) μ (jointProjectedMarkedLaw a) hμ
    ⟨hμ.1, hW.2.comp hι.tendsto_atTop⟩
  have hWP : (jointProjectedMarkedLaw a).map (fun z => z.2.2) = projectedLaw a.basis X := by
    rw [← hp, ← hXO]
    change (μ.map (projectMarked a.basis)).map (fun z => z.2.2) =
      (μ.map (fun z => z.2.2)).map (projectWord a.basis)
    rw [map_comp _ (continuous_projectMarked a.basis).measurable measurableJointWord,
      map_comp _ measurableJointWord (LatticeLiftSpec.measurable_projectWord a.basis)]
    rfl
  have hWF : characterLattice ((jointProjectedMarkedLaw a).map (fun z => z.2.2)) = ⊤ := by
    rw [hWP]
    exact full_of_intrinsicBasis X hL a.basis
  obtain ⟨hs, hz⟩ := stationary_modelSignal f a N' _ hW.1 he
  have hn := modelNoiseNormalized a hs hz hWF
  have hρ := embeddedNoise_stabilizer a hn
  have hrec := recover_model a hs hz hn
  have hLift : X = torusLiftLaw a.basis (projectedLaw a.basis X) :=
    torusLawReconstruction a.basis X hL.ge
  have hμstat := BackgroundJoining.markedStationary _ _ μ hμ
  have hμeq := marked_limit_lift a μ hμstat hp (by rwa [hXO]) hs hz hrec
  obtain ⟨_, _, _, _, _, hcentre, _, _⟩ := he
  refine ⟨(σ ∘ γ) ∘ ι, b, l, a, hcut, hL, ⟨ha, hρ⟩, ?_, hrec,
    hcentre.comp hι.tendsto_atTop, ?_⟩
  · rw [← hXO, hμeq]
    rfl
  · change IsMarkedShiftLimitAlong (fun _ => x) (N' ∘ ι) (jointModelMarkedLaw a)
    rw [← hμeq]
    exact hμ

end
end ComplexShiftLimits
