import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilteredEntropy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilteredSignLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPredictionLaw
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Function
open scoped ENNReal Topology BigOperators
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.FilteredEntropy

open FilteredEntropySpec ResidueSpecs FilteredSignLawSpec AmplitudeProductSpec
open ArithmeticShiftLaws.AmplitudeProduct (measurableAmplitude amplitudeProduct survivalProbability)
open ArithmeticShiftLaws.ResidueLimits (uniformResidues)


noncomputable section

open private measurable_sign from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilteredSignLaw
open private probMap_comp preserving_probMap stationary_of_sample stationary_map measurable_pairPaths
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private blockSampleIdentity
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPredictionLaw
open private observed_all transportLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private conditionalLaw_eval ae_of_map measurableSet_pathKernelEq from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private observedCongr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem signs_ae : ∀ᵐ e ∂signMeasure, e = -1 ∨ e = 1 := by
  rw [signMeasure, ae_map_iff measurable_sign.aemeasurable]
  · exact ae_of_all _ fun x => by
      by_cases hx : x < 0 <;> simp [sign, hx]
  · exact (measurableSet_singleton (-1 : ℂ)).union (measurableSet_singleton 1)

private theorem signMeasure_eq : signMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℂ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℂ) := by
  ext s hs
  have he : s =ᵐ[signMeasure] (s ∩ ({1} ∪ {-1} : Set ℂ)) := by
    filter_upwards [signs_ae] with e he
    rcases he with rfl | rfl <;> simp
  rw [measure_congr he, inter_union_distrib_left, measure_union]
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hs]
    obtain ⟨hn, hp⟩ := (fairSign : fairSignStatement)
    by_cases h₁ : (1 : ℂ) ∈ s <;> by_cases h₂ : (-1 : ℂ) ∈ s <;>
      simp [h₁, h₂, hn, hp, div_eq_mul_inv, add_comm, smul_eq_mul]
  · exact disjoint_left.mpr (by
      intro x hx hy
      have h₁ : x = (1 : ℂ) := hx.2
      have h₂ : x = (-1 : ℂ) := hy.2
      norm_num [h₁] at h₂)
  · exact hs.inter (measurableSet_singleton _)

private theorem amplitudeMeasure (a : ℂ) : (signAtAmplitude a : Measure ℂ) =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-a) := by
  change signMeasure.map (fun e => a * e) = _
  have hm : Measurable (fun e => a * e) := measurable_const.mul measurable_id
  rw [signMeasure_eq, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm _, Measure.map_dirac' hm _]
  simp
  all_goals exact hm.aemeasurable

private theorem measurableAmplitudeLaw : Measurable signAtAmplitude := by
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun a : ℂ => (signAtAmplitude a : Measure ℂ) s)
  simp_rw [amplitudeMeasure, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul]
  exact (measurable_const.mul (measurable_const.indicator hs)).add
    (measurable_const.mul ((measurable_const.indicator hs).comp measurable_neg))

private theorem mapSquare (a : ℂ) :
    Measure.map (fun z : ℂ => z ^ 2) (signAtAmplitude a : Measure ℂ) = Measure.dirac (a ^ 2) := by
  have hm : Measurable (fun z : ℂ => z ^ 2) := measurable_id.pow_const 2
  rw [amplitudeMeasure, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm _, Measure.map_dirac' hm _, neg_sq, ← add_smul]
  simp only [← one_div, ENNReal.add_halves, one_smul]
  all_goals exact hm.aemeasurable

theorem fairAmplitude : fairAmplitudeStatement := by
  refine ⟨amplitudeMeasure, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply injective_dirac
    change Measure.dirac (a ^ 2) = Measure.dirac (b ^ 2)
    rw [← mapSquare a, ← mapSquare b, h]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · rfl
    · apply Subtype.ext
      simp [amplitudeMeasure, add_comm]

private theorem atomicAmplitude (a : ℂ) :
    atomicEntropy (signAtAmplitude a) = if a = 0 then 0 else 1 := by
  classical
  unfold atomicEntropy
  by_cases ha : a = 0
  · subst a
    have hm : (signAtAmplitude 0 : Measure ℂ) = Measure.dirac 0 := by
      rw [amplitudeMeasure, neg_zero, ← add_smul]
      simp only [← one_div, ENNReal.add_halves, one_smul]
    rw [ite_eq_left rfl, hm, lintegral_dirac, pointInformation, hm]
    simp
  · rw [ite_eq_right ha, amplitudeMeasure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    have hne : a ≠ -a := by
      intro h
      apply ha
      linear_combination h / 2
    have hmass (b : ℂ) (hb : b = a ∨ b = -a) :
        (signAtAmplitude a : Measure ℂ) {b} = 2⁻¹ := by
      rcases hb with rfl | rfl <;>
        simp [amplitudeMeasure, hne, hne.symm, smul_eq_mul]
    have hinfo (b : ℂ) (hb : b = a ∨ b = -a) : pointInformation (signAtAmplitude a) b = 1 := by
      rw [pointInformation, hmass b hb, ite_eq_right (by norm_num), ENNReal.toReal_inv]
      simp [Real.logb_inv]
    rw [hinfo _ (Or.inl rfl), hinfo _ (Or.inr rfl)]
    simpa only [smul_eq_mul, mul_one, one_div] using ENNReal.add_halves (1 : ℝ≥0∞)


private def residuePath (z : profiniteIntValue) (h : ℤ) := translateValue h z

private def residueLaw : ProcessLaw profiniteIntValue :=
  ProbabilityMeasure.map (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) residuePath

private def signLaw : ProcessLaw ℂ := iid ⟨signMeasure, inferInstance⟩

private def inputs (s : Source) : Path profiniteIntValue × Path ℂ := (background s, s.2)

private theorem measurableResiduePath : Measurable residuePath :=
  measurable_pi_iff.mpr fun _ => measurable_id.add_const _

private theorem backgroundMeasurable : Measurable background :=
  measurableResiduePath.comp (measurable_fst.comp measurable_fst)

private theorem observationMeasurable (J : ℕ → ℂ) : Measurable (observation J) :=
  measurable_pi_iff.mpr fun h =>
    (measurableAmplitude J |>.comp ((measurable_pi_apply h).comp backgroundMeasurable)).mul
      ((measurable_pi_apply h).comp measurable_snd)

private theorem mapResidue : Measure.map (fun s : Source => s.1.1)
    (signSource : Measure Source) = haarValue := by
  have : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  change Measure.map (Prod.fst ∘ Prod.fst)
    ((haarValue.prod positionMeasureValue).prod (signLaw : Measure (Path ℂ))) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private def inputLaw : ProbabilityMeasure (Path profiniteIntValue × Path ℂ) :=
  ⟨(residueLaw : Measure _).prod (signLaw : Measure (Path ℂ)), inferInstance⟩

private theorem inputsMeasurable : Measurable inputs :=
  backgroundMeasurable.prodMk measurable_snd

private theorem mapInputs : signSource.map inputs = inputLaw := by
  apply Subtype.ext
  change Measure.map (Prod.map (residuePath ∘ Prod.fst) id)
    ((haarValue.prod positionMeasureValue).prod (signLaw : Measure (Path ℂ))) = _
  have : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  rw [← Measure.map_prod_map _ _ (measurableResiduePath.comp measurable_fst) measurable_id,
    Measure.map_id, ← Measure.map_map measurableResiduePath measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]
  rfl

private def sample (J : ℕ → ℂ) (p : Path profiniteIntValue × Path ℂ) :
    Path (profiniteIntValue × ℂ) :=
  fun h => (p.1 h, amplitude J (p.1 h) * p.2 h)

private theorem sampleMeasurable (J : ℕ → ℂ) : Measurable (sample J) := by
  apply measurable_pi_iff.mpr
  intro h
  have h₁ := (measurable_pi_apply h : Measurable (fun x : Path profiniteIntValue => x h)).comp
    (measurable_fst : Measurable (Prod.fst : Path profiniteIntValue × Path ℂ → _))
  exact h₁.prodMk (((measurableAmplitude J).comp h₁).mul
    ((measurable_pi_apply h).comp measurable_snd))

private theorem jointStationary (J : ℕ → ℂ) :
    Stationary (signSource.map (fun s => pairPaths (background s) (observation J s))) := by
  change Stationary (signSource.map (sample J ∘ inputs))
  rw [← probMap_comp signSource inputsMeasurable (sampleMeasurable J), mapInputs]
  have hres : Stationary residueLaw := (EntropyRates.residueRateZero).1
  have hsign : Stationary signLaw := ShiftLimits.stationary_iid _
  exact stationary_of_sample
    (((ShiftLimits.stationary_iff_measurePreserving _).mp hres).prod
      ((ShiftLimits.stationary_iff_measurePreserving _).mp hsign))
    (sampleMeasurable J) (ae_of_all _ fun _ => rfl)

private theorem backgroundZero : processEntropy (signSource.map background) = 0 := by
  change processEntropy (signSource.map (residuePath ∘ fun s => s.1.1)) = _
  have hm : Measurable (fun s : Source => s.1.1) := measurable_fst.comp measurable_fst
  rw [← probMap_comp signSource hm measurableResiduePath]
  have hres : signSource.map (fun s => s.1.1) =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) :=
    Subtype.ext mapResidue
  rw [hres]
  exact (EntropyRates.residueRateZero).2

private def block (J : ℕ → ℂ) (I : Finset ℤ) (w : Path profiniteIntValue) :
    ProbabilityMeasure (I → ℂ) :=
  finiteKernelProduct (fun x h => signAtAmplitude (amplitude J (x h))) I w

private theorem mapBlock (J : ℕ → ℂ) (I : Finset ℤ) (w : Path profiniteIntValue) :
    Measure.map (fun e : Path ℂ => fun i : I => (sample J (w,e) i).2)
      (signLaw : Measure (Path ℂ)) = (block J I w : Measure _) := by
  let g (e : I → ℂ) (i : I) := amplitude J (w i) * e i
  change Measure.map (g ∘ (I.restrict : Path ℂ → (I → ℂ)))
    (Measure.infinitePi (fun _ : ℤ => signMeasure)) = _
  have hg : Measurable g := measurable_pi_iff.mpr fun i =>
    measurable_const.mul (measurable_pi_apply i)
  rw [← Measure.map_map hg (Finset.measurable_restrict I), Measure.infinitePi_map_restrict]
  exact Measure.pi_map_pi (fun i => (measurable_const.mul measurable_id).aemeasurable)

private theorem blockMeasurable (J : ℕ → ℂ) (I : Finset ℤ) : Measurable (block J I) := by
  let f (p : Path profiniteIntValue × Path ℂ) (i : I) := (sample J p i).2
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    measurable_snd.comp ((measurable_pi_apply (i : ℤ)).comp (sampleMeasurable J))
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he (w : Path profiniteIntValue) : (block J I w : Measure _) s =
      (signLaw : Measure (Path ℂ)) ((fun e => f (w,e)) ⁻¹' s) := by
    rw [← mapBlock]
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  change Measurable (fun w : Path profiniteIntValue => (block J I w : Measure (I → ℂ)) s)
  simp_rw [he]
  exact measurable_measure_prodMk_left (ν := (signLaw : Measure (Path ℂ))) (hf hs)

private theorem conditionalProduct (J : ℕ → ℂ) :
    RecoveryBridgeSpecs.RealizationProduct (signSource : Measure Source)
      background (observation J) (residueKernel J) := by
  have hblock (I : Finset ℤ) :
      IsConditionalLaw (signSource : Measure Source)
        (observedField (signSource : Measure Source) background univ)
        (fun s (i : I) => observation J s i) (finiteKernelProduct (residueKernel J) I) := by
    have hl := blockSampleIdentity residueLaw signLaw (sample J) (sampleMeasurable J)
      (fun _ _ => rfl) I (block J I) (blockMeasurable J I) (mapBlock J I)
    have hmp : MeasurePreserving (sample J ∘ inputs) (signSource : Measure Source)
        (Measure.map (sample J) (inputLaw : Measure _)) := by
      refine ⟨(sampleMeasurable J).comp inputsMeasurable, ?_⟩
      rw [← Measure.map_map (sampleMeasurable J) inputsMeasurable]
      exact congrArg (Measure.map (sample J)) (congrArg ProbabilityMeasure.toMeasure mapInputs)
    have hB : Measurable (fun (x : Path (profiniteIntValue × ℂ)) (i : ℤ) => (x i).1) :=
      measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
    have hY : Measurable (fun (x : Path (profiniteIntValue × ℂ)) (i : I) => (x i).2) :=
      measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply (i : ℤ))
    exact (transportLaw hmp hB hY hl.1).mpr hl
  exact ⟨fun i => conditionalLaw_eval i (hblock {i}), hblock⟩


private theorem sourceSigns : ∀ᵐ s ∂(signSource : Measure Source), ∀ h : ℤ, s.2 h = -1 ∨ s.2 h = 1 := by
  rw [ae_all_iff]
  intro h
  have hm : MeasurePreserving (fun s : Source => s.2 h) (signSource : Measure Source) signMeasure := by
    refine ⟨(measurable_pi_apply h).comp measurable_snd, ?_⟩
    change Measure.map (Function.eval h ∘ Prod.snd)
      ((residuePositionLawValue : Measure (profiniteIntValue × ℝ)).prod (signLaw : Measure (Path ℂ))) = _
    rw [← Measure.map_map (measurable_pi_apply h) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi (fun _ : ℤ => signMeasure) h).map_eq
  exact hm.quasiMeasurePreserving.ae signs_ae

private theorem squaresOfObservation (J : ℕ → ℂ) :
    ∀ᵐ s ∂(signSource : Measure Source), ∀ h,
      squares (observation J s) h = amplitude J (background s h) ^ 2 := by
  filter_upwards [sourceSigns] with s hs h
  rcases hs h with he | he <;> simp [squares, observation, he]

private def observedLaws (x : Path ℂ) (h : ℤ) := signAtAmplitude (x h)

private theorem measurableObservedLaws : Measurable observedLaws :=
  measurable_pi_iff.mpr fun h => measurableAmplitudeLaw.comp (measurable_pi_apply h)

private theorem observedSquareField (Q : Measure (Path ℂ)) :
    kernelField Q observedLaws = observedField Q squares univ := by
  rw [show kernelField Q observedLaws = observedField Q observedLaws univ from rfl,
    observed_all, observed_all]
  congr 1
  apply le_antisymm
  · let root (w : ℂ) := w ^ ((1 / 2 : ℂ))
    have hroot : Measurable root := by
      unfold root
      simp only [Complex.cpow_def]
      exact Measurable.ite (measurableSet_singleton _) (by fun_prop)
        (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const _))
    have hsquare (w : ℂ) : root w ^ 2 = w := by
      dsimp only [root]
      rw [← Complex.cpow_mul_nat]
      norm_num
    have hm : Measurable[MeasurableSpace.comap squares inferInstance] squares :=
      measurable_iff_comap_le.mpr le_rfl
    apply measurable_iff_comap_le.mp
    apply (@measurable_pi_iff _ ℤ _ (MeasurableSpace.comap squares inferInstance) _ _).mpr
    intro h
    have he (x : Path ℂ) :
        observedLaws x h = signAtAmplitude (root (squares x h)) :=
      fairAmplitude.2 _ _ |>.mpr (hsquare (squares x h)).symm
    simp_rw [he]
    exact measurableAmplitudeLaw.comp (hroot.comp ((measurable_pi_apply h).comp hm))
  · have hm : Measurable[MeasurableSpace.comap observedLaws inferInstance] observedLaws :=
      measurable_iff_comap_le.mpr le_rfl
    apply measurable_iff_comap_le.mp
    apply (@measurable_pi_iff _ ℤ _ (MeasurableSpace.comap observedLaws inferInstance) _ _).mpr
    intro h s hs
    have hev := (Measure.measurable_coe ((measurable_id.pow_const (2 : ℕ) :
      Measurable (fun z : ℂ => z ^ 2)) hs)).comp (((measurable_pi_apply h).comp hm).subtype_val)
    convert hev (measurableSet_singleton (1 : ℝ≥0∞)) using 1
    ext x
    change x h ^ 2 ∈ s ↔ (observedLaws x h : Measure ℂ) ((fun z : ℂ => z ^ 2) ⁻¹' s) = 1
    rw [← Measure.map_apply (f := fun z : ℂ => z ^ 2) (measurable_id.pow_const 2) hs, observedLaws, mapSquare,
      Measure.dirac_apply' _ hs]
    by_cases hx : x h ^ 2 ∈ s <;> simp [hx]

private theorem markedProjection (J : ℕ → ℂ) (hJ : CoreSpec.IsMultiplicative J)
    (ht : TailCriteriaSpec.PrimeTailCriterion J) :
    Tendsto (fun j => (filteredLaw J (cutoff j)).map (fun x => x.2.2)) atTop (𝓝 (law J)) := by
  have hm : Continuous (fun x : Marked (Path ℂ) => x.2.2) := continuous_snd.comp continuous_snd
  have hl := (ProbabilityMeasure.continuous_map hm).continuousAt.tendsto.comp
    (filteredSignConvergence J hJ ht)
  have htarget : (filteredTarget J).map (fun x => x.2.2) = law J := by
    let f (s : Source) : Marked (Path ℂ) := (s.1.1, s.1.2, observation J s)
    have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (observationMeasurable J))
    exact probMap_comp signSource hf hm.measurable
  rw [← htarget]
  exact hl

private theorem entropyIntegral (J : ℕ → ℂ) :
    (∫⁻ s, atomicEntropy (residueKernel J s 0) ∂(signSource : Measure Source).completion) =
      ENNReal.ofReal (haarValue.real {z | amplitude J z ≠ 0}) := by
  let E := {z : profiniteIntValue | amplitude J z ≠ 0}
  have hE : MeasurableSet E := ((measurableAmplitude J) (measurableSet_singleton 0)).compl
  let f (s : Source) := s.1.1
  have hf : Measurable f := measurable_fst.comp measurable_fst
  have hfc : @Measurable (NullMeasurableSpace Source (signSource : Measure Source))
      profiniteIntValue _ _ f := fun _ hs => (hf hs).nullMeasurableSet
  have h0 (s : Source) : background s 0 = f s := by simp [background, translateValue, diagonalValue, f]
  have he (s : Source) : atomicEntropy (residueKernel J s 0) = E.indicator (fun _ => (1 : ℝ≥0∞)) (f s) := by
    rw [residueKernel, atomicAmplitude, h0]
    by_cases ha : amplitude J (f s) = 0 <;> simp [E, ha]
  calc
    _ = ∫⁻ s, E.indicator (fun _ => (1 : ℝ≥0∞)) (f s) ∂(signSource : Measure Source).completion :=
      lintegral_congr he
    _ = _ := by
      rw [← lintegral_map (measurable_const.indicator hE) hfc, map_completion _ hf]
      change (∫⁻ z, E.indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂Measure.map (fun s : Source => s.1.1) (signSource : Measure Source)) = _
      rw [mapResidue, lintegral_indicator hE]
      simp [E, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem filteredEntropy : filteredEntropyStatement := by
  intro J hJ ht
  have hX := observationMeasurable J
  have hprod := conditionalProduct J
  obtain ⟨k, hk, hke, _, _, _, _, _, hent⟩ :=
    KernelRecovery.realizedRecovery signSource background (observation J)
      backgroundMeasurable hX (jointStationary J) backgroundZero (residueKernel J) hprod
  have hke' : k =ᵐ[(law J : Measure (Path ℂ))] observedLaws := by
    apply ae_of_map (preserving_probMap signSource hX)
    · exact measurableSet_pathKernelEq hk.2.1 measurableObservedLaws
    · filter_upwards [hke, squaresOfObservation J] with s hks hsq
      funext h
      change (k ∘ observation J) s h = _
      rw [← congrFun hks h]
      exact fairAmplitude.2 _ _ |>.mpr (hsq h).symm
  have hp : IsPinskerField (law J) inferInstance
      (observedField (law J : Measure (Path ℂ)) squares univ) := by
    rw [← observedSquareField]
    change IsPinskerField (law J) inferInstance (observedField (law J : Measure _) observedLaws univ)
    rw [← observedCongr hke']
    exact hk.1.2.2.2.2.1
  have hstat : Stationary (law J) := by
    have h := stationary_map (jointStationary J)
      (ShiftLimits.measurable_symbolCoding (measurable_snd : Measurable (Prod.snd : profiniteIntValue × ℂ → ℂ)))
      (ae_of_all _ fun _ => rfl)
    rwa [probMap_comp signSource (measurable_pairPaths backgroundMeasurable hX)
      (ShiftLimits.measurable_symbolCoding measurable_snd)] at h
  obtain ⟨hEuler, hpos⟩ := survivalProbability J hJ ht
  exact ⟨markedProjection J hJ ht, (amplitudeProduct J hJ ht).mono (fun _ hz => hz.1),
    hstat, hprod, hp, squaresOfObservation J, hent.trans (entropyIntegral J), hEuler, hpos⟩


private theorem parityMultiplicative (a : ℂ) : CoreSpec.IsMultiplicative (parityFilter a) := by
  refine ⟨by simp [parityFilter, CoreSpec.pointMass], ?_⟩
  intro m n hm hn hc
  by_cases hm1 : m = 1
  · subst m
    simp [parityFilter, CoreSpec.pointMass]
  by_cases hn1 : n = 1
  · subst n
    simp [parityFilter, CoreSpec.pointMass]
  have hmn : 4 ≤ m * n := Nat.mul_le_mul (by omega : 2 ≤ m) (by omega : 2 ≤ n)
  have hnot : ¬ (m = 2 ∧ n = 2) := by
    rintro ⟨rfl, rfl⟩
    norm_num [Nat.Coprime] at hc
  unfold parityFilter CoreSpec.pointMass
  rw [ite_eq_right (by omega : m * n ≠ 1), ite_eq_right (by omega : m * n ≠ 2), ite_eq_right hm1, ite_eq_right hn1]
  by_cases hm2 : m = 2
  · have hn2 : n ≠ 2 := fun h => hnot ⟨hm2, h⟩
    simp [hm2, hn2]
  · simp [hm2]

private theorem parityTail (a : ℂ) : TailCriteriaSpec.PrimeTailCriterion (parityFilter a) := by
  unfold TailCriteriaSpec.PrimeTailCriterion
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply summable_of_ne_finset_zero (s := {p₂})
  intro p hp
  have h₂ : p.val ≠ 2 := by
    intro he
    apply hp
    exact Finset.mem_singleton.mpr (Subtype.ext he)
  simp [parityFilter, CoreSpec.pointMass, h₂, p.property.ne_one]

private theorem parityAmplitude (a : ℂ) (z : profiniteIntValue) :
    amplitude (parityFilter a) z = if residueValue 2 z = 0 then 1 + a else 1 := by
  classical
  rw [amplitude, tsum_eq_sum (s := {1, 2})]
  · have h₂ : (2 : ℕ+) ≠ 1 := by decide
    have h₁ : (1 : ℕ+) ∉ ({2} : Finset ℕ+) := by decide
    simp only [Finset.sum_insert h₁, Finset.sum_singleton, divisorTerm]
    change (if residueValue 1 z = 0 then parityFilter a 1 else 0) +
      (if residueValue 2 z = 0 then parityFilter a 2 else 0) = _
    rw [Subsingleton.elim (residueValue 1 z) 0, ite_eq_left rfl]
    split <;> simp_all [parityFilter, CoreSpec.pointMass]
  · intro d hd
    have h₁ : d.val ≠ 1 := fun h => hd (by simp [show d = (1 : ℕ+) from Subtype.ext h])
    have h₂ : d.val ≠ 2 := fun h => hd (by simp [show d = (2 : ℕ+) from Subtype.ext h])
    simp [divisorTerm, parityFilter, CoreSpec.pointMass, h₁, h₂]

private theorem parityRate (a : ℂ) (ha : a = -1 ∨ a = 1) :
    processEntropy (law (parityFilter a)) = (if a = -1 then (1 / 2 : ℝ≥0∞) else 1) := by
  have hf := filteredEntropy (parityFilter a) (parityMultiplicative a) (parityTail a)
  rw [hf.2.2.2.2.2.2.1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hμ := ((uniformResidues.2.2 haarValue).mp rfl) 2 (0 : ZMod 2)
  rcases ha with rfl | rfl
  · have hE : {z | amplitude (parityFilter (-1)) z ≠ 0} =
        {z : profiniteIntValue | residueValue 2 z = 0}ᶜ := by
      ext z
      rw [mem_ofPred_eq, parityAmplitude]
      by_cases hz : residueValue 2 z = 0 <;> simp [hz]
    rw [ite_eq_left rfl, hE, measure_compl _ (measure_ne_top _ _), measure_univ, hμ]
    · simp [one_div]
    · exact (OrdinaryV89.ProfiniteInt.continuous_residue 2).measurable (measurableSet_singleton _)
  · have hE : {z | amplitude (parityFilter 1) z ≠ 0} = univ := by
      ext z
      rw [mem_ofPred_eq, parityAmplitude]
      split <;> norm_num
    rw [hE, measure_univ, ite_eq_right (by norm_num)]

theorem parityExamples : parityExamplesStatement := by
  intro a ha
  classical
  refine ⟨parityMultiplicative a, parityTail a, parityAmplitude a, parityRate a ha, ?_⟩
  let i : {i : ℤ | i < 0} := ⟨-1, by norm_num⟩
  let decode (x : Path ℂ) : ZMod 2 := if squares x (-1) = 1 then 0 else 1
  refine ⟨decode, ?_, ?_⟩
  · let past (x : Path ℂ) (j : {j : ℤ | j < 0}) := x j
    have hpast : Measurable[MeasurableSpace.comap past inferInstance] past :=
      measurable_iff_comap_le.mpr le_rfl
    have hm : Measurable[MeasurableSpace.comap past inferInstance] (fun x : Path ℂ => x (-1)) :=
      (measurable_pi_apply i).comp hpast
    exact Measurable.ite ((hm.pow_const 2) (measurableSet_singleton 1)) measurable_const measurable_const
  · filter_upwards [squaresOfObservation (parityFilter a)] with s hs
    have hr : residueValue 2 (background s (-1)) = residueValue 2 s.1.1 - 1 := by
      change residue 2 (translate (-1) s.1.1) = residue 2 s.1.1 - 1
      rw [residueTranslate 2 (-1) s.1.1]
      simp [sub_eq_add_neg]
    have hc : residueValue 2 s.1.1 = 0 ∨ residueValue 2 s.1.1 = 1 := by
      generalize residueValue 2 s.1.1 = r
      fin_cases r
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hzero : (0 : ZMod 2) - 1 ≠ 0 := by decide
    dsimp only [decode]
    rw [hs, parityAmplitude, hr]
    rcases ha with rfl | rfl <;> rcases hc with hc | hc <;> norm_num [hc, hzero]

end
end ArithmeticShiftLaws.FilteredEntropy
