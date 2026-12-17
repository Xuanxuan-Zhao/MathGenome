import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Path Positive)
open ShiftLimits.ProcessSpec (ProcessLaw circleHaar secondProcessMarginal)
open ResidueSpec RadialSpec ComplexModelSpec ComplexAsMaskSpec
open EntropySpec (processEntropy)
open PredictionSpec (Prediction RootedPrediction ZeroPrediction)

open private measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private productRecovery from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem scale_eq {M : ResidueMask} {B a ℓ D}
    (hM : RepresentsRadialMask M B a ℓ D) (z : ProfiniteInt) (h : ℤ) :
    PredictionSpec.scale B a ℓ z h = scaleMasked M h z := by
  funext u
  simp only [PredictionSpec.scale, AbstractMaskSpec.scaleMasked, hM.1]

private theorem haarK_eq {M : ResidueMask} {B a ℓ D}
    (hM : RepresentsRadialMask M B a ℓ D) :
    PredictionSpec.haarK B a ℓ = MaskPredictionSpec.haarK M := by
  funext x h
  apply Subtype.ext
  change (circleHaar : Measure Circle).map
      (PredictionSpec.scale B a ℓ (x 0).1 h) = haarMaskSiteKernel M h (x 0).1
  rw [scale_eq hM, haarMaskSiteKernelApply]

private theorem rootedK_eq {M : ResidueMask} {B a ℓ χ w}
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w)) (r : Positive) (ρ : MaskNoise) :
    PredictionSpec.rootedK B a ℓ χ w r ρ.val = MaskPredictionSpec.rootedK M r ρ := by
  change AbstractMaskSpec.MaskNoise at ρ
  funext x h
  let z := (x 0).1.1
  let p : Path Circle := fun j => (x j).1.2
  apply Subtype.ext
  change (NoiseSpec.liftLaw r
      (NoiseSpec.rotateLaw (localFactorPath χ w z h * p h) ρ.val) : Measure Circle).map
      (PredictionSpec.scale B a ℓ z h) = maskSiteKernel M r ρ h (z, p)
  rw [scale_eq hM, maskSiteKernelApply]
  by_cases hl : 0 < M.radius (translate h z)
  · have hp : AbstractMaskSpec.maskPhase M (ResidueSpec.translate h z) =
        localFactorPath χ w z h := by
      simp only [AbstractMaskSpec.maskPhase, dite_eq_left hl]
      exact hM.2 _ hl
    simp only [hp]
  · have hz : M.radius (translate h z) = 0 := le_antisymm (le_of_not_gt hl) bot_le
    have hs : scaleMasked M h z = fun _ => 0 := by
      funext u
      simp [AbstractMaskSpec.scaleMasked, hz]
    simp [hs, Measure.map_const]

private theorem rootedPrediction {B a ℓ χ w} (ha : AdmissibleRadial B a)
    (r : Positive) (ρ : MaskNoise) (m : TopLawSpec.PhaseModel) (ν : ProcessLaw ℂ)
    (hobs : (radialLiftJoint B a ℓ χ w r ρ.val m).map (fun x => x.2.2) =
      (ν : Measure (Path ℂ))) :
    RootedPrediction B a ℓ χ w r ρ.val m ν := by
  obtain ⟨M, hM⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
  let Q := maskJointLaw M r ρ m.degree (complexTopLaw m)
  let ξ := maskLaw M r ρ m.degree (complexTopLaw m)
  have hQ : radialLiftJoint B a ℓ χ w r ρ.val m = (Q : Measure _) :=
    (radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1 m
  have he : ν = ξ := by
    apply Subtype.ext
    change (ν : Measure (Path ℂ)) = (ξ : Measure (Path ℂ))
    rw [← hobs, hQ]
    change (Q : Measure (Circle × AbstractMaskSpec.MaskBackground × Path ℂ)).map
      (Prod.snd ∘ Prod.snd) = (ξ : Measure (Path ℂ))
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact maskJointLaw_observed M r ρ m.degree (complexTopLaw m)
  obtain ⟨hC, hE, h0⟩ := MaskPrediction.rooted M r ρ m.degree (complexTopLaw m)
  change MaskPredictionSpec.Conclusions (Q.map (MaskPredictionSpec.rootedPath ∘ Prod.snd))
    (MaskPredictionSpec.rootedK M r ρ) ξ at hC
  refine ⟨⟨Q.map (MaskPredictionSpec.rootedPath ∘ Prod.snd), ?_, ?_⟩, ?_, ?_⟩
  · rw [hQ]
    rfl
  · rwa [he, rootedK_eq hM r ρ]
  · rw [he, hE, MaskPredictionSpec.rootedEntropy]
    have hδ := (liveMask M B a ℓ (localFactor χ w) ha hM).1
    rw [← hδ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [he]
    exact h0

private theorem zeroPrediction : ZeroPrediction := by
  let base : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  let κ := Kernel.const Unit (Measure.dirac (0 : Path ℂ))
  let site (_ : ℤ) := Kernel.const Unit (Measure.dirac (0 : ℂ))
  let b (_ : Unit) (_ : ℤ) : Unit := ()
  have hb : Measurable b := measurable_const
  have hc : base.map b = base.map (fun u (_ : ℤ) => u) := rfl
  have hz : processEntropy (base.map b) = 0 := by
    rw [hc]
    exact constantPathEntropyZero base
  have hprod (u : Unit) : κ u = Measure.infinitePi (fun h => site h u) := by
    have h := Measure.infinitePi_map_pi (fun _ : ℤ => Measure.dirac (0 : ℂ))
      (f := fun _ _ => (0 : ℂ)) (fun _ => measurable_const)
    change (Measure.infinitePi (fun _ : ℤ => Measure.dirac (0 : ℂ))).map
      (fun _ => (0 : Path ℂ)) = _ at h
    simpa only [κ, site, Kernel.const_apply, Measure.map_const, measure_univ, one_smul] using h
  let Q : ProbabilityMeasure (Unit × Path ℂ) := ⟨(base : Measure Unit) ⊗ₘ κ, inferInstance⟩
  have hQ : (Q : Measure _) = Measure.dirac ((), (0 : Path ℂ)) := by
    change Measure.dirac () ⊗ₘ Kernel.const Unit (Measure.dirac (0 : Path ℂ)) = _
    rw [Measure.compProd_const, Measure.dirac_prod_dirac]
  have hs : MeasurePreserving (Prod.map (id : Unit → Unit) (ShiftSpec.shift : Path ℂ → Path ℂ))
      (Q : Measure (Unit × Path ℂ)) (Q : Measure (Unit × Path ℂ)) := by
    have hm : Measurable (Prod.map (id : Unit → Unit) (ShiftSpec.shift : Path ℂ → Path ℂ)) :=
      measurable_id.prodMap ShiftLimits.measurable_shift
    refine ⟨hm, ?_⟩
    rw [hQ, Measure.map_dirac' hm]
    rfl
  let f (x : Unit × Path ℂ) := ShiftLimits.ProcessSpec.pairPaths (b x.1) x.2
  let μ : ProcessLaw (Unit × ℂ) :=
    ⟨Measure.dirac (fun _ : ℤ => ((), (0 : ℂ))), inferInstance⟩
  have hf : Measurable f := Measurable.of_eval fun i =>
    measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hμ : Q.map f = μ := by
    apply Subtype.ext
    change (Q : Measure _).map f = _
    rw [hQ, Measure.map_dirac' hf]
    rfl
  let K (_ : Path (Unit × ℂ)) (_ : ℤ) : ProbabilityMeasure ℂ :=
    ⟨Measure.dirac 0, inferInstance⟩
  have hR : EntropySpec.RecoveryHypotheses (Q.map f) K :=
    productRecovery base κ site b (fun _ => ()) hb measurable_const
      (fun _ => Subsingleton.elim _ _) hprod hz id (fun _ => rfl) (fun _ _ => rfl) hs
  rw [hμ] at hR
  have hν : secondProcessMarginal μ = ComplexModelSpec.complexModelLaw .zero := by
    apply Subtype.ext
    change (Measure.dirac (fun _ : ℤ => ((), (0 : ℂ)))).map
      (fun x i => (x i).2) = Measure.dirac (0 : Path ℂ)
    rw [Measure.map_dirac' (Measurable.of_eval fun i => (measurable_pi_apply i).snd)]
    rfl
  obtain ⟨hp, hfut, ht, hpin, hout, hpast, hent⟩ := Recovery.recovery μ K hR
  refine ⟨⟨hν, hp, hfut, ht, hpin, hout, hpast⟩, ?_⟩
  rw [← hν, hent]
  have h0 : EntropySpec.atomicEntropy (⟨Measure.dirac (0 : ℂ), inferInstance⟩ :
      ProbabilityMeasure ℂ) = 0 :=
    (AtomicEntropy.zeroIffDirac _).2 ⟨0, rfl⟩
  simp [K, h0]

theorem prediction : Prediction := by
  intro m hm
  cases m with
  | zero => exact zeroPrediction
  | nonzero B a ℓ phase =>
    have ha : AdmissibleRadial B a := hm.1
    cases phase with
    | haar =>
      obtain ⟨M, hM⟩ := complexMask B a ℓ (fun _ => 1) ha measurable_const
      obtain ⟨hj, hobs⟩ := haarMaskIntegration M B a ℓ (fun _ => 1) hM
      have he : ComplexModelSpec.complexModelLaw (.nonzero B a ℓ .haar) =
          AbstractMaskSpec.haarMaskLaw M := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [← hobs, hj]
        exact haarMaskJointLaw_observed M
      obtain ⟨hC, hE⟩ := MaskPrediction.haar M
      refine ⟨?_, (liveMask M B a ℓ (fun _ => 1) ha hM).2.1, ?_⟩
      · rwa [hj, haarK_eq hM, he]
      · rwa [he]
    | fixed r χ w t η =>
      let ρ : MaskNoise := ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩
      exact rootedPrediction ha r ρ (.fixed t η) _
        ((complexMaskObservation B a ℓ χ w r).1 t η)
    | moving r χ w d β ρ =>
      let σ : MaskNoise := ⟨ρ, hm.2.1.2.2⟩
      exact rootedPrediction ha r σ (.moving d β) _
        ((complexMaskObservation B a ℓ χ w r).2 d β ρ)

end
end ComplexShiftLimits
