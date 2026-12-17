import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SpectrumPrediction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Prediction
import Mathlib.Probability.Independence.InfinitePi
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MixingCriterion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.QuotientRotation
open Function MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.SpectrumPrediction

open QuotientRotationSpec MixingCriterionSpec SpectrumPredictionSpec

open private observed_all from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private conditionalLaw_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

local notation "R" => ResidueSpecs.profiniteIntValue

private theorem iid_iff_product {E : Type*} [MeasurableSpace E] (law : ProcessLaw E) :
    InvariantDataSpec.isIID law ↔ ∃ ν : ProbabilityMeasure E, law = iid ν := by
  let P : Measure (Path E) := law
  let X (i : ℤ) (x : Path E) := x i
  have hX : ∀ i, Measurable (X i) := measurable_pi_apply
  change (iIndepFun X P ∧ ∀ i, P.map (X i) = P.map (X 0)) ↔ _
  have hprod := iIndepFun_iff_map_fun_eq_infinitePi_map (P := P) hX
  change iIndepFun X P ↔ P.map id = Measure.infinitePi (fun i => P.map (X i)) at hprod
  rw [Measure.map_id] at hprod
  constructor
  · intro ⟨hIndep, hSame⟩
    refine ⟨law.map (X 0), ProbabilityMeasure.toMeasure_injective ?_⟩
    change P = Measure.infinitePi (fun _ : ℤ => ((law.map (X 0) : ProbabilityMeasure E) : Measure E))
    rw [ProbabilityMeasure.toMeasure_map law]
    exact (hprod.mp hIndep).trans (congrArg Measure.infinitePi (funext hSame))
  · rintro ⟨ν, rfl⟩
    have hSame (i : ℤ) :
        (iid ν : Measure (Path E)).map (X i) = (ν : Measure E) :=
      Measure.infinitePi_map_eval (fun _ : ℤ => (ν : Measure E)) i
    refine ⟨hprod.mpr ?_, fun i => (hSame i).trans (hSame 0).symm⟩
    change Measure.infinitePi (fun _ : ℤ => (ν : Measure E)) =
      Measure.infinitePi (fun i => (iid ν : Measure (Path E)).map (X i))
    rw [show (fun i => (iid ν : Measure (Path E)).map (X i)) =
      (fun _ : ℤ => (ν : Measure E)) from funext hSame]

private theorem residue_joint_sampling {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (k : R → ProbabilityMeasure E) (joint : ProbabilityMeasure (R × Path E))
    (h : ModelSpec.isResidueModelJoint k joint) :
    PredictionSpecs.IsResidueSampling joint Prod.fst Prod.snd k := by
  let P : Measure (R × Path E) := joint
  let B (x : R × Path E) (j : ℤ) := ResidueSpecs.translateValue j x.1
  let K (x : R × Path E) (j : ℤ) := k (B x j)
  change MeasurePreserving Prod.fst P ResidueSpecs.haarValue ∧ Measurable Prod.snd ∧
    Measurable k ∧ RecoveryBridgeSpecs.RealizationProduct P B Prod.snd K
  refine ⟨⟨measurable_fst, h.2.1⟩, measurable_snd, h.1, ?_⟩
  have hField : observedField P B Set.univ =
      completedField P (MeasurableSpace.comap Prod.fst inferInstance) := by
    -- The residue path contains the original draw at site zero.
    rw [observed_all]
    congr 1
    apply le_antisymm
    · exact ((measurable_pi_iff.mpr (fun j => measurable_id.add measurable_const) :
        Measurable (fun z : R => fun j : ℤ => ResidueSpecs.translateValue j z)).comp
          (comap_measurable Prod.fst)).comap_le
    · have hrecover (x : R × Path E) : B x 0 = x.1 := by
        simp [B, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
      have hm := (measurable_pi_apply (0 : ℤ)).comp (comap_measurable B)
      exact (show Measurable[MeasurableSpace.comap B inferInstance]
        (Prod.fst : R × Path E → R) from (funext hrecover) ▸ hm).comap_le
  unfold RecoveryBridgeSpecs.RealizationProduct
  rw [hField]
  refine ⟨?_, h.2.2⟩
  intro i
  -- Evaluate the conditional product on the singleton block.
  let J : Finset ℤ := {i}
  let j : J := ⟨i, Finset.mem_singleton_self i⟩
  have hsite := conditionalLaw_map (h.2.2 J)
    (measurable_pi_apply (X := fun _ : J => E) j)
  have hkernel : (fun x => (finiteKernelProduct K J x).map (Function.eval j)) =
      (fun x => K x i) := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    exact (measurePreserving_eval (fun l : J => (K x l : Measure E)) j).map_eq
  change IsConditionalLaw P (completedField P (MeasurableSpace.comap Prod.fst inferInstance))
    (fun x => x.2 i) (fun x => (finiteKernelProduct K J x).map (Function.eval j)) at hsite
  rwa [hkernel] at hsite

theorem spectrumPrediction_conditional.{u,v}
    (hpinsker : modelPinskerStatement.{u,v})
    (hfibres : characterMapFibresStatement)
    (hspectrum : rootOfUnitySpectrumStatement.{u,v})
    (hmixing : mixingCriterionStatement.{u,v}) : spectrumPredictionStatement.{u,v} := by
  intro E _ _ law hmodel hergodic
  obtain ⟨k, joint, H, F, _, _, hcontinuous, _, hpres, hshift, _, hmax, _⟩ :=
    hpinsker law hmodel hergodic
  obtain ⟨htotal, hweak⟩ := hmixing law hmodel hergodic
  refine ⟨⟨H, F, hcontinuous, hfibres H, ?_, hpres, hshift, hmax⟩,
    hspectrum law hmodel hergodic, htotal.trans hweak.symm,
    hweak.trans (iid_iff_product law).symm, ?_⟩
  · intro z
    funext χ
    simp [characterMap, rotation, ResidueSpecs.translateValue, AddChar.map_add_eq_mul, mul_comm]
  · intro kernel coupling hjoint hlaw
    rw [← hlaw]
    have h := residue_joint_sampling kernel coupling hjoint
    refine ⟨Prediction.residueEntropy coupling Prod.fst Prod.snd kernel h, ?_⟩
    intro _
    have hpred := Prediction.residuePrediction coupling Prod.fst Prod.snd kernel h
    convert hpred using 1
    ext s
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro g
    by_cases hg : Measurable g
    · simp only [hg, true_and]
      have hpast : Measurable (fun (x : Path E) (j : {j : ℤ // j < 0}) => x j) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
      have hzero : Measurable (fun x : Path E => x 0) := measurable_pi_apply (0 : ℤ)
      have hscore :
          (ModelSpec.observationLaw coupling : Measure (Path E))
              {x | g (fun j => x j) = x 0} =
            (coupling : Measure (R × Path E)) {x | g (fun j => x.2 j) = x.2 0} :=
        Measure.map_apply measurable_snd (measurableSet_eq_fun (hg.comp hpast) hzero)
      exact Iff.of_eq (congrArg (s = ·) hscore)
    · simp [hg]

end ArithmeticShiftLaws.SpectrumPrediction

universe v8_closure_81e91689295d58c0_u0 v8_closure_81e91689295d58c0_u1
theorem _root_.«ArithmeticShiftLaws».«SpectrumPrediction».«spectrumPrediction» : _root_.«ArithmeticShiftLaws».«SpectrumPredictionSpec».«spectrumPredictionStatement».{v8_closure_81e91689295d58c0_u0, v8_closure_81e91689295d58c0_u1} :=
  @_root_.«ArithmeticShiftLaws».«SpectrumPrediction».«spectrumPrediction_conditional».{v8_closure_81e91689295d58c0_u0, v8_closure_81e91689295d58c0_u1} (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«modelPinsker».{v8_closure_81e91689295d58c0_u0, v8_closure_81e91689295d58c0_u1}) (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«characterMapFibres») (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«rootOfUnitySpectrum».{v8_closure_81e91689295d58c0_u0, v8_closure_81e91689295d58c0_u1}) (@_root_.«ArithmeticShiftLaws».«MixingCriterion».«mixingCriterion».{v8_closure_81e91689295d58c0_u0, v8_closure_81e91689295d58c0_u1})
