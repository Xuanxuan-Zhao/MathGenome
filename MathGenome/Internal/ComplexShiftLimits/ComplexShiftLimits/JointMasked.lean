import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits

noncomputable section

abbrev JointMaskCoordinate := @ComplexShiftLimits.JointMaskedSpec.JointMaskCoordinate
abbrev IsAdmissibleJointMaskCoordinate := @ComplexShiftLimits.JointMaskedSpec.IsAdmissibleJointMaskCoordinate
abbrev IsCompletePowerCorrection := @ComplexShiftLimits.JointMaskedSpec.IsCompletePowerCorrection
abbrev JointMaskedModelData := @ComplexShiftLimits.JointMaskedSpec.JointMaskedModelData
abbrev jointMaskedCentre := @ComplexShiftLimits.JointMaskedSpec.jointMaskedCentre
abbrev IsAdmissibleJointMaskedModel := @ComplexShiftLimits.JointMaskedSpec.IsAdmissibleJointMaskedModel
abbrev IsAdmissibleCompleteJointMaskedModel := @ComplexShiftLimits.JointMaskedSpec.IsAdmissibleCompleteJointMaskedModel
abbrev jointMaskedMultiplier := @ComplexShiftLimits.JointMaskedSpec.jointMaskedMultiplier
abbrev jointMaskedRadius := @ComplexShiftLimits.JointMaskedSpec.jointMaskedRadius
abbrev unitPart := @ComplexShiftLimits.JointMaskedSpec.unitPart
abbrev jointMaskedPhase := @ComplexShiftLimits.JointMaskedSpec.jointMaskedPhase
abbrev jointMaskedLive := @ComplexShiftLimits.JointMaskedSpec.jointMaskedLive
abbrev jointMaskedLetter := @ComplexShiftLimits.JointMaskedSpec.jointMaskedLetter
abbrev jointMaskedWord := @ComplexShiftLimits.JointMaskedSpec.jointMaskedWord
abbrev jointMaskedSample := @ComplexShiftLimits.JointMaskedSpec.jointMaskedSample
abbrev jointMaskedMarkedLaw := @ComplexShiftLimits.JointMaskedSpec.jointMaskedMarkedLaw
abbrev jointMaskedLaw := @ComplexShiftLimits.JointMaskedSpec.jointMaskedLaw
abbrev JointMaskedBackground := @ComplexShiftLimits.JointMaskedSpec.JointMaskedBackground
abbrev jointMaskedSignal := @ComplexShiftLimits.JointMaskedSpec.jointMaskedSignal
abbrev JointMaskedSiteNoise := @ComplexShiftLimits.JointMaskedSpec.JointMaskedSiteNoise
abbrev jointMaskedSiteNoiseLaw := @ComplexShiftLimits.JointMaskedSpec.jointMaskedSiteNoiseLaw
abbrev jointMaskedSiteSample := @ComplexShiftLimits.JointMaskedSpec.jointMaskedSiteSample
abbrev jointMaskedSiteLaw := @ComplexShiftLimits.JointMaskedSpec.jointMaskedSiteLaw
abbrev jointMaskedPhaseSiteLaw := @ComplexShiftLimits.JointMaskedSpec.jointMaskedPhaseSiteLaw

namespace JointMaskCoordinate
export JointMaskedSpec.JointMaskCoordinate (mk)
end JointMaskCoordinate

namespace JointMaskedModelData
export JointMaskedSpec.JointMaskedModelData (mk)
end JointMaskedModelData

variable {s b l : ℕ}



theorem unitPartMeasurable : JointMaskedSpec.unitPartMeasurableStatement :=
  Circle.exp.continuous.measurable.comp Complex.measurable_arg

theorem unitPartDecomposition : JointMaskedSpec.unitPartDecompositionStatement :=
  Complex.norm_mul_exp_arg_mul_I

theorem jointMaskedLetterRadius : JointMaskedSpec.jointMaskedLetterRadiusStatement := by
  intro s b l d z y j
  simp [JointMaskedSpec.jointMaskedLetter, JointMaskedSpec.jointMaskedRadius]

theorem jointMaskedLetterPhase : JointMaskedSpec.jointMaskedLetterPhaseStatement := by
  classical
  intro s b l d z y j
  by_cases hj : j ∈ jointMaskedLive d z
  · rw [ite_eq_left hj]
    have hj' : 0 < jointMaskedRadius d z j := hj
    apply Subtype.ext
    change (unitPart (jointMaskedLetter d z y j) : ℂ) =
      (jointMaskedPhase d z j : ℂ) * (y j : ℂ)
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hj'.ne')
    calc
      _ = (‖jointMaskedLetter d z y j‖ : ℂ) * (unitPart (jointMaskedLetter d z y j) : ℂ) :=
        congrArg (fun r : ℝ => (r : ℂ) * (unitPart (jointMaskedLetter d z y j) : ℂ))
          (jointMaskedLetterRadius d z y j).symm
      _ = jointMaskedLetter d z y j := unitPartDecomposition _
      _ = (jointMaskedRadius d z j : ℂ) * ((jointMaskedPhase d z j : ℂ) * (y j : ℂ)) := by
        change jointMaskedMultiplier d z j * (y j : ℂ) =
          (‖jointMaskedMultiplier d z j‖ : ℂ) *
            ((JointMaskedSpec.unitPart (jointMaskedMultiplier d z j) : ℂ) * (y j : ℂ))
        rw [← mul_assoc, unitPartDecomposition]
  · rw [ite_eq_right hj]
    have hm : jointMaskedMultiplier d z j = 0 := by
      by_contra hn
      exact hj (norm_pos_iff.mpr hn)
    simp [JointMaskedSpec.jointMaskedLetter, hm, JointMaskedSpec.unitPart, Complex.arg_zero]

private theorem measurableMultiplier (d : JointMaskedModelData s b l) (j : Fin s) :
    Measurable (fun z => jointMaskedMultiplier d z j) := by
  let a := d.coordinate j
  exact ((measurableResidueCorrection a.correction).mul_const _).mul
    (Complex.continuous_ofReal.measurable.comp (measurableUnmaskedRadius ∅ _))

private theorem measurableLetter (d : JointMaskedModelData s b l) :
    Measurable (fun x : ProfiniteInt × Torus s => jointMaskedLetter d x.1 x.2) := by
  apply Measurable.of_eval
  intro j
  exact ((measurableMultiplier d j).comp measurable_fst).mul
    (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))

private theorem measurableTranslate (h : ℤ) : Measurable (translate h) :=
  (continuous_id.add continuous_const).measurable

attribute [local irreducible] JointMaskedSpec.jointMaskedLetter ResidueSpec.translate

theorem jointMaskedSampleMeasurable : JointMaskedSpec.jointMaskedSampleMeasurableStatement := by
  intro s b l d
  let T := ProfiniteInt × ℝ × Path (Torus s)
  have hw : Measurable (fun x : T => fun h : ℤ =>
      jointMaskedLetter d (translate h x.1) (x.2.2 h)) := by
    apply Measurable.of_eval
    intro h
    have hz : Measurable (fun x : T => translate h x.1) :=
      (measurableTranslate h).comp measurable_fst
    have hy : Measurable (fun x : T => x.2.2 h) :=
      (measurable_pi_apply (X := fun _ : ℤ => Torus s) h).comp
        (measurable_snd.comp measurable_snd)
    have hcomp := (measurableLetter d).comp (hz.prodMk hy)
    simpa only [Function.comp_def] using hcomp
  have hz : Measurable (fun x : T => x.1) := measurable_fst
  have hu : Measurable (fun x : T => x.2.1) := measurable_fst.comp measurable_snd
  unfold JointMaskedSpec.jointMaskedSample JointMaskedSpec.jointMaskedWord
  exact hz.prodMk (hu.prodMk hw)

theorem jointMaskedMarkedLawMarks : JointMaskedSpec.jointMaskedMarkedLawMarksStatement := by
  intro s b l d
  apply ProbabilityMeasure.toMeasure_injective
  simp only [JointMaskedSpec.jointMaskedMarkedLaw, ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (jointMaskedSampleMeasurable d)

private theorem measurableSignal (d : JointMaskedModelData s b l) :
    Measurable (jointMaskedSignal d) := by
  let f (x : JointMaskedBackground d) : JointModelSample d.phase := (x.1, x.2, 1)
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let g (x : ProfiniteInt × ℝ × Path (Torus (b + l))) := x.2.2
  have hg : Measurable g := measurable_snd.comp measurable_snd
  have heq : g ∘ JointModelSpec.jointProjectedSample d.phase ∘ f = jointMaskedSignal d := by
    funext x
    change jointSignalWord d.phase x.1 x.2.1 x.2.2 * 1 = _
    exact mul_one _
  rw [← heq]
  exact hg.comp ((measurableJointProjectedSample d.phase).comp hf)

private theorem measurableSiteSample (d : JointMaskedModelData s b l) (h : ℤ) :
    Measurable (fun p : JointMaskedBackground d × JointMaskedSiteNoise d =>
      jointMaskedSiteSample d h p.1 p.2) := by
  let T := JointMaskedBackground d × JointMaskedSiteNoise d
  have hz : Measurable (fun p : T => translate h p.1.1) :=
    (measurableTranslate h).comp (measurable_fst.comp measurable_fst)
  have hs : Measurable (fun p : T => jointMaskedSignal d p.1 h) :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus (b + l)) h).comp
      ((measurableSignal d).comp measurable_fst)
  have hg : Measurable (fun p : T => p.2.1) := measurable_fst.comp measurable_snd
  have he : Measurable (fun p : T => (p.2.2 : Torus s)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable (fun p : T =>
      torusSection d.phase.basis (jointMaskedSignal d p.1 h * p.2.1) * (p.2.2 : Torus s)) :=
    ((measurable_torusSection d.phase.basis).comp (hs.mul hg)).mul he
  unfold jointMaskedSiteSample JointMaskedSpec.jointMaskedSiteSample
  have hcomp := (measurableLetter d).comp (hz.prodMk hy)
  simpa only [Function.comp_def] using hcomp

private theorem measurableSampleLaw {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : ProbabilityMeasure B) (f : A × B → C) (hf : Measurable f) :
    Measurable (fun a : A => (ν : Measure B).map (fun e => f (a, e))) := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  have hm (x : A) : Measurable (fun e : B => f (x, e)) := hf.comp measurable_prodMk_left
  simp only [Measure.map_apply (hm _) ht]
  exact measurable_measure_prodMk_left (ν := (ν : Measure B)) (hf ht)

theorem jointMaskedSiteLawMeasurable : JointMaskedSpec.jointMaskedSiteLawMeasurableStatement := by
  intro s b l d h
  unfold JointMaskedSpec.jointMaskedSiteLaw
  exact measurableSampleLaw (jointMaskedSiteNoiseLaw d) _ (measurableSiteSample d h)

private theorem measurableLetterPhase : Measurable (fun (w : Fin s → ℂ) j => unitPart (w j)) :=
  Measurable.of_eval fun j => unitPartMeasurable.comp (measurable_pi_apply j)

theorem jointMaskedPhaseSiteLawMeasurable :
    JointMaskedSpec.jointMaskedPhaseSiteLawMeasurableStatement := by
  intro s b l d h
  exact (Measure.measurable_map _ measurableLetterPhase).comp (jointMaskedSiteLawMeasurable d h)

/-- The conditional law of a complex letter as a Markov kernel on the background. -/
def jointMaskedSiteKernel (d : JointMaskedModelData s b l) (h : ℤ) :
    Kernel (JointMaskedBackground d) (Fin s → ℂ) where
  toFun x := jointMaskedSiteLaw d h x
  measurable' := jointMaskedSiteLawMeasurable d h

instance (d : JointMaskedModelData s b l) (h : ℤ) :
    IsMarkovKernel (jointMaskedSiteKernel d h) :=
  ⟨fun x => by
    change IsProbabilityMeasure (jointMaskedSiteLaw d h x : Measure (Fin s → ℂ))
    infer_instance⟩

/-- The conditional law of the live phases, with one at erased coordinates. -/
def jointMaskedPhaseSiteKernel (d : JointMaskedModelData s b l) (h : ℤ) :
    Kernel (JointMaskedBackground d) (Torus s) where
  toFun x := jointMaskedPhaseSiteLaw d h x
  measurable' := jointMaskedPhaseSiteLawMeasurable d h

instance (d : JointMaskedModelData s b l) (h : ℤ) :
    IsMarkovKernel (jointMaskedPhaseSiteKernel d h) :=
  ⟨fun x => by
    change IsProbabilityMeasure (jointMaskedPhaseSiteLaw d h x : Measure (Torus s))
    infer_instance⟩

end

end ComplexShiftLimits
