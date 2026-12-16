import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.Arc
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping

open MeasureTheory Set

namespace ShiftLimits

noncomputable section

abbrev CircleWord := @GroupingSpec.CircleWord
abbrev WordGrouping := @GroupingSpec.WordGrouping
abbrev RandomizedGrouping := @GroupingSpec.RandomizedGrouping
abbrev groupingJointLaw := @GroupingSpec.groupingJointLaw
abbrev groupingClassEntropy := @GroupingSpec.groupingClassEntropy
abbrev pooledResidual := @GroupingSpec.pooledResidual
abbrev groupingCost := @GroupingSpec.groupingCost
abbrev groupingInfimum := @GroupingSpec.groupingInfimum
abbrev randomizedGroupingInfimum := @GroupingSpec.randomizedGroupingInfimum
abbrev groupingGap := @GroupingSpec.groupingGap

/-- Evaluation of both phase words at the sampled coordinate is measurable. -/
theorem measurable_groupingResidual (m : ℕ) :
    Measurable (fun x : (CircleWord m × CircleWord m) × Fin m =>
      x.1.1 x.2 * (x.1.2 x.2)⁻¹) := by
  apply measurable_from_prod_countable_left
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    (((measurable_pi_apply i).comp measurable_snd).inv)

open scoped ENNReal in
/-- Each word in a finite set of full assigned mass contributes exactly one
entropy term, determined by the total probability of that assigned word. -/
theorem groupingClassEntropy_eq_sum {m : ℕ}
    (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) (s : Finset (CircleWord m))
    (hs : (Γ.map Prod.snd : Measure (CircleWord m)) (s : Set (CircleWord m)) = 1) :
    groupingClassEntropy Γ =
      (∑ word ∈ s, Real.negMulLog ((Γ.map Prod.snd : Measure (CircleWord m)).real {word})) /
        Real.log 2 := by
  let μ : Measure (CircleWord m) := Γ.map Prod.snd
  change _ = (∑ word ∈ s, Real.negMulLog (μ.real {word})) / Real.log 2
  have hmass (word : CircleWord m) :
      OrdinaryV89.ApEntropyDefsSpec.letterLaw
          (Γ : Measure (CircleWord m × CircleWord m)) Prod.snd word = μ.real {word} := by
    simp only [OrdinaryV89.ApEntropyDefsSpec.letterLaw, measureReal_def, μ,
      ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable (measurableSet_singleton word)]
  have houtside : μ (s : Set (CircleWord m))ᶜ = 0 := by
    rw [measure_compl s.measurableSet (measure_ne_top _ _), hs, measure_univ, tsub_self]
  have hzero (word : CircleWord m) (hword : word ∉ s) : μ {word} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hword) houtside
  simp only [groupingClassEntropy, GroupingSpec.groupingClassEntropy,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropy, OrdinaryV89.ApEntropyDefsSpec.entropy, hmass]
  congr 1
  rw [tsum_eq_sum (s := s), ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  · apply Finset.sum_congr rfl
    intro word _
    exact ENNReal.toReal_ofReal (Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)
  · intro word hword
    simp [measureReal_def, hzero word hword]

theorem groupingJointLaw_admissible {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) :
    (groupingJointLaw W c).map Prod.fst = W ∧
      ∃ s : Set (CircleWord m), s.Finite ∧
        ((groupingJointLaw W c).map Prod.snd : Measure (CircleWord m)) s = 1 := by
  have hgraph : Measurable (fun w => (w, c.val w)) :=
    measurable_id.prodMk c.property.1
  constructor
  · apply Subtype.ext
    change ((W : Measure (CircleWord m)).map (fun w => (w, c.val w))).map Prod.fst = _
    rw [Measure.map_map measurable_fst hgraph]
    exact Measure.map_id
  · refine ⟨range c.val, c.property.2, ?_⟩
    have hrange : MeasurableSet (range c.val) := c.property.2.measurableSet
    change ((W : Measure (CircleWord m)).map (fun w => (w, c.val w))).map Prod.snd
      (range c.val) = 1
    rw [Measure.map_map measurable_snd hgraph]
    rw [Measure.map_apply (measurable_snd.comp hgraph) hrange]
    have hpreimage : (Prod.snd ∘ fun w => (w, c.val w)) ⁻¹' range c.val = univ :=
      eq_univ_of_forall fun w => mem_range_self w
    rw [hpreimage, measure_univ]

end

end ShiftLimits
