import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Set

namespace ShiftLimits.CodeBoundSpec

open ProcessSpec EntropySpec ArcSpec GroupingSpec

noncomputable section

/-- The law at an atom of a label, with an arbitrary point mass on null atoms. -/
def labelConditionalLaw {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] (P : ProbabilityMeasure Ω) (Z : Ω → Circle)
    (hZ : Measurable Z) (B : Ω → L) (b : L) : ProbabilityMeasure Circle :=
  if h : (P : Measure Ω) (B ⁻¹' {b}) = 0 then
    ⟨Measure.dirac 1, inferInstance⟩
  else
    letI := cond_isProbabilityMeasure h
    ProbabilityMeasure.map (⟨cond (P : Measure Ω) (B ⁻¹' {b}), inferInstance⟩ : ProbabilityMeasure Ω) Z

/-- Expected arc entropy of the conditional one-site laws. -/
def meanConditionalArcEntropy {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] [Fintype L] (α : ℝ) (P : ProbabilityMeasure Ω)
    (Z : Ω → Circle) (hZ : Measurable Z) (B : Ω → L) : ℝ :=
  ∑ b, (P : Measure Ω).real (B ⁻¹' {b}) *
    arcEntropy α (labelConditionalLaw P Z hZ B b)

abbrev labelConditionalLawType := type_of% @labelConditionalLaw
abbrev meanConditionalArcEntropyType := type_of% @meanConditionalArcEntropy

def wordCodeBoundStatement : Prop :=
  ∀ {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Fintype L] {m : ℕ} [NeZero m]
    (α : ℝ), IsArcLength α →
    ∀ (P : ProbabilityMeasure Ω) (W : Ω → CircleWord m) (hW : Measurable W)
      (B : Ω → L), Measurable B →
      arcWordEntropy α (P.map W) ≤ letterEntropyBits (P : Measure Ω) B +
        ∑ i : Fin m, meanConditionalArcEntropy α P (fun ω => W ω i)
          ((measurable_pi_apply i).comp hW) B

def pooledCodeBoundStatement : Prop :=
  ∀ {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Fintype L] {m : ℕ} [NeZero m]
    (α : ℝ), IsArcLength α →
    ∀ (P : ProbabilityMeasure Ω) (W : Ω → CircleWord m) (hW : Measurable W)
      (B : Ω → L), Measurable B →
    ∀ (c : L → CircleWord m),
      (∑ i : Fin m, meanConditionalArcEntropy α P (fun ω => W ω i)
          ((measurable_pi_apply i).comp hW) B) ≤
        (m : ℝ) * arcEntropy α (pooledResidual (P.map (fun ω => (W ω, c (B ω)))))

def groupingCostSubWordEntropyStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (α coefficient : ℝ), IsArcLength α →
    ∀ (W : ProbabilityMeasure (CircleWord m)) (Γ : RandomizedGrouping W),
      (coefficient - 1) * groupingClassEntropy Γ.val ≤
        groupingCost α coefficient Γ.val - arcWordEntropy α W

def groupingGapBoundsStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (W : ProbabilityMeasure (CircleWord m)),
      0 ≤ groupingGap α coefficient W ∧
        groupingInfimum α coefficient W ≤
          groupingCost α coefficient
            (groupingJointLaw W ⟨fun _ => 1, measurable_const, by simp⟩)

def stationaryCodeBoundStatement : Prop :=
  ∀ {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    (α : ℝ), IsArcLength α →
    ∀ (Γ : ProcessLaw (Circle × L)), Stationary Γ →
      arcEntropyRate α (firstProcessMarginal Γ) ≤ entropyRate (secondProcessMarginal Γ) +
        meanConditionalArcEntropy α Γ (fun x => (x 0).1)
          (measurable_fst.comp (measurable_pi_apply 0)) (fun x => (x 0).2)

end

end ShiftLimits.CodeBoundSpec
