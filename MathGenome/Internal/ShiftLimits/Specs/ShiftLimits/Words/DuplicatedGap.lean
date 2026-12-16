import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.DuplicatedSigns
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping
import Mathlib.Topology.Order.LiminfLimsup

open MeasureTheory Filter Set
open scoped Topology

namespace ShiftLimits.DuplicatedGapSpec

open DuplicatedSignsSpec GroupingSpec EntropySpec

noncomputable section

abbrev Sample := DuplicatedSignsSpec.Sample

/-- The bit recording the sign at site i, with the two signs identified by sign. -/
def site {m : ℕ} (i : Fin m) (p : Sample) : Bool :=
  p.2 (pairIndex p.1 (i : ℕ))

def assigned {m : ℕ} (c : WordGrouping m) (p : Sample) : CircleWord m :=
  c.val (ProcessSpec.word m (samplePath p))

abbrev Class {m : ℕ} (c : WordGrouping m) := Set.range c.val

abbrev Phase {m : ℕ} (c : WordGrouping m) (i : Fin m) :=
  Set.range (fun w => c.val w i)

def classLabel {m : ℕ} (c : WordGrouping m) (p : Sample) : Class c :=
  ⟨assigned c p, ⟨_, rfl⟩⟩

def phaseLabel {m : ℕ} (c : WordGrouping m) (i : Fin m) (p : Sample) : Phase c i :=
  ⟨assigned c p i, ⟨_, rfl⟩⟩

instance {m : ℕ} (c : WordGrouping m) : Finite (Class c) := c.property.2

instance {m : ℕ} (c : WordGrouping m) (i : Fin m) : Finite (Phase c i) :=
  (c.property.2.image (fun w => w i)).subset (by rintro _ ⟨w, rfl⟩; exact ⟨_, ⟨w, rfl⟩, rfl⟩)

def groupingInformationStatement : Prop :=
  ∀ {m : ℕ} (c : WordGrouping m),
    let μ := (sampleLaw : Measure Sample)
    let Γ := groupingJointLaw (ProcessSpec.wordLaw m law) c
    (∑ i : Fin m, mutualInformationBits μ (site i) (phaseLabel c i)) ≤
      (∑ i : Fin m, conditionalMutualInformationGivenBits μ (site i) (classLabel c) Prod.fst) ∧
    (∑ i : Fin m, conditionalMutualInformationGivenBits μ (site i) (classLabel c) Prod.fst) ≤
      2 * groupingClassEntropy Γ

def groupingResidualStatement : Prop :=
  ∀ {α : ℝ}, ArcSpec.IsArcLength α → ∀ {m : ℕ} [NeZero m] (c : WordGrouping m),
    let μ := (sampleLaw : Measure Sample)
    let Γ := groupingJointLaw (ProcessSpec.wordLaw m law) c
    let b := 2 * α
    b * (∑ i : Fin m, conditionalEntropyGivenBits μ (site i) (phaseLabel c i)) ≤
      (m : ℝ) * ArcSpec.arcEntropy α (pooledResidual Γ) ∧
    b * ((m : ℝ) - 2 * groupingClassEntropy Γ) ≤
      b * (∑ i : Fin m, conditionalEntropyGivenBits μ (site i) (phaseLabel c i))

def groupingInfimumStatement : Prop :=
  ∀ {α : ℝ}, ArcSpec.IsArcLength α → ∀ {m : ℕ} [NeZero m],
    groupingInfimum α 2 (ProcessSpec.wordLaw m law) = (2 * α) * (m : ℝ)

/-- The normalized gap, indexed by positive word lengths n + 1. -/
def gapRatio (α : ℝ) (n : ℕ) : ℝ :=
  groupingGap α 2 (ProcessSpec.wordLaw (n + 1) law) / (↑(n + 1) : ℝ)

def groupingGapLimitStatement : Prop :=
  ∀ {α : ℝ}, ArcSpec.IsArcLength α →
    Tendsto (gapRatio α) atTop (𝓝 ((2 * α) ^ 2 / 2)) ∧
      0 < (2 * α) ^ 2 / 2 ∧ 0 < liminf (gapRatio α) atTop ∧ erasureStatement

end
end ShiftLimits.DuplicatedGapSpec
