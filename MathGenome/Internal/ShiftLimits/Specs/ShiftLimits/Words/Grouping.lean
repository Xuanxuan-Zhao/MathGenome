import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set

namespace ShiftLimits.GroupingSpec

noncomputable section

/-- A length-`m` phase word, with the product Borel σ-field. -/
abbrev CircleWord (m : ℕ) := Fin m → Circle

/-- A deterministic assignment of phase words by a Borel map with finite range. -/
abbrev WordGrouping (m : ℕ) :=
  {c : CircleWord m → CircleWord m // Measurable c ∧ (range c).Finite}

/-- A joint law of the input and assigned word with prescribed input marginal
and finite support of the assigned word. -/
abbrev RandomizedGrouping {m : ℕ} (W : ProbabilityMeasure (CircleWord m)) :=
  {Γ : ProbabilityMeasure (CircleWord m × CircleWord m) //
    Γ.map Prod.fst = W ∧
      ∃ s : Set (CircleWord m), s.Finite ∧
        (Γ.map Prod.snd : Measure (CircleWord m)) s = 1}

/-- The law of `(W, c(W))`. -/
def groupingJointLaw {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) : ProbabilityMeasure (CircleWord m × CircleWord m) :=
  W.map (fun w => (w, c.val w))

/-- Entropy in bits of the assigned phase word. Singleton masses refer to the
phase words themselves, so identical assignments contribute a single atom. -/
def groupingClassEntropy {m : ℕ}
    (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) : ℝ :=
  OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal
    (Γ : Measure (CircleWord m × CircleWord m)) Prod.snd / Real.log 2

/-- The residual distribution at an independent uniform coordinate.
In the multiplicative circle, inversion agrees with complex conjugation. -/
def pooledResidual {m : ℕ} [NeZero m]
    (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) : ProbabilityMeasure Circle :=
  let P : ProbabilityMeasure ((CircleWord m × CircleWord m) × Fin m) :=
    ⟨(Γ : Measure (CircleWord m × CircleWord m)).prod (uniformOn (univ : Set (Fin m))),
      inferInstance⟩
  P.map (fun x => x.1.1 x.2 * (x.1.2 x.2)⁻¹)

/-- The grouping cost at coefficient `λ` and arc width `α`.
The criterion uses `λ > 1`, with `λ = 2` in the displayed definition. -/
def groupingCost {m : ℕ} [NeZero m] (α coefficient : ℝ)
    (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) : ℝ :=
  coefficient * groupingClassEntropy Γ + (m : ℝ) * ArcSpec.arcEntropy α (pooledResidual Γ)

/-- The infimum `T_m` over deterministic Borel assignments. -/
def groupingInfimum {m : ℕ} [NeZero m] (α coefficient : ℝ)
    (W : ProbabilityMeasure (CircleWord m)) : ℝ :=
  ⨅ c : WordGrouping m, groupingCost α coefficient (groupingJointLaw W c)

/-- The corresponding infimum when the assigned phase word may be randomized. -/
def randomizedGroupingInfimum {m : ℕ} [NeZero m] (α coefficient : ℝ)
    (W : ProbabilityMeasure (CircleWord m)) : ℝ :=
  ⨅ Γ : RandomizedGrouping W, groupingCost α coefficient Γ.val

/-- The word gap `D_m = T_m - J_m`. -/
def groupingGap {m : ℕ} [NeZero m] (α coefficient : ℝ)
    (W : ProbabilityMeasure (CircleWord m)) : ℝ :=
  groupingInfimum α coefficient W - ArcSpec.arcWordEntropy α W

/-- Deterministic groupings give admissible joint laws for randomized groupings. -/
def groupingJointLawAdmissibleStatement : Prop :=
  ∀ {m : ℕ} (W : ProbabilityMeasure (CircleWord m)) (c : WordGrouping m),
    (groupingJointLaw W c).map Prod.fst = W ∧
      ∃ s : Set (CircleWord m), s.Finite ∧
        ((groupingJointLaw W c).map Prod.snd : Measure (CircleWord m)) s = 1

abbrev CircleWordType := type_of% @CircleWord
abbrev WordGroupingType := type_of% @WordGrouping
abbrev RandomizedGroupingType := type_of% @RandomizedGrouping
abbrev groupingJointLawType := type_of% @groupingJointLaw
abbrev groupingClassEntropyType := type_of% @groupingClassEntropy
abbrev pooledResidualType := type_of% @pooledResidual
abbrev groupingCostType := type_of% @groupingCost
abbrev groupingInfimumType := type_of% @groupingInfimum
abbrev randomizedGroupingInfimumType := type_of% @randomizedGroupingInfimum
abbrev groupingGapType := type_of% @groupingGap

end

end ShiftLimits.GroupingSpec
