import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformationSum
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.Classical.Information.Specs
universe u v w x

open OrdinaryV89
open ApEntropyDefsSpec ApInformation.Specs

abbrev PosteriorTower := ApInformation.Specs.PosteriorTower.{u, v}
abbrev PosteriorZero := ApInformation.Specs.PosteriorZero.{u, v}
abbrev ExpectedDivergence := ApInformation.Specs.ExpectedDivergence.{u, v}
abbrev ExpectedPosteriorDivergence := ApMutual.Specs.ExpectedPosteriorDivergence.{u, v, w}
abbrev Nonnegative := ApMutual.Specs.Nonnegative.{u, v, w}
abbrev ChainRule := ApMutual.Specs.ChainRule.{u, v, w, x}
abbrev ExpectedJointDivergence := ApMutual.Specs.ExpectedJointDivergence.{u, v, w}
abbrev Symmetry := ApMutual.Specs.Symmetry.{u, v, w}
abbrev FiniteLetters := ApInformationSum.Specs.FiniteLetters.{u, v, w, x}
abbrev FiniteFields := ApInformationSum.Specs.FiniteFields.{u, v, w}
abbrev CountableFields := ApInformationSum.Specs.CountableFields.{u, v, w}
abbrev CountableLetters := ApInformationSum.Specs.CountableLetters.{u, v, w, x}
abbrev SeparateIndependenceExample := ApInformationSum.Specs.SeparateIndependenceExample

/-- The posterior laws have nested supports almost surely. The expected divergence is
finite and its real value is the entropy decrement. -/
def PosteriorSupportAndExpectation : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    (∀ᵐ ω ∂μ, Covers (@conditionalLaw α Ω m μ G C ω) (@conditionalLaw α Ω m μ F C ω)) ∧
    (∫⁻ ω, @posteriorDivergence α Ω m μ F G C ω ∂μ) ≠ ⊤ ∧
    (∫⁻ ω, @posteriorDivergence α Ω m μ F G C ω ∂μ).toReal =
      @conditionalEntropyReal α Ω m μ F C - @conditionalEntropyReal α Ω m μ G C

/-- The countable-family bound for finite letters with information computed from the
finite message, even when the joint observation is infinite-valued. -/
def CountablyManyFiniteLetters : Prop :=
  ∀ {Ω ι α : Type*} [m : MeasurableSpace Ω] [Countable ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    [mβ : ∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {W : Ω → α} {R : ∀ i, Ω → β i},
    G ≤ m → Measurable[m] W → (∀ i, Measurable[m] (R i)) →
    @ApInformationSum.Specs.CondIndependent Ω ι m μ G (fun i => (mβ i).comap (R i)) →
      let I := fun i => @ApMutual.Specs.conditionalMutualInformation α (β i) Ω m (mβ i) μ G W (R i)
      let J := @ApMutual.Specs.conditionalMutualInformation α (∀ i, β i) Ω m inferInstance μ G W
        (fun ω i => R i ω)
      Summable I ∧ (∑' i, I i) ≤ J ∧ J ≤ @conditionalEntropyReal α Ω m μ G W

/-- The law of one uniform bit. -/
noncomputable def fairBitLaw : Measure Bool := Measure.uniformOfFinset Finset.univ

/-- Two independent fair bits and their XOR on the uniform four-point space. -/
def XorExample : Prop :=
  let μ := fairBitLaw.prod fairBitLaw
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let Z : Bool × Bool → Bool := fun ω => xor (X ω) (Y ω)
  IsProbabilityMeasure μ ∧
  (∀ a b : Bool, μ {(a, b)} = (4 : ℝ≥0∞)⁻¹) ∧
  (∀ a : Bool, μ (X ⁻¹' {a}) = (2 : ℝ≥0∞)⁻¹ ∧
    μ (Y ⁻¹' {a}) = (2 : ℝ≥0∞)⁻¹ ∧ μ (Z ⁻¹' {a}) = (2 : ℝ≥0∞)⁻¹) ∧
  (∀ a b : Bool, μ (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = (4 : ℝ≥0∞)⁻¹ ∧
    μ (Z ⁻¹' {a} ∩ X ⁻¹' {b}) = (4 : ℝ≥0∞)⁻¹ ∧
    μ (Z ⁻¹' {a} ∩ Y ⁻¹' {b}) = (4 : ℝ≥0∞)⁻¹) ∧
  (∀ a b c : Bool, μ ((X ⁻¹' {a} ∩ Y ⁻¹' {b}) ∩ Z ⁻¹' {c}) =
    if c = xor a b then (4 : ℝ≥0∞)⁻¹ else 0) ∧
  (∀ᵐ ω ∂μ, ∀ a,
    @conditionalLaw Bool (Bool × Bool) Prod.instMeasurableSpace μ
      (Bool.instMeasurableSpace.comap Z) X ω a = 1 / 2 ∧
    @conditionalLaw Bool (Bool × Bool) Prod.instMeasurableSpace μ
      (Bool.instMeasurableSpace.comap Z) Y ω a = 1 / 2) ∧
  (∀ ω, X ω = xor (Y ω) (Z ω) ∧ Y ω = xor (X ω) (Z ω)) ∧
  IndepFun X Y μ ∧ IndepFun Z X μ ∧ IndepFun Z Y μ ∧
  ¬ IndepFun Z (fun ω => (X ω, Y ω)) μ

end ShiftLimits.Classical.Information.Specs
