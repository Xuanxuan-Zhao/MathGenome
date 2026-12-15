import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMutual
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Probability.Independence.Basic

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.ApInformationSum.Specs

open ApEntropyDefsSpec ApMutual.Specs

variable {Ω ι : Type*} [m : MeasurableSpace Ω]

/-- Mutual information with an information field, measured using the finite message. -/
noncomputable def fieldInformation (μ : Measure Ω) (G F : MeasurableSpace Ω)
    {α : Type*} (W : Ω → α) : ℝ :=
  @conditionalEntropyReal α Ω m μ G W - @conditionalEntropyReal α Ω m μ (G ⊔ F) W

def FieldInformationType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω], Measure Ω →
    MeasurableSpace Ω → MeasurableSpace Ω → ∀ {α : Type*}, (Ω → α) → ℝ

/-- Conditional independence expressed by factorization of the conditional
probability of every finite intersection of coordinate events. -/
def CondIndependent (μ : Measure Ω) (G : MeasurableSpace Ω)
    (F : ι → MeasurableSpace Ω) : Prop :=
  ∀ (s : Finset ι) (E : ι → Set Ω), (∀ i ∈ s, MeasurableSet[F i] (E i)) →
    μ[(⋂ i ∈ s, E i).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
      fun ω => ∏ i ∈ s, μ[(E i).indicator (1 : Ω → ℝ) | G] ω

def CondIndependentType :=
  ∀ {Ω ι : Type*} [MeasurableSpace Ω],
    Measure Ω → MeasurableSpace Ω → (ι → MeasurableSpace Ω) → Prop

/-- Countable generation modulo null events in the ambient probability space. -/
def CountablyGeneratedModNull (μ : Measure Ω) (F : MeasurableSpace Ω) : Prop :=
  ∃ K ≤ F, @MeasurableSpace.CountablyGenerated Ω K ∧
    ∀ E : Set Ω, MeasurableSet[F] E → ∃ D : Set Ω, MeasurableSet[K] D ∧ E =ᵐ[μ] D

def CountablyGeneratedModNullType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω], Measure Ω → MeasurableSpace Ω → Prop

def FiniteLetters : Prop :=
  ∀ {Ω ι α : Type*} [m : MeasurableSpace Ω] [Fintype ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    [mβ : ∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {W : Ω → α} {R : ∀ i, Ω → β i},
    G ≤ m → Measurable[m] W → (∀ i, Measurable[m] (R i)) →
    @CondIndependent Ω ι m μ G (fun i => (mβ i).comap (R i)) →
      let J := @conditionalMutualInformation (∀ i, β i) α Ω m _ μ G (fun ω i => R i ω) W
      (∑ i, @conditionalMutualInformation (β i) α Ω m _ μ G (R i) W) ≤ J ∧
        J ≤ @conditionalEntropyReal α Ω m μ G W

def FiniteFields : Prop :=
  ∀ {Ω ι α : Type*} [m : MeasurableSpace Ω] [Fintype ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {W : Ω → α} {F : ι → MeasurableSpace Ω},
    G ≤ m → Measurable[m] W → (∀ i, F i ≤ m) →
    (∀ i, @CountablyGeneratedModNull Ω m μ (F i)) → @CondIndependent Ω ι m μ G F →
      (∑ i, @fieldInformation Ω m μ G (F i) α W) ≤ @fieldInformation Ω m μ G (⨆ i, F i) α W ∧
        @fieldInformation Ω m μ G (⨆ i, F i) α W ≤ @conditionalEntropyReal α Ω m μ G W

def CountableFields : Prop :=
  ∀ {Ω ι α : Type*} [m : MeasurableSpace Ω] [Countable ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {W : Ω → α} {F : ι → MeasurableSpace Ω},
    G ≤ m → Measurable[m] W → (∀ i, F i ≤ m) →
    (∀ i, @CountablyGeneratedModNull Ω m μ (F i)) → @CondIndependent Ω ι m μ G F →
      Summable (fun i => @fieldInformation Ω m μ G (F i) α W) ∧
      (∑' i, @fieldInformation Ω m μ G (F i) α W) ≤ @fieldInformation Ω m μ G (⨆ i, F i) α W ∧
        @fieldInformation Ω m μ G (⨆ i, F i) α W ≤ @conditionalEntropyReal α Ω m μ G W

/-- The field bound written for countably many arbitrary observations. -/
def CountableLetters : Prop :=
  ∀ {Ω ι α : Type*} [m : MeasurableSpace Ω] [Countable ι]
    [Fintype α] [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {W : Ω → α} {R : ∀ i, Ω → β i},
    G ≤ m → Measurable[m] W → (∀ i, Measurable[m] (R i)) →
    (∀ i, @CountablyGeneratedModNull Ω m μ ((mβ i).comap (R i))) →
    @CondIndependent Ω ι m μ G (fun i => (mβ i).comap (R i)) →
      let I := fun i => @conditionalMutualInformation α (β i) Ω m (mβ i) μ G W (R i)
      let J := @conditionalMutualInformation α (∀ i, β i) Ω m inferInstance μ G W (fun ω i => R i ω)
      Summable I ∧ (∑' i, I i) ≤ J ∧ J ≤ @conditionalEntropyReal α Ω m μ G W

def SeparateIndependenceExample : Prop :=
  ∃ (μ : Measure (Bool × Bool)), IsProbabilityMeasure μ ∧
    let X : Bool × Bool → Bool := Prod.fst
    let Y : Bool × Bool → Bool := Prod.snd
    let Z : Bool × Bool → Bool := fun ω => xor (X ω) (Y ω)
    ProbabilityTheory.IndepFun X Y μ ∧
    ProbabilityTheory.IndepFun Z X μ ∧ ProbabilityTheory.IndepFun Z Y μ ∧
      ¬ ProbabilityTheory.IndepFun Z (fun ω => (X ω, Y ω)) μ

end OrdinaryV89.ApInformationSum.Specs
