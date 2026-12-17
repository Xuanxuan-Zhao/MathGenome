import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.ConditionalLaws.Specs

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

/-- Disintegration of the joint observation, with representatives before completion. -/
def ConditionalLaw : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace V] [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (y : Ω → Y), NullMeasurable v μ → NullMeasurable y μ →
    ∃ (v₀ : Ω → V) (y₀ : Ω → Y), Measurable v₀ ∧ Measurable y₀ ∧
      (∀ᵐ x ∂μ, v x = v₀ x ∧ y x = y₀ x) ∧
      ∃ κ : Kernel V Y, IsMarkovKernel κ ∧
        Disintegrates μ v y κ ∧ Disintegrates μ v₀ y₀ κ

/-- Joint bounded real tests characterize disintegration. -/
def BoundedTestIdentity : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → V) (y : Ω → Y)
    (κ : Kernel V Y) [IsMarkovKernel κ],
    AEMeasurable v μ → AEMeasurable y μ →
    (Disintegrates μ v y κ ↔
      ∀ (f : V × Y → ℝ), Measurable f → (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) →
        (∫ x, f (v x, y x) ∂μ) = ∫ b, (∫ a, f (b, a) ∂κ b) ∂μ.map v)

/-- The corresponding conditional expectation formula for bounded tests. -/
def ConditionalExpectation : Prop :=
  ∀ {Ω V Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → V) (y : Ω → Y)
    (κ : Kernel V Y) [IsMarkovKernel κ],
    Measurable v → AEMeasurable y μ → Disintegrates μ v y κ →
    ∀ (f : V × Y → E), Measurable f → (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) →
      (fun x => ∫ a, f (v x, a) ∂κ (v x)) =ᵐ[μ]
        μ[fun x => f (v x, y x) | MeasurableSpace.comap v inferInstance]

/-- Two conditional probability kernels for the same joint law agree almost surely in the factor. -/
def Uniqueness : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (y : Ω → Y) (κ η : Kernel V Y) [IsMarkovKernel κ] [IsMarkovKernel η],
    AEMeasurable v μ → AEMeasurable y μ →
    Disintegrates μ v y κ → Disintegrates μ v y η → κ =ᵐ[μ.map v] η

/-- Disintegrating the entire sample over a Borel factor gives full mass to the fibre. -/
def FibreConcentration : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (κ : Kernel V Ω) [IsMarkovKernel κ],
    Measurable v → Disintegrates μ v id κ →
    ∀ᵐ b ∂μ.map v, κ b (v ⁻¹' {b}) = 1

/-- A target that is a Borel subspace can also be viewed in the ambient space. -/
def BorelSubspaceLaw : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (y : Ω → Y) (A : Set Y),
    Measurable v → AEMeasurable y μ → MeasurableSet A → (∀ᵐ x ∂μ, y x ∈ A) →
    ∃ y₀ : Ω → A, Measurable y₀ ∧ (y =ᵐ[μ] fun x => (y₀ x : Y)) ∧
      ∃ κ : Kernel V A, IsMarkovKernel κ ∧
        Disintegrates μ v y₀ κ ∧ Disintegrates μ v y (κ.map Subtype.val) ∧
        ∀ b, (κ.map Subtype.val) b A = 1

/-- Completed conditioning information is represented by a countable Borel factor.
Its conditional kernel satisfies the test identity on every event of the original field. -/
def ModuloNullLaw : Prop :=
  ∀ {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ eventuallyMeasurableSpace mΩ (ae μ) →
    ∀ y : Ω → Y, @NullMeasurable Ω Y mΩ _ y μ →
    ∃ b b₀ : Ω → (ℕ → Bool), Measurable[m] b ∧ Measurable[mΩ] b₀ ∧ (b =ᵐ[μ] b₀) ∧
      (∀ s : Set Ω, MeasurableSet[m] s →
        ∃ t : Set (ℕ → Bool), MeasurableSet t ∧ s =ᵐ[μ] b₀ ⁻¹' t) ∧
      ∃ κ : Kernel (ℕ → Bool) Y, IsMarkovKernel κ ∧ @Disintegrates Ω (ℕ → Bool) Y mΩ _ _ μ b₀ y κ ∧
        ∀ (s : Set Ω), MeasurableSet[m] s →
          ∀ (f : Y → ℝ), Measurable f → (∃ C : ℝ, ∀ a, ‖f a‖ ≤ C) →
            (∫ x in s, f (y x) ∂μ) = ∫ x in s, (∫ a, f a ∂κ (b x)) ∂μ

end ComplexShiftLimits.ConditionalLaws.Specs
