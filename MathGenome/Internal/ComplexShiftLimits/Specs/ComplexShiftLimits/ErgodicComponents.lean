import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanProjection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalLaws
import Mathlib.MeasureTheory.Measure.GiryMonad

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.ErgodicComponents.Specs

open MeanProjection.Specs (invariantFieldValue koopmanValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

section
variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]

/-- A representative of the invariant information modulo the ambient null sets. -/
def GeneratesInvariant (μ : Measure Ω) (T : Ω → Ω) (v : Ω → V) : Prop :=
  EventuallyMeasurable (invariantFieldValue μ T) (ae μ) v ∧
    ∀ A : Set Ω, MeasurableSet[invariantFieldValue μ T] A →
      ∃ B : Set V, MeasurableSet B ∧ A =ᵐ[μ] v ⁻¹' B

abbrev ComponentLaw :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V],
    (Ω → V) → Kernel V Ω → (Ω → Measure Ω)

abbrev ComponentDistribution :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V],
    Measure Ω → (Ω → V) → Kernel V Ω → Measure (Measure Ω)

abbrev HasAtom :=
  ∀ {Ω : Type*} [MeasurableSpace Ω], (Ω → Ω) → Measure (Measure Ω) → Prop

/-- The random conditional law as a function on the original sample space. -/
def componentLawValue (v : Ω → V) (κ : Kernel V Ω) : Ω → Measure Ω :=
  fun x => κ (v x)

/-- The distribution of the random conditional law. -/
noncomputable def componentDistributionValue (μ : Measure Ω) (v : Ω → V)
    (κ : Kernel V Ω) : Measure (Measure Ω) :=
  μ.map (componentLawValue v κ)

/-- An atom is an ergodic probability law receiving positive probability. -/
def hasAtomValue (T : Ω → Ω) (ρ : Measure (Measure Ω)) : Prop :=
  ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ Ergodic T ν ∧ 0 < ρ {ν}

end

/-- Bounded Borel tests chosen independently of the probability law. -/
def TestFamily {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) : Prop :=
  (∀ n, Measurable (f n) ∧ ∃ C : ℝ, ∀ x, ‖f n x‖ ≤ C) ∧
  (∀ (ν : Measure Ω) [IsProbabilityMeasure ν],
    ∃ h : ∀ n, MemLp (f n) 2 ν, DenseRange (fun n => (h n).toLp (f n))) ∧
  (∀ (ν η : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure η],
    (∀ n, ∫ x, f n x ∂ν = ∫ x, f n x ∂η) → ν = η)

abbrev CountableTests : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω],
    ∃ f : ℕ → Ω → ℂ, TestFamily f

abbrev ProjectedTestsGenerate : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (f : ℕ → Ω → ℂ)
    (hf : ∀ n, MemLp (f n) 2 μ),
    DenseRange (fun n => (hf n).toLp (f n)) →
    ∃ g : ℕ → Ω → ℂ,
      (∀ n, (g n) =ᵐ[μ]
        ((koopmanValue hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection
          ((hf n).toLp (f n))) ∧
      GeneratesInvariant μ T (fun x n => g n x)

abbrev ConditionalComponents : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (_hT : MeasurePreserving T μ μ)
    (v : Ω → V) (κ : Kernel V Ω) [IsMarkovKernel κ],
    GeneratesInvariant μ T v → Disintegrates μ v id κ →
    ∀ᵐ b ∂μ.map v, Ergodic T (κ b)

/-- Every specified standard Borel generator admits a disintegration into ergodic laws. -/
abbrev DecompositionGiven : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω), MeasurePreserving T μ μ →
    ∀ v : Ω → V, GeneratesInvariant μ T v →
    ∃ κ : Kernel V Ω, IsMarkovKernel κ ∧ Disintegrates μ v id κ ∧
      (∀ᵐ b ∂μ.map v, Ergodic T (κ b))

abbrev ExistsDecomposition : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω), MeasurePreserving T μ μ →
    ∃ (v : Ω → (ℕ → ℂ)) (κ : Kernel (ℕ → ℂ) Ω), IsMarkovKernel κ ∧
      GeneratesInvariant μ T v ∧ Disintegrates μ v id κ ∧
      (∀ᵐ b ∂μ.map v, Ergodic T (κ b))

abbrev InvariantObservablesConstant : Prop :=
  ∀ {Ω V Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V] [MeasurableSpace Z] [StandardBorelSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω), MeasurePreserving T μ μ →
    ∀ (v : Ω → V) (κ : Kernel V Ω) [IsMarkovKernel κ],
    GeneratesInvariant μ T v → Disintegrates μ v id κ →
    ∀ (f : Ω → Z), EventuallyMeasurable (invariantFieldValue μ T) (ae μ) f →
    ∃ g : V → Z, Measurable g ∧ ∀ᵐ b ∂μ.map v, f =ᵐ[κ b] const Ω (g b)

end ComplexShiftLimits.ErgodicComponents.Specs
