import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CompletedLaws
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport

open Filter MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.ConditionalCopiesSpecs

open OrdinaryV89.ApDisintegration.Specs (Disintegrates UniformDomain uniform)
open OrdinaryV89.CodingTransportSpec (aeClosure)
open ComplexShiftLimits.EntropySpec (IsConditionalLaw)

/-- A Borel factor represents a conditioning field when it has a version in
that field and every event of the field is a factor event modulo null sets. -/
def Represents {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (B : Ω → X) : Prop :=
  (∃ b, Measurable[m] b ∧ b =ᵐ[μ] B) ∧
  ∀ t : Set Ω, MeasurableSet[m] t →
    ∃ s : Set X, MeasurableSet s ∧ t =ᵐ[μ] B ⁻¹' s

/-- Two full samples from the conditional law over completed common data.
The two draws retain all original readings on one event of full measure. -/
def ConditionalCopies : Prop :=
  ∀ {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Countable ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, StandardBorelSpace (A i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    m ≤ eventuallyMeasurableSpace mΩ (ae μ) →
    ∀ r : ∀ i, Ω → A i, (∀ i, EventuallyMeasurable m (ae μ) (r i)) →
    IsProbabilityMeasure uniform ∧
    ∃ (B : Ω → (ℕ → Bool)) (R : ∀ i, (ℕ → Bool) → A i),
      Measurable B ∧ Represents μ m B ∧ (∀ i, Measurable (R i)) ∧
      (∀ᵐ x ∂μ, ∀ i, r i x = R i (B x)) ∧
      ∃ (κ : Kernel (ℕ → Bool) Ω) (_ : IsMarkovKernel κ),
        Disintegrates μ B id κ ∧
        ∃ S : (ℕ → Bool) × UniformDomain → Ω, Measurable S ∧
          (∀ z, uniform.map (fun u => S (z, u)) = κ z) ∧
          let P := (μ.map B).prod (uniform.prod uniform)
          let d₁ : (ℕ → Bool) × UniformDomain × UniformDomain → Ω :=
            fun p => S (p.1, p.2.1)
          let d₂ : (ℕ → Bool) × UniformDomain × UniformDomain → Ω :=
            fun p => S (p.1, p.2.2)
          P.map (fun p => (p.1, d₁ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
          P.map (fun p => (p.1, d₁ p)) = μ.map (fun x => (B x, x)) ∧
          P.map (fun p => (p.1, d₂ p)) = μ.map (fun x => (B x, x)) ∧
          ∀ᵐ p ∂P, B (d₁ p) = p.1 ∧ B (d₂ p) = p.1 ∧
            ∀ i, r i (d₁ p) = R i p.1 ∧ r i (d₂ p) = R i p.1

/-- The conditioning field for the third draw adjoins the first sample's
phase. The phase is allowed to be given only on the completed space. -/
def NestedCopies : Prop :=
  ∀ {Ω A : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    m ≤ eventuallyMeasurableSpace mΩ (ae μ) →
    ∀ a : Ω → A, NullMeasurable a μ →
    IsProbabilityMeasure uniform ∧
    ∃ (B : Ω → (ℕ → Bool)) (a₀ : Ω → A),
      Measurable B ∧ Represents μ m B ∧ ∃ ha₀ : Measurable a₀, a =ᵐ[μ] a₀ ∧
      Represents μ (m ⊔ MeasurableSpace.comap a inferInstance)
        (fun x => (B x, a₀ x)) ∧
      ∃ (κ : Kernel (ℕ → Bool) Ω) (η : Kernel ((ℕ → Bool) × A) Ω)
        (_ : IsMarkovKernel κ) (_ : IsMarkovKernel η),
        Disintegrates μ B id κ ∧ Disintegrates μ (fun x => (B x, a x)) id η ∧
        ∃ (S : (ℕ → Bool) × UniformDomain → Ω)
          (T : ((ℕ → Bool) × A) × UniformDomain → Ω),
          Measurable S ∧ Measurable T ∧
          (∀ z, uniform.map (fun u => S (z, u)) = κ z) ∧
          (∀ z, uniform.map (fun u => T (z, u)) = η z) ∧
          let P := ((μ.map B).prod uniform).prod (uniform.prod uniform)
          let b : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → (ℕ → Bool) :=
            fun p => p.1.1
          let d₁ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω :=
            fun p => S p.1
          let d₂ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω :=
            fun p => S (b p, p.2.1)
          let d₃ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω :=
            fun p => T ((b p, a₀ (d₁ p)), p.2.2)
          P.map (fun p => (b p, d₁ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
          P.map (fun p => (b p, d₃ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
          P.map (fun p => ((b p, d₁ p), d₂ p, d₃ p)) =
            (μ.map (fun x => (B x, x))) ⊗ₘ
              ((κ.comap Prod.fst measurable_fst) ×ₖ
                (η.comap (fun q => (q.1, a₀ q.2))
                  (measurable_fst.prodMk (ha₀.comp measurable_snd)))) ∧
          P.map (fun p => ((b p, a₀ (d₁ p)), d₁ p, d₃ p)) =
            (μ.map (fun x => (B x, a x))) ⊗ₘ (η ×ₖ η) ∧
          ∀ᵐ p ∂P, B (d₁ p) = b p ∧ B (d₂ p) = b p ∧ B (d₃ p) = b p ∧
            a (d₁ p) = a (d₃ p)

/-- A change to a probability with conditioning-field-measurable density
preserves the same conditional law, including for a density given by a version. -/
def DensityInvariance : Prop :=
  ∀ {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    m ≤ eventuallyMeasurableSpace mΩ (ae μ) →
    ∀ (W : Ω → Y) (K : Ω → ProbabilityMeasure Y),
    NullMeasurable W μ → IsConditionalLaw μ m W K →
    ∀ d : Ω → ℝ≥0∞, EventuallyMeasurable m (ae μ) d →
    IsProbabilityMeasure (μ.withDensity d) →
    IsConditionalLaw (μ.withDensity d) m W K

/-- Pull back the law through a probability-preserving map that identifies
the conditioning fields modulo null sets. In particular this applies to
invertible probability-preserving maps with that identification. -/
def Transport : Prop :=
  ∀ {Ω Δ Y : Type*} [mΩ : MeasurableSpace Ω] [mΔ : MeasurableSpace Δ] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Δ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : MeasurableSpace Ω) (n : MeasurableSpace Δ) (f : Ω → Δ),
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace Δ := mΔ
    MeasurePreserving f μ ν → n ≤ eventuallyMeasurableSpace mΔ (ae ν) →
    aeClosure μ m = aeClosure μ (n.comap f) →
    ∀ (W : Δ → Y) (K : Δ → ProbabilityMeasure Y),
    NullMeasurable W ν → IsConditionalLaw ν n W K →
    IsConditionalLaw μ (aeClosure μ m) (W ∘ f) (K ∘ f)

end ArithmeticShiftLaws.ConditionalCopiesSpecs
