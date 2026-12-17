import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ErgodicComponents
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StationaryCoupling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Group.Quotient

open Filter Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.FiniteInvariant.Specs

open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue hasAtomValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open StationaryCoupling.Specs (relativeProduct)

/-- The observed coset of a finite ambiguity subgroup generates the invariant field.
The two kernels condition the observed path on its top and the realization on its path,
respectively. The equality of conditional path laws is pointwise for the indicated version. -/
abbrev InvariantDescription : Prop :=
  ∀ {Ω X G : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (E : Subgroup G) [Finite E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → Ω) (S : X → X)
    (x : Ω → X) (T : Ω → G)
    (K : Kernel G X) [IsMarkovKernel K] (κ : Kernel X Ω) [IsMarkovKernel κ],
    MeasurePreserving R μ μ → MeasurePreserving S (μ.map x) (μ.map x) →
    AEMeasurable x μ → AEMeasurable T μ →
    (x ∘ R =ᵐ[μ] S ∘ x) → (T ∘ R =ᵐ[μ] T) →
    Disintegrates μ T x K → Disintegrates μ x id κ →
    (∀ᵐ t ∂μ.map T, Ergodic S (K t)) →
    (∀ (t : G) (e : E), K (t * e) = K t) →
    (∀ᵐ p ∂relativeProduct (μ.map x) κ κ,
      (QuotientGroup.mk (T p.1) : G ⧸ E) = QuotientGroup.mk (T p.2)) →
    ∃ g : X → G ⧸ E, Measurable g ∧
      ((QuotientGroup.mk : G → G ⧸ E) ∘ T) =ᵐ[μ] g ∘ x ∧
      GeneratesInvariant (μ.map x) S g ∧
      (μ.map x).map g = (μ.map T).map (QuotientGroup.mk : G → G ⧸ E)

/-- Finite cosets preserve diffuseness of a top law. -/
abbrev DiffuseQuotient : Prop :=
  ∀ {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (E : Subgroup G) [Finite E] (ν : Measure G),
    (∀ t : G, ν {t} = 0) →
    ∀ z : G ⧸ E, (ν.map (QuotientGroup.mk : G → G ⧸ E)) {z} = 0

/-- An observed invariant with diffuse law rules out atoms in any ergodic disintegration. -/
abbrev NoErgodicAtom : Prop :=
  ∀ {X V Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace V] [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (S : X → X)
    (g : X → Y), Measurable g → g ∘ S =ᵐ[ν] g → (∀ y : Y, (ν.map g) {y} = 0) →
    ∀ (v : X → V) (κ : Kernel V X) [IsMarkovKernel κ], AEMeasurable v ν →
    Disintegrates ν v id κ →
    ¬hasAtomValue S (componentDistributionValue ν v κ)

/-- An invariant generator is almost surely constant exactly in the ergodic case. -/
abbrev ErgodicIffConstant : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (S : X → X), MeasurePreserving S ν ν →
    ∀ g : X → Y, Measurable g → GeneratesInvariant ν S g →
    (Ergodic S ν ↔ ∃ y : Y, g =ᵐ[ν] Function.const X y)

noncomputable local instance : MeasurableSpace Circle := borel Circle

/-- The circle quotient is identified with the full circle by the power of order |E|. -/
abbrev CirclePower : Prop :=
  ∀ (E : Subgroup Circle) [Finite E],
    ∃ e : (Circle ⧸ E) ≃ᵐ Circle,
      ∀ z : Circle, e (QuotientGroup.mk z) = z ^ Nat.card E

end ComplexShiftLimits.FiniteInvariant.Specs
