import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskSufficiency
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteInvariant

open MeasureTheory ProbabilityTheory
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

namespace ComplexShiftLimits.MaskComparisonSpec

open AbstractMaskSpec MaskAdmissibilitySpec MaskNecessitySpec ResidueSpec ShiftSpec
open TopLawSpec (PhaseModel)
open ErgodicComponents.Specs (GeneratesInvariant hasAtomValue componentDistributionValue)

noncomputable section

def HaarEquality : Prop :=
  ∀ M N : ResidueMask, haarMaskLaw M = haarMaskLaw N ↔
    ∃ a : ProfiniteInt, ∀ᵐ z ∂residueHaar, M.radius z = N.radius (z + a)

def HaarDistinct : Prop :=
  ∀ (M N : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel),
    ClassifiedNoise u ρ →
    haarMaskLaw M ≠ maskLaw N r ρ u.degree (classifiedTop u)

/-- The rotation class is compared using an aligned representative, which can be
chosen without changing the leading laws for the classified noise conventions. -/
def RootedEquality : Prop :=
  ∀ (M N : ResidueMask) (r s : ℕ+) (ρ σ : MaskNoise) (u v : PhaseModel),
    ClassifiedNoise u ρ → ClassifiedNoise v σ →
    (maskLaw M r ρ u.degree (classifiedTop u) = maskLaw N s σ v.degree (classifiedTop v) ↔
      r = s ∧ u.degree = v.degree ∧
      (∃ w : Circle, σ.val = NoiseSpec.rotateLaw w ρ.val) ∧
      (maskLeadingSet u.degree M N).Nonempty ∧
      ∀ ξ ∈ maskLeadingSet u.degree M N,
        let m := (maskLeadingSet u.degree M M).ncard
        (classifiedTop v).map (fun t => t ^ m) =
          (classifiedTop u).map (fun t => ξ ^ m * t ^ m))

/-- The same power of the latent leading coefficient is realized on the observed
path and generates the entire invariant field modulo null sets. -/
def RootedInvariant : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel), ClassifiedNoise u ρ →
    let m := (maskLeadingSet u.degree M M).ncard
    let μ : Measure (Circle × (MaskBackground × Path ℂ)) :=
      maskJointLaw M r ρ u.degree (classifiedTop u)
    let ν : Measure (Path ℂ) := maskLaw M r ρ u.degree (classifiedTop u)
    ∃ f : Path ℂ → Circle, Measurable f ∧
      (∀ᵐ p ∂μ, f p.2.2 = p.1 ^ m) ∧ GeneratesInvariant ν shift f

/-- The dichotomy applies to any version of the conditional laws over a generator
of the invariant field. In the ergodic case the invariant field is trivial. -/
def Dichotomy : Prop :=
  (∀ M : ResidueMask, Ergodic shift (haarMaskLaw M : Measure (Path ℂ))) ∧
  (∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel), ClassifiedNoise u ρ →
    let ν : Measure (Path ℂ) := maskLaw M r ρ u.degree (classifiedTop u)
    (Ergodic shift ν ↔ ∃ η : Circle, u = .fixed 0 η)) ∧
  (∀ {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
    (ν : Measure (Path ℂ)) [IsProbabilityMeasure ν]
    (hν : (∃ M : ResidueMask, ν = (haarMaskLaw M : Measure (Path ℂ))) ∨
      ∃ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel),
        ClassifiedNoise u ρ ∧ ν = (maskLaw M r ρ u.degree (classifiedTop u) : Measure (Path ℂ)))
    (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ],
    GeneratesInvariant ν shift v → Disintegrates ν v id κ →
    (hasAtomValue shift (componentDistributionValue ν v κ) ↔ Ergodic shift ν))

end
end ComplexShiftLimits.MaskComparisonSpec
