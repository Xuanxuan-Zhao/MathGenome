import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueHaar
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StationaryCoupling
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.HaarDisplacementSpec

open ResidueSpec RadialSpec
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

/-- The two residue variables advance by the same translation in the coupling. -/
def DisplacementInvariant : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt),
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    ∀ᵐ x ∂μ, Z₂ (T x) - Z₁ (T x) = Z₂ x - Z₁ x

/-- Conditioning a stationary residue rotation on any invariant Borel parameter
gives the constant Haar kernel. -/
def ConditionalHaar : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (Z : Ω → ProfiniteInt) (v : Ω → V),
    MeasurePreserving T μ μ → AEMeasurable Z μ → AEMeasurable v μ →
    (∀ᵐ x ∂μ, Z (T x) = translate 1 (Z x)) →
    (∀ᵐ x ∂μ, v (T x) = v x) →
    Disintegrates μ v Z (Kernel.const V residueHaar)

/-- In particular one can condition jointly on the displacement and other
invariant parameters. The case without other parameters uses a constant parameter. -/
def DisplacementConditionalHaar : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (Z₁ Z₂ : Ω → ProfiniteInt) (v : Ω → V),
    MeasurePreserving T μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    AEMeasurable v μ →
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    (∀ᵐ x ∂μ, v (T x) = v x) →
    Disintegrates μ (fun x => (Z₂ x - Z₁ x, v x)) Z₁
      (Kernel.const (ProfiniteInt × V) residueHaar)

/-- The first residue modulo a bad prime vanishes exactly when the local
displacement is divisible by that prime in its p-adic integer ring. -/
def PrimeDivisibility : Prop :=
  ∀ (p : Nat.Primes) (a : ProfiniteInt), residue p.val a = 0 ↔
    ∃ b : OrdinaryV89.PrimeIntegers p, a p = (p.val : OrdinaryV89.PrimeIntegers p) * b

/-- The mask comparison at the origin, with positive Haar probability of
liveness for each mask. -/
def MaskAtOrigin : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt) (B₁ B₂ : Set Nat.Primes),
    MeasurePreserving T μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    0 < residueHaar (radialLiveSet B₁) → 0 < residueHaar (radialLiveSet B₂) →
    (∀ᵐ x ∂μ, radialMask B₁ (Z₁ x) = radialMask B₂ (Z₂ x)) →
    B₁ = B₂ ∧ ∀ᵐ x ∂μ, ∀ p : B₁, residue p.val.val (Z₂ x - Z₁ x) = 0

/-- Equality of the mask paths is equivalent to equality of their bad sets
and divisibility of the displacement at all bad primes. -/
def MaskAtAllSites : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt) (B₁ B₂ : Set Nat.Primes),
    MeasurePreserving T μ μ → AEMeasurable Z₁ μ → AEMeasurable Z₂ μ →
    (∀ᵐ x ∂μ, Z₁ (T x) = translate 1 (Z₁ x)) →
    (∀ᵐ x ∂μ, Z₂ (T x) = translate 1 (Z₂ x)) →
    0 < residueHaar (radialLiveSet B₁) → 0 < residueHaar (radialLiveSet B₂) →
    ((∀ᵐ x ∂μ, ∀ h : ℤ,
      radialMask B₁ (translate h (Z₁ x)) = radialMask B₂ (translate h (Z₂ x))) ↔
    B₁ = B₂ ∧ ∀ᵐ x ∂μ, ∀ p : B₁, residue p.val.val (Z₂ x - Z₁ x) = 0)

end ComplexShiftLimits.HaarDisplacementSpec
