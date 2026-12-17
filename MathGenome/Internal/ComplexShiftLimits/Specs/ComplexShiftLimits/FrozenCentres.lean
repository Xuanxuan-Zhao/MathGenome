import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialLimit

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FrozenCentresSpec

open ShiftSpec ResidueSpec RadialSpec FrozenDataSpec LocalPairsSpec CosetTestSpec

/-- The frozen label is in the zero-frequency fixed branch precisely when it
is a dyadic translation constant times an accessible joint centre. -/
def frozenCentresStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase),
    AdmissibleRadial B a → AdmissiblePhase w → (∀ p ∈ B, w p.val = 1) →
    ∀ τ : Circle,
      (∃ (ψ : ModelCharacter) (v : Phase) (η : Circle),
        ComplexModelSpec.IsAdmissibleComplexModel (.nonzero B a ℓ (.fixed r ψ v 0 η)) ∧
        frozenComplexLaw B a ℓ r χ w 0 τ (pointNoise 1) =
          ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r ψ v 0 η))) ↔
      ∃ (c ζ : Circle), c ∈ dyadicRotationGroup χ.level B ∧
        ζ ∈ frozenCentreCluster B a ℓ w ∧ τ = c * ζ

/-- Matching normalized phases have an eventually constant centre ratio,
and the joint radial and phase cluster sets translate by that ratio. -/
def centreTransportStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ ψ : ModelCharacter) (w v : Phase),
    (∀ p ∈ B, w p.val = 1 ∧ v p.val = 1) →
    (∀ p ∉ B, localPhasePair χ w p = localPhasePair ψ v p) →
    let d := comparisonCentre B χ ψ w v
    (∀ᶠ N : ℕ in atTop, centreRotation v N / centreRotation w N = d) ∧
    ∀ η : Circle, η ∈ frozenCentreCluster B a ℓ v ↔
      ∃ ζ ∈ frozenCentreCluster B a ℓ w, η = d * ζ

/-- Each zero-frequency fixed model can be realized along its specified
joint cluster sequence by one function with the prescribed prime radii. -/
def realizeFixedZeroStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle) (N : ℕ → Positive),
    AdmissibleRadial B a → AdmissiblePhase w → (∀ p ∈ B, w p.val = 1) →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (radialCentre B a (N j), centreRotation w (N j))) atTop (𝓝 (ℓ, η)) →
    ∃ f : Positive → ℂ, IsCompletelyMultiplicative f ∧
      RadialLimitSpec.HasRadialData (fun n => ‖f n‖) B a ∧
      IsOrdinaryShiftLimitAlong f N
        (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r χ w 0 η)))

end ComplexShiftLimits.FrozenCentresSpec
