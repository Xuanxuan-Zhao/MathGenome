import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GlobalEigenvalues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SpectralType

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.SpectrumSpec

open ComplexAsMaskSpec ComplexModelSpec FixedEigenvaluesSpec PhaseModelSpec RadialSpec
open RawCoordinatesSpec ResidueSpec ShiftSpec SpectralDataSpec SpectralTypeSpec

/-- The eigenvalue list of a rooted component, with the leading coefficient `T` fixed. -/
def ComponentEigenvalue {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (T : Circle) (lam : ℂ) : Prop :=
  if hk : 0 < coordinateDegree phase then
    ∃ (ω : ResidueCharacter a phase) (b : ℤ),
      (∀ q ∈ spectralPairs a phase ⟨coordinateDegree phase, hk⟩,
        ω.val q.1 * q.2 ^ b = 1) ∧ lam = ((ω.val 1 * T ^ b : Circle) : ℂ)
  else
    ∃ ω : ResidueCharacter a phase, lam = (ω.val 1 : ℂ)

/-- The component laws are indexed by the top sampled in the source model.
The joint-law equality specifies the conditional path law even when distinct
top values label the same ergodic component. -/
def RootedComponents {B : Set Nat.Primes} (a : RadialLogWeights B)
    (ℓ : ℝ) (phase : PhaseModelData) (χ : ModelCharacter) (w : Phase)
    (r : Positive) (ρ : ProbabilityMeasure Circle) (m : TopLawSpec.PhaseModel)
    (μ : Measure (Path ℂ)) : Prop :=
  ∃ κ : Kernel Circle (Path ℂ), IsMarkovKernel κ ∧
    (radialLiftJoint B a ℓ χ w r ρ m).map (fun x => (x.1, x.2.2)) =
      (complexTopLaw m : Measure Circle) ⊗ₘ κ ∧
    κ ∘ₘ (complexTopLaw m : Measure Circle) = μ ∧
    (∀ T : Circle, κ T =
      (radialLiftFrozenJoint B a ℓ χ w r ρ (coordinateDegree phase) T).map Prod.snd) ∧
    ∀ᵐ T ∂(complexTopLaw m : Measure Circle),
      Ergodic shift (κ T) ∧
      (∀ lam : ℂ, IsShiftEigenvalue (κ T) lam ↔ ComponentEigenvalue a phase T lam) ∧
      (0 < coordinateDegree phase →
        ∃ z : Circle, ¬ IsOfFinOrder z ∧ IsShiftEigenvalue (κ T) (z : ℂ)) ∧
      ObservedMixed (κ T)

/-- Spectra of the complex shift models and their ergodic components. -/
def spectrumStatement : Prop :=
  ∀ (c : ComplexModelData), IsAdmissibleComplexModel c →
    let μ := (complexModelLaw c : Measure (Path ℂ))
    ObservedMixed μ ∧
    (∀ lam : ℂ, IsShiftEigenvalue μ lam →
      ∃ z : Circle, IsOfFinOrder z ∧ lam = (z : ℂ)) ∧
    (∀ lam : ℂ, IsShiftEigenvalue μ lam ↔
      match c with
      | .zero => lam = 1
      | .nonzero _ a _ phase => ∃ ω : ResidueCharacter a phase,
        (∀ hk : 0 < coordinateDegree phase,
          ∀ q ∈ spectralPairs a phase ⟨coordinateDegree phase, hk⟩, ω.val q.1 = 1) ∧
        lam = (ω.val 1 : ℂ)) ∧
    match c with
    | .zero => Ergodic shift μ
    | .nonzero _ a ℓ phase =>
      match phase with
      | .haar => Ergodic shift μ
      | .fixed r χ w t η => RootedComponents a ℓ phase χ w r fixedNoise (.fixed t η) μ
      | .moving r χ w d β ρ => RootedComponents a ℓ phase χ w r ρ (.moving d β) μ

end ComplexShiftLimits.SpectrumSpec
