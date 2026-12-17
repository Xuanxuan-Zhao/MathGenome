import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenCentres
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenExclusion
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Quotient

open Filter MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.IndividualSpec

open ShiftSpec RadialSpec ResidueSpec FrozenDataSpec ComplexModelSpec
open LeadingErgodicSpec (modelTopLaw)
open TopLawSpec (PhaseModel)

/-- A law is realized by a single fixed completely multiplicative function
along some sequence of cutoffs. The function may depend on the law. -/
def Realizable (X : ProcessLaw ℂ) : Prop :=
  ∃ (f : Positive → ℂ) (N : ℕ → Positive),
    IsCompletelyMultiplicative f ∧ IsOrdinaryShiftLimitAlong f N X

def positiveDegreeStatement : Prop :=
  ∀ B a ℓ r χ w (s : PhaseModel) ρ,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    0 < s.degree →
    ∀ᵐ τ ∂modelTopLaw s, ¬ Realizable (frozenComplexLaw B a ℓ r χ w s.degree τ ρ)

def nonpointStatement : Prop :=
  ∀ B a ℓ r χ w ρ,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    (∀ v, ρ ≠ pointNoise v) →
    ∀ τ, ¬ Realizable (frozenComplexLaw B a ℓ r χ w 0 τ ρ)

def pointCentreStatement : Prop :=
  ∀ B a ℓ r χ w,
    AdmissibleRadial B a → AdmissiblePhase w → (∀ p ∈ B, w p.val = 1) →
    ∀ τ v, Realizable (frozenComplexLaw B a ℓ r χ w 0 τ (pointNoise v)) ↔
      ∃ c ζ : Circle, c ∈ dyadicRotationGroup χ.level B ∧
        ζ ∈ frozenCentreCluster B a ℓ w ∧ τ * v = c * ζ

open CosetTestSpec (ambiguityOrder)
open ErgodicComponents.Specs (GeneratesInvariant)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open FiniteTestNecessitySpec (sourceData)
open PhaseModelSpec (PhaseModelData phaseModelRootOrder)

/-- The invariant conditional laws are the frozen models on the quotient
of the leading phase. The exclusions hold for the resulting component law
at almost every observed path. -/
def ComponentTest (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (p : PhaseModelData) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (s : PhaseModel) (ρ : ProbabilityMeasure Circle) : Prop :=
  let X := complexModelLaw (.nonzero B a ℓ p)
  let μ : Measure (Path ℂ) := X
  let m := ambiguityOrder B s.degree χ w
  let F := frozenComplexLaw B a ℓ r χ w s.degree
  ∃ (g : Path ℂ → Circle) (K : Kernel Circle (Path ℂ)), IsMarkovKernel K ∧
    Measurable g ∧ GeneratesInvariant μ shift g ∧ Disintegrates μ g id K ∧
    μ.map g = (modelTopLaw s).map (fun τ => τ ^ m) ∧
    (∀ τ, K (τ ^ m) = (F τ ρ : Measure (Path ℂ))) ∧
    (∀ᵐ x ∂μ, Ergodic shift (K (g x))) ∧
    ((0 < s.degree ∨ (s.degree = 0 ∧ ∀ v, ρ ≠ pointNoise v)) →
      ∀ᵐ x ∂μ, ∀ Y : ProcessLaw ℂ, (Y : Measure (Path ℂ)) = K (g x) → ¬ Realizable Y) ∧
    (s.degree = 0 → ∀ τ v, ρ = pointNoise v →
      (Realizable (F τ ρ) ↔
        ∃ c ζ : Circle, c ∈ dyadicRotationGroup χ.level B ∧
          ζ ∈ frozenCentreCluster B a ℓ w ∧ τ * v = c * ζ))

def componentTestStatement : Prop :=
  ∀ B a ℓ p (r : Positive) χ w s ρ,
    IsAdmissibleComplexModel (.nonzero B a ℓ p) →
    sourceData p = some (χ, w, s, ρ) → r.val = phaseModelRootOrder p →
    ComponentTest B a ℓ p r χ w s ρ

/-- The component test applies to every nonergodic ordinary limit of a
completely multiplicative function. -/
def individualStatement : Prop :=
  ∀ X : ProcessLaw ℂ, Realizable X → ¬ Ergodic shift (X : Measure (Path ℂ)) →
    ∃ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (p : PhaseModelData) (r : Positive)
      (χ : ModelCharacter) (w : Phase) (s : PhaseModel) (ρ : ProbabilityMeasure Circle),
      IsAdmissibleComplexModel (.nonzero B a ℓ p) ∧
      X = complexModelLaw (.nonzero B a ℓ p) ∧
      sourceData p = some (χ, w, s, ρ) ∧ r.val = phaseModelRootOrder p ∧
      ComponentTest B a ℓ p r χ w s ρ

end ComplexShiftLimits.IndividualSpec
