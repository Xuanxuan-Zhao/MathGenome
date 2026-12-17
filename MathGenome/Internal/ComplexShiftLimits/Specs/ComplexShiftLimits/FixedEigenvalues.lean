import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SpectralData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PinskerCoordinates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedZeroCoordinates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterOrbits

open MeasureTheory

namespace ComplexShiftLimits.FixedEigenvaluesSpec

open ShiftSpec (Path Phase)
open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec CoordinateClassesSpec
open PhaseModelSpec PinskerCoordinatesSpec RadialSpec RawCoordinatesSpec ResidueSpec
open SpectralDataSpec

noncomputable section

attribute [local instance] phaseCoordinateMeasurableSpace

/-- A continuous character of the retained additive residue group. -/
abbrev ResidueCharacter {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) :=
  {ω : AddChar (RawResidueCoordinates a phase) Circle // Continuous ω}

def rawBackgroundRead {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (x : MaskBackground) : RawCoordinates a phase :=
  rawCoordinates a phase x.1 (rawPhaseProjection phase x.2)

def rawFixedLaw {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (t : Circle) : Measure (RawCoordinates a phase) :=
  ((maskBackgroundKernel (coordinateDegree phase)) t).map (rawBackgroundRead a phase)

def rawHaarLaw {B : Set Nat.Primes} (a : RadialLogWeights B) :
    Measure (RawCoordinates a .haar) :=
  residueHaar.map (fun z => rawCoordinates a .haar z ())

def penultimate : (phase : PhaseModelData) → RawPhaseCoordinates phase → Circle
  | .haar, _ => 1
  | .fixed .., _ => 1
  | .moving r χ w d β ρ, A =>
    let k := coordinateDegree (.moving r χ w d β ρ)
    if hk : 0 < k then A ⟨k - 1, by omega⟩ else 1

def monomial {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (ω : ResidueCharacter a phase) (b : ℤ) (C : RawCoordinates a phase) : Circle :=
  ω.val C.1 * penultimate phase C.2 ^ b

def Allowed {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (k : ℕ+) (ω : ResidueCharacter a phase) (b : ℤ) : Prop :=
  ∀ q ∈ spectralPairs a phase k, ω.val q.1 * q.2 ^ b = 1

def spectralPairsFiniteStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (k : ℕ+),
    (spectralPairs a phase k).Finite ∧
    ∀ q ∈ spectralPairs a phase k, IsOfFinOrder q.2

def infiniteOrderMultiplierStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (k : ℕ+)
      (t : Circle), ¬ IsOfFinOrder t →
    ∃ (b : ℤ) (ω : ResidueCharacter a phase),
      0 < b ∧ Allowed k ω b ∧ ¬ IsOfFinOrder (ω.val 1 * t ^ b)

def RawEigenfunctions {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (μ : Measure (RawCoordinates a phase)) (t : Circle) : Prop :=
  ∀ (F : Lp ℂ 2 μ) (lam : ℂ), F ≠ 0 →
    ((∀ᵐ C ∂μ, F (coordinateShift C) = lam * F C) ↔
      ∃ (ω : ResidueCharacter a phase) (b : ℤ) (c : ℂ),
        (coordinateDegree phase = 0 → b = 0) ∧ c ≠ 0 ∧
        lam = ((ω.val 1 * t ^ b : Circle) : ℂ) ∧
        F =ᵐ[μ] fun C => c * (monomial ω b C : ℂ))

def rawEigenfunctionsStatement : Prop :=
  (∀ (B : Set Nat.Primes) (a : RadialLogWeights B), RawEigenfunctions (rawHaarLaw a) 1) ∧
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (t : Circle),
    phaseModelRootOrder phase > 0 →
    LeadingErgodicSpec.AdmissibleTop (coordinateDegree phase) t →
    RawEigenfunctions (rawFixedLaw a phase t) t

def classDescentStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (k : ℕ+)
      (t : Circle) (ω : ResidueCharacter a phase) (b : ℤ),
    coordinateDegree phase = k → phaseModelRootOrder phase > 0 →
    (Allowed k ω b ↔
      ∀ C C' : RawCoordinates a phase, InFibre (some t) C → InFibre (some t) C' →
        rawCoordinateRelation a phase C C' → monomial ω b C = monomial ω b C')

def spectralWitnessesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (k : ℕ+)
      (t : Circle),
    coordinateDegree phase = k → phaseModelRootOrder phase > 0 →
    ∀ q ∈ spectralPairs a phase k,
      ∃ W : RawCoordinates a phase → RawCoordinates a phase,
        MeasurePreserving W (rawFixedLaw a phase t) (rawFixedLaw a phase t) ∧
        ∀ C, InFibre (some t) C →
          InFibre (some t) (W C) ∧ rawCoordinateRelation a phase C (W C) ∧
          (W C).1 = C.1 + q.1 ∧ penultimate phase (W C).2 = penultimate phase C.2 * q.2

/-- A raw function represented by a measurable function of the conditional-law path. -/
def FactorsThroughKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → Path (ProbabilityMeasure ℂ)) (F : X → ℂ) : Prop :=
  ∃ g : Path (ProbabilityMeasure ℂ) → ℂ, Measurable g ∧ F =ᵐ[μ] g ∘ K

/-- On the joint law, specify both the observed spectrum and the raw lift of each
nonzero observed eigenfunction. -/
def ObservedSpectrum {X : Type*} [MeasurableSpace X] {B : Set Nat.Primes}
    {a : RadialLogWeights B} {phase : PhaseModelData}
    (μ : Measure X) (ν : ShiftSpec.ProcessLaw ℂ)
    (observe : X → Path ℂ) (raw : X → RawCoordinates a phase)
    (K : X → Path (ProbabilityMeasure ℂ)) (t : Circle)
    (condition : ResidueCharacter a phase → ℤ → Prop) : Prop :=
  (∀ lam : ℂ, IsShiftEigenvalue (ν : Measure (Path ℂ)) lam ↔
    ∃ (ω : ResidueCharacter a phase) (b : ℤ), condition ω b ∧
      lam = ((ω.val 1 * t ^ b : Circle) : ℂ)) ∧
  ∀ (F : Lp ℂ 2 (ν : Measure (Path ℂ))) (lam : ℂ), F ≠ 0 →
    (∀ᵐ x ∂(ν : Measure (Path ℂ)), F (ShiftSpec.shift x) = lam * F x) →
    (∃ (ω : ResidueCharacter a phase) (b : ℤ) (c : ℂ), condition ω b ∧ c ≠ 0 ∧
      lam = ((ω.val 1 * t ^ b : Circle) : ℂ) ∧
      (fun x => F (observe x)) =ᵐ[μ] (fun x => c * (monomial ω b (raw x) : ℂ))) ∧
    FactorsThroughKernel μ K (fun x => F (observe x))

def phaseCondition {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (ω : ResidueCharacter a phase) (b : ℤ) : Prop :=
  if h : 0 < coordinateDegree phase then
    Allowed ⟨coordinateDegree phase, h⟩ ω b
  else b = 0

def haarSpectrumStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (M : ResidueMask),
    IsAdmissibleComplexModel (.nonzero B a ℓ .haar) →
    RepresentsRadialMask M B a ℓ (fun _ => 1) →
    let ν := haarMaskLaw M
    ObservedSpectrum (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) ν
      Prod.snd (fun x => rawCoordinates a .haar x.1 ())
      (MaskPredictionSpec.haarK M ∘ MaskPredictionSpec.haarPath) 1 (fun _ b => b = 0)

def RootedSpectrum {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) : Prop :=
  let k := coordinateDegree phase
  ∀ t : Circle, LeadingErgodicSpec.AdmissibleTop k t →
    ObservedSpectrum (frozenMaskJointKernel M r ρ k t) (frozenMaskLaw M r ρ k t)
      Prod.snd (rawBackgroundRead a phase ∘ Prod.fst)
      (MaskPredictionSpec.rootedK M r ρ ∘ MaskPredictionSpec.rootedPath) t phaseCondition

def rootedSpectrumStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ phase) →
    match phase with
    | .haar => True
    | .fixed r χ w _ _ =>
      ∀ (M : ResidueMask) (ρ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) → ρ.val = fixedNoise →
        RootedSpectrum a phase M r ρ
    | .moving r χ w _ _ ρ =>
      ∀ (M : ResidueMask) (σ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) → σ.val = ρ →
        RootedSpectrum a phase M r σ

end
end ComplexShiftLimits.FixedEigenvaluesSpec
