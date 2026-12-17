import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CoordinateClasses
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction

open MeasureTheory

namespace ComplexShiftLimits.PinskerCoordinatesSpec

open ShiftSpec (Path ProcessLaw)
open AbstractMaskSpec ComplexAsMaskSpec CoordinateClassesSpec
open ComplexModelSpec EntropySpec LeadingErgodicSpec PhaseModelSpec
open RadialSpec RawCoordinatesSpec ResidueSpec

noncomputable section

attribute [local instance] phaseCoordinateMeasurableSpace

/-- Use the whole coordinate space in the mixed model and the specified top
fibre in a frozen model. -/
def InFibre {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (t : Option Circle) (C : RawCoordinates a phase) : Prop :=
  ∀ u : Circle, t = some u → coordinateTop phase C.2 = some u

/-- A measurable representative of each finite class generates exactly
the observed Pinsker field, modulo the joint law. -/
def ClassPinsker {A : Type*} [MeasurableSpace A]
    {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (μ : ProcessLaw (A × ℂ)) (ν : ProcessLaw ℂ)
    (C : Path (A × ℂ) → RawCoordinates a phase) (t : Option Circle) : Prop :=
  let X : Path (A × ℂ) → Path ℂ := fun x h => (x h).2
  ShiftLimits.ProcessSpec.secondProcessMarginal μ = ν ∧
  (∀ᵐ x ∂(μ : Measure _), InFibre t (C x)) ∧
  ∃ code : RawCoordinates a phase → RawCoordinates a phase,
    Measurable code ∧
    (∀ c, InFibre t c → rawCoordinateRelation a phase c (code c) ∧ InFibre t (code c)) ∧
    (∀ c c', InFibre t c → InFibre t c' →
      (code c = code c' ↔ rawCoordinateRelation a phase c c')) ∧
    IsPinskerField μ (MeasurableSpace.comap X inferInstance)
      (completedField (μ : Measure _) (MeasurableSpace.comap (code ∘ C) inferInstance))

def rootedCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (x : Path ((ProfiniteInt × Circle) × ℂ)) : RawCoordinates a phase :=
  rawCoordinates a phase (x 0).1.1 (rawPhaseProjection phase (fun h => (x h).1.2))

def haarCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B)
    (x : Path (ProfiniteInt × ℂ)) : RawCoordinates a .haar :=
  rawCoordinates a .haar (x 0).1 ()

def RootedConclusion {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (ν : ProcessLaw ℂ) (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (m : TopLawSpec.PhaseModel) : Prop :=
  let k := m.degree
  let τ := complexTopLaw m
  let μ := (maskJointLaw M r ρ k τ).map (MaskPredictionSpec.rootedPath ∘ Prod.snd)
  ClassPinsker a phase μ ν (rootedCoordinates a phase) none ∧
  (∀ᵐ t ∂(τ : Measure Circle),
    Ergodic ShiftSpec.shift (frozenMaskLaw M r ρ k t : Measure (Path ℂ))) ∧
  ∀ t : Circle,
    let νt := frozenMaskLaw M r ρ k t
    let μt : ProbabilityMeasure (MaskBackground × Path ℂ) :=
      ⟨frozenMaskJointKernel M r ρ k t, inferInstance⟩
    (AdmissibleTop k t → Ergodic ShiftSpec.shift (νt : Measure (Path ℂ))) ∧
    ClassPinsker a phase (μt.map MaskPredictionSpec.rootedPath) νt
      (rootedCoordinates a phase) (some t) ∧
    processEntropy νt = processEntropy ν

/-- The three nonzero complex models, with their actual noise and top laws. -/
def Coordinates : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    let m := ComplexModelData.nonzero B a ℓ phase
    let ν := complexModelLaw m
    IsAdmissibleComplexModel m →
    match phase with
    | .haar =>
      ∃ M : ResidueMask, RepresentsRadialMask M B a ℓ (fun _ => 1) ∧
        ClassPinsker a .haar ((haarMaskJointLaw M).map MaskPredictionSpec.haarPath) ν
          (haarCoordinates a) none
    | .fixed r χ w t η =>
      ∃ (M : ResidueMask) (ρ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) ∧ ρ.val = fixedNoise ∧
        RootedConclusion a phase ν M r ρ (.fixed t η)
    | .moving r χ w d β ρ =>
      ∃ (M : ResidueMask) (σ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) ∧ σ.val = ρ ∧
        RootedConclusion a phase ν M r σ (.moving d β)

/-- When there are no erased primes, a class specifies the raw background
itself, including every active residue and the entire phase polynomial. -/
def NoErasure : Prop :=
  ∀ (a : RadialLogWeights ∅) (phase : PhaseModelData) (c c' : RawCoordinates a phase),
    rawCoordinateRelation a phase c c' ↔ c = c'

end
end ComplexShiftLimits.PinskerCoordinatesSpec
